# Theorem 18 of the paper: rigorous enclosure of the matrix element <1,1| t^{++} |1,-1>, equation (num) of Section 8, in ball
# arithmetic (Arb, through python-flint). All other steps of Theorem 18 are proved by hand in the paper.
#
# Notation of Section 8: J3, J4 have spin 1; tau, tau' and rho, rho' are the pairs of index spaces C^2 of the outer and the inner trace,
# tr M = 2 <0| M x 1 |0> with the singlet |0>. At n = e_z:  q = 2 (J3xJ4)_z + (J3xS)_z - (J4xS)_z,  |q|^(1/2) = limit of the volume.
# X_I = |q|^(1/2) - (|q|^(1/2))_I,  h^+ = tr{sigma_+, X_3 - X_4},  K^+ = [|q|^(1/2), h^+],  Y_I^+ = K^+ - (K^+)_I,
# t^{++} = 2 sum over the permutations (i,k,l) of (1,3,4), with sign, of tr( Y_i^+ X_k Y_l^+ ).
#
# Square roots: |q|^(1/2) is taken from an approximate eigenbasis U, W; the error is bounded by Lemma 8 of the paper,
# || |A|^(1/2) - |B|^(1/2) || <= (4 sqrt2/pi) ||A-B||^(1/2), with ||A-B|| bounded in ball arithmetic. No floating point number is trusted.
import sys
import numpy as np
from flint import arb, arb_mat, ctx
ctx.prec = 100
R2 = np.sqrt(2.0)
UP1 = np.diag([R2, R2], 1); UPH = np.array([[0.0, 1.0], [0.0, 0.0]])            # raising operators for spin 1 and spin 1/2

def need(ok, text):
    if not ok: print("FAILED ", text); print("RESULT 1 CHECKS FAILED"); sys.exit(1)

def embed(ops, dims):
    M = np.eye(1)
    for o, d in zip(ops, dims): M = np.kron(M, np.eye(d) if o is None else o)
    return M
def spins(pairs):                                                               # J3, J4 and 2*pairs index spins: raising operators, weights
    dims = [3, 3] + [2] * (2 * pairs); n = len(dims)
    P = [embed([(UP1 if d == 3 else UPH) if i == k else None for i, d in enumerate(dims)], dims) for k in range(n)]
    z = sum(embed([(np.diag([1.0, 0, -1]) if d == 3 else np.diag([.5, -.5])) if i == k else None for i, d in enumerate(dims)], dims) for k in range(n))
    return P, np.round(np.diag(z)).astype(int)
def ball(M): return arb_mat([[arb(float(x)) for x in r] for r in M])
def exact(M):                                                                   # every entry of q/i is +-sqrt(N)/2 with an integer N
    N = np.round(4 * M * M); need(np.abs(4 * M * M - N).max() < 1e-9, "entries of q have the form sqrt(N)/2")
    memo = {0: arb(0)}
    def f(x, n):
        k = int(n) if x > 0 else -int(n)
        if k not in memo: memo[k] = (1 if x > 0 else -1) * arb(int(n)).sqrt() / 2
        return memo[k]
    return arb_mat([[f(x, n) for x, n in zip(a, b)] for a, b in zip(M, N)])
def norm(M):                                                                    # upper bound of the Hilbert-Schmidt norm
    s = arb(0)
    for x in M.entries(): s += x * x
    return arb(s.upper()).sqrt().upper()
worst = 0.0; largest = 0
def root(b):                                                                    # enclosure of |i b|^(1/2), b real antisymmetric
    global worst, largest
    n = len(b); largest = max(largest, n); e, u = np.linalg.eigh(1j * b); B = exact(b); one = ball(np.eye(n))
    a, c = ball(u.real), ball(u.imag); at, ct = a.transpose(), c.transpose(); W = ball(np.diag(e))
    s = [arb(float(abs(x))).sqrt() for x in e]; D = arb_mat([[s[i] if i == j else arb(0) for j in range(n)] for i in range(n)])
    re = a * W * at + c * W * ct; im = c * W * at - a * W * ct                  # U W U* = re + i im
    eps = (arb(norm(re)) ** 2 + arb(norm(im - B)) ** 2).sqrt().upper()
    g1 = at * a + ct * c - one; g2 = at * c - ct * a                            # defect of unitarity
    dl = (arb(norm(g1)) ** 2 + arb(norm(g2)) ** 2).sqrt().upper(); need(dl < arb(.1), "approximate eigenbasis")
    wm = arb(float(abs(e).max())); d2 = 2 * dl + dl * dl
    err = (4 * arb(2).sqrt() / arb.pi() * (eps + d2 * wm).sqrt() + d2 * wm.sqrt()).upper(); worst = max(worst, float(err))
    V = a * D * at + c * D * ct; r = arb(0, err)
    return arb_mat([[V[i, j] + r for j in range(n)] for i in range(n)])         # V is real, because the spectrum of i b is symmetric

P4, w4 = spins(1); P6, w6 = spins(2)
ix4 = {m: np.where(w4 == m)[0] for m in range(-1, 4)}; ix6 = {m: np.where(w6 == m)[0] for m in range(-1, 5)}
def volume(A, B, S, ix, ms):                                                    # blocks of |q|^(1/2) of total weight m
    b = .5 * (2 * (A @ B.T - A.T @ B) + (A - B) @ S.T - (A - B).T @ S)
    return {m: root(b[np.ix_(ix[m], ix[m])]) for m in ms}
J3, J4, T, Tp = P4; ms = (0, 1, 2)
V4 = {0: volume(J3, J4, T + Tp, ix4, ms), 1: volume(J3, J4, Tp, ix4, ms), 3: volume(J3 + T, J4, Tp, ix4, ms), 4: volume(J3, J4 + T, Tp, ix4, ms)}
sgn = np.array([0, 1.0, -1, 0])                                                 # sqrt2 times the singlet
C1 = np.kron(np.eye(36), sgn[:, None]); C0 = np.kron(np.eye(9), sgn[:, None])
ix9 = {m: np.array([i for i in range(9) if 1 - i // 3 + 1 - i % 3 == m]) for m in (0, 2)}
J3, J4, T, Tp, U, Up = P6; H = {}
for k in (0, 1, 3, 4):                                                          # k = 0: h^+ itself; k = 1, 3, 4: with J_k -> J_k + tau
    A = J3 + (T if k == 3 else 0); B = J4 + (T if k == 4 else 0); R = Tp + (T if k == 0 else 0)
    a = volume(A + U, B, R + Up, ix6, ms); b = volume(A, B + U, R + Up, ix6, ms); X = {m: b[m] - a[m] for m in ms}
    for m in (0, 1):                                                            # h^+ raises the weight by one
        s = ball(U[np.ix_(ix6[m + 1], ix6[m])]); ci = ball(C1[np.ix_(ix6[m], ix4[m])]); co = ball(C1[np.ix_(ix6[m + 1], ix4[m + 1])]).transpose()
        H[k, m] = co * (s * X[m] + X[m + 1] * s) * ci
K = {(k, m): V4[k][m + 1] * H[k, m] - H[k, m] * V4[k][m] for (k, m) in H}
Y = {(k, m): K[0, m] - K[k, m] for k in (1, 3, 4) for m in (0, 1)}
X = {(k, m): V4[0][m] - V4[k][m] for k in (1, 3, 4) for m in ms}
def tpp(labels):                                                                # row <1,1|, columns |1,-1>, |0,0>, |-1,1>
    ci = ball(C0[np.ix_(ix4[0], ix9[0])]); co = ball(C0[np.ix_(ix4[2], ix9[2])]).transpose(); r = arb_mat(1, 3)
    for i, j, k, s in ((0, 1, 2, 1), (1, 2, 0, 1), (2, 0, 1, 1), (0, 2, 1, -1), (2, 1, 0, -1), (1, 0, 2, -1)):
        r = r + co * Y[labels[i], 1] * X[labels[j], 1] * Y[labels[k], 0] * ci * s
    return r * 2
failed = 0
def check(ok, text):
    global failed
    failed += not ok; print("ok     " if ok else "FAILED ", text)
def nonzero(x): return abs(x).lower() > 0
t = tpp((1, 3, 4)); c = tpp((1, 1, 4)); low = abs(t[0, 0]).lower()
show = lambda x: "%.5f +- %.5f" % (float(x.mid()), float(x.rad()))
print("blocks of size at most", largest, " largest error of one square root %.1e" % worst)
check(largest <= 36 and worst < 1e-6, "size of the blocks and error of the roots as stated in the paper")
check(low > arb("3.040") and arb("3.0404") < t[0, 0] < arb("3.0542"), "<1,1| t++ |1,-1> = " + show(t[0, 0]) + ", absolute value at least %.4f" % float(low))
check(nonzero(t[0, 2]) and (t[0, 2] + t[0, 0]).contains(0), "<1,1| t++ |-1,1> = " + show(t[0, 2]) + ", the opposite value")
check(not nonzero(t[0, 1]), "control: <1,1| t++ |0,0> = " + show(t[0, 1]) + " is zero by symmetry and is not certified as non-zero")
check(not any(nonzero(c[0, i]) for i in range(3)), "control: the sum with labels (1,1,4) vanishes and is not certified as non-zero, " + show(c[0, 0]))
print("RESULT ALL CHECKS PASSED" if not failed else f"RESULT {failed} CHECKS FAILED")
sys.exit(failed > 0)
