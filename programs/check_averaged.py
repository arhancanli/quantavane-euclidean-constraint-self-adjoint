# Section 7.3 of the paper: do the operators of different vertices commute after averaging over diffeomorphisms?
# Part 1, exact: the skeleton has three edges from v to w, permuted cyclically by S = Z_3. New arcs are innermost, and any two of the three
# pairs of edges share an edge, so a graph is a pair of words (arcs at v, arcs at w) in the letters 0,1,2 (the pairs of edges), up to
# diffeomorphisms that keep the edges. Every space H'_g is replaced by one dimension. T_v adds a letter to the word at v; the amplitude depends on the word at v, on
# the letter, and is covariant. T_v is defined by  T_v eta(F) = sum_p eta(A_p F)  on the classes, without the formula of the paper for the averages.
# Part 2, floating point: with the volume, the action on the averaged state with spins (1,1,1) and no arc is not zero.
import sys, itertools
from fractions import Fraction as Q
import numpy as np
failed = 0
def check(ok, text):
    global failed
    failed += not ok; print("ok     " if ok else "FAILED ", text)

L = 3                                                                           # at most 3 arcs at each vertex; relations are tested below the cut-off
words = [w for n in range(L + 1) for w in itertools.product(range(3), repeat=n)]
graphs = [(a, b) for a in words for b in words]
rot = lambda g, k: tuple(tuple((x + k) % 3 for x in w) for w in g)
cls = lambda g: min(rot(g, k) for k in range(3)); D = lambda g: sum(rot(g, k) == g for k in range(3))
classes = sorted(set(map(cls, graphs)))
def amp(word, p, seed):                                                         # covariant: unchanged when word and p are rotated together
    c = seed
    for x in word: c = (5 * c + 2 * ((x - p) % 3) + 1) % 11
    return Q(1 + c, 3)
def average(side):                                                              # matrix {(new class, old class)} from one representative
    M = {}
    for g in classes:
        if len(g[side]) == L: continue
        for p in range(3):
            w = g[side] + (p,); g1 = (w, g[1]) if side == 0 else (g[0], w)
            M[cls(g1), g] = M.get((cls(g1), g), 0) + amp(g[side], p, 2 + side)
    return M
def adjoint(M, G): return {(b, a): x * G(a) / G(b) for (a, b), x in M.items()}   # scalar product <e_a,e_a> = G(a)
def mul(A, B):
    row = {}; out = {}
    for (b, c), y in B.items(): row.setdefault(b, []).append((c, y))
    for (a, b), x in A.items():
        for c, y in row.get(b, ()): out[a, c] = out.get((a, c), 0) + x * y
    return out
inside = lambda M: {k: x for k, x in M.items() if x and all(len(w) < L for g in k for w in g)}
Tv, Tw = average(0), average(1)
for name, G, want in (("weight |Sym(g)|", lambda g: Q(D(g)), True), ("weight 1 (control, must fail to commute)", lambda g: Q(1), False)):
    Av, Aw = adjoint(Tv, G), adjoint(Tw, G)
    same = all(inside(mul(a, b)) == inside(mul(b, a)) for a, b in ((Tv, Tw), (Tv, Aw), (Av, Tw), (Av, Aw)))
    check(same == want, f"{len(classes)} classes, {name}: T_v, T_v+ and T_w, T_w+ " + ("commute" if same else "do not commute"))
one = lambda g: Q(1); a, b = inside(mul(Tv, adjoint(Tw, one))), inside(mul(adjoint(Tw, one), Tv)); start = cls(((), (0,)))
r = {a[k] / b[k] for k in a if k[1] == start}; check(r == {Q(3)} and D(((), ())) == 3, "weight 1, one arc at w: T_v T_w+ = 3 T_w+ T_v")

def spin(j):
    m = j - np.arange(int(2 * j + 1)); p = np.diag(np.sqrt(j * (j + 1) - m[1:] * (m[1:] + 1)), 1)
    return [(p + p.T) / 2, (p - p.T) / 2j, np.diag(m).astype(complex)]
def kron(*a):
    r = np.eye(1)
    for x in a: r = np.kron(r, x)
    return r
eps = np.zeros((3, 3, 3))
for i, j, k in ((0, 1, 2), (1, 2, 0), (2, 0, 1)): eps[i, j, k] = 1; eps[i, k, j] = -1
sig = [2 * x for x in spin(.5)]; s1 = spin(1); I3, I4, I2 = np.eye(3), np.eye(4), np.eye(2)
# functions u_0, u_a of the loop variable g = u_0 + i u.sigma; e_1 sees it from the left, e_2 from the right
Lg = [np.zeros((4, 4), complex) for _ in range(3)]; Rg = [np.zeros((4, 4), complex) for _ in range(3)]
for i in range(3):
    Lg[i][1 + i, 0] = -.5j; Rg[i][1 + i, 0] = .5j; Lg[i][0, 1 + i] = .5j; Rg[i][0, 1 + i] = -.5j
    for a, b in itertools.product(range(3), repeat=2): Lg[i][1 + a, 1 + b] += -.5j * eps[i, a, b]; Rg[i][1 + a, 1 + b] += -.5j * eps[i, a, b]
com = max(np.abs(M[0] @ M[1] - M[1] @ M[0] - 1j * M[2]).max() for M in (Lg, Rg)); check(com < 1e-12, "the two actions on the loop variable are representations of su(2)")
def volume(J1, J2, J3):
    q = sum(eps[i, j, k] * J1[i] @ J2[j] @ J3[k] for i, j, k in itertools.product(range(3), repeat=3) if eps[i, j, k])
    q = (q + q.conj().T) / 2; w, u = np.linalg.eigh(q); return (u * np.sqrt(abs(w))) @ u.conj().T
def xvec(loop):                                                                 # X_3 = V - h_3 V h_3^{-1} = x_0 + x_a sigma_a; the operators x_a
    E = I4 if loop else np.eye(1); e = lambda M: kron(M, I2)
    A = [kron(x, I3, I3, E) + (kron(I3, I3, I3, y) if loop else 0) for x, y in zip(s1, Lg)]
    B = [kron(I3, x, I3, E) + (kron(I3, I3, I3, y) if loop else 0) for x, y in zip(s1, Rg)]
    C = [kron(I3, I3, x, E) for x in s1]; n = len(C[0])
    X = np.kron(volume(A, B, C), I2) - volume([e(x) for x in A], [e(x) for x in B], [e(x) + np.kron(np.eye(n), s / 2) for x, s in zip(C, sig)])
    X = X.reshape(n, 2, n, 2); return [np.einsum('aibj,ji->ab', X, s) / 2 for s in sig]
F0 = eps.reshape(-1).astype(complex)                                            # invariant vector in the basis x,y,z ...
c2s = np.array([[-1, 1j, 0], [0, 0, np.sqrt(2)], [1, 1j, 0]]) / np.sqrt(2); F0 = kron(c2s, c2s, c2s) @ F0; F0 /= np.linalg.norm(F0)   # ... and in the basis m = 1,0,-1
inv = max(np.linalg.norm((kron(x, I3, I3) + kron(I3, x, I3) + kron(I3, I3, x)) @ F0) for x in s1)
rotF = F0.reshape(3, 3, 3).transpose(1, 2, 0).reshape(-1); check(inv < 1e-12 and np.linalg.norm(rotF - F0) < 1e-12, "the state with spins (1,1,1) is gauge invariant and invariant under the rotation")
x0, x1 = xvec(False), xvec(True); u = lambda f, a: np.kron(f, np.eye(4)[1 + a]) # multiplication of a function without loop by u_a
v = sum(u(x0[a] @ F0, a) + x1[a] @ u(F0, a) for a in range(3))                  # tr{ g - g^{-1}, X_3 } F0 = 4i sum_a (u_a x_a + x_a u_a) F0
size = np.linalg.norm(v) / 2; check(size > 1e-3, "spins (1,1,1): the action of one pair is not zero, norm %.5f (volume = |J1.(J2 x J3)|^(1/2))" % size)
print("RESULT ALL CHECKS PASSED" if not failed else f"RESULT {failed} CHECKS FAILED")
sys.exit(failed > 0)
