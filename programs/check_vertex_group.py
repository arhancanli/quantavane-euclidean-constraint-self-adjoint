# Lemma 9 of the paper by a second route: functions on the group SU(2). The holonomy multiplies the functions D^j_{mn};
# this is done with Clebsch-Gordan coefficients on both indices. The rule J -> J + T is not used here. The result is compared
# with check_vertex_spins.py. Floating point arithmetic, a test and not a proof.
import math
from math import factorial as f
import numpy as np
from check_vertex_spins import commutator, spin, power

def cg(j1, m1, j2, m2, J, M):                  # Clebsch-Gordan coefficient, all arguments doubled
    if m1 + m2 != M or J < abs(j1 - j2) or J > j1 + j2 or (j1 + j2 + J) % 2 or abs(m1) > j1 or abs(m2) > j2 or abs(M) > J: return 0.0
    h = lambda x: x // 2
    a = math.sqrt((J + 1) * f(h(J + j1 - j2)) * f(h(J - j1 + j2)) * f(h(j1 + j2 - J)) / f(h(j1 + j2 + J) + 1))
    a *= math.sqrt(f(h(J + M)) * f(h(J - M)) * f(h(j1 - m1)) * f(h(j1 + m1)) * f(h(j2 - m2)) * f(h(j2 + m2)))
    s = 0
    for k in range(h(j1 + j2 - J) + 1):
        d = [k, h(j1 + j2 - J) - k, h(j1 - m1) - k, h(j2 + m2) - k, h(J - j2 + m1) + k, h(J - j1 - m2) + k]
        if min(d) >= 0: s += (-1) ** k / math.prod(f(x) for x in d)
    return a * s

def mult(j, J, a, b):  # multiplication by D^(1/2)_{ab} from the normalised functions of spin j to those of spin J: left and right factor
    A = np.array([[cg(1, a, j, m, J, M) for m in range(j, -j - 1, -2)] for M in range(J, -J - 1, -2)])
    B = np.array([[cg(1, b, j, m, J, M) for m in range(j, -j - 1, -2)] for M in range(J, -J - 1, -2)])
    return math.sqrt((j + 1) / (J + 1)) * A, B

def volume(t1, t2, t3):
    a, b, c = spin(t1), spin(t2), spin(t3); k = lambda x, y, z: np.kron(np.kron(x, y), z)
    return power(k(a[0], b[1], c[2]) + k(a[1], b[2], c[0]) + k(a[2], b[0], c[1])
                 - k(a[0], b[2], c[1]) - k(a[2], b[1], c[0]) - k(a[1], b[0], c[2]), 0.5)

def group_commutator(t1, t2, j):               # V - h V h^-1 on (spin t1, spin t2, left index of spin j) times C^2
    r = (t1 + 1) * (t2 + 1); d = j + 1; I = np.eye(r); out = np.zeros((2 * r * d, 2 * r * d), complex); defect = 0
    for ic, c in enumerate((1, -1)):
        for ia, a in enumerate((1, -1)):
            tot = np.zeros((r * d, d, r * d, d), complex)
            for J in (j - 1, j + 1):
                V = volume(t1, t2, J)
                for b in (1, -1):              # the matrix elements of h^-1 are conj(D_{ab}) = (-1)^{a-b} D_{-a,-b}
                    A1, B1 = mult(j, J, -c, -b); A2, B2 = mult(j, J, -a, -b); sg = (-1) ** ((c - b) // 2 + (a - b) // 2)
                    L = np.kron(I, A1).conj().T @ V @ np.kron(I, A2)
                    tot += sg * np.einsum('xy,ij->xiyj', L, B1.T @ B2)
            red = np.einsum('xiyi->xy', tot) / d
            defect = max(defect, np.abs(tot - np.einsum('xy,ij->xiyj', red, np.eye(d))).max())
            out[ic::2, ia::2] = -red
        out[ic::2, ic::2] += volume(t1, t2, j)
    return out, defect

if __name__ == "__main__":
    failed = 0
    def check(ok, text):
        global failed
        failed += not ok; print("ok     " if ok else "FAILED ", text)
    # the square root turns rounding errors of size 1e-16 in zero eigenvalues into errors of size 1e-8
    for t in ((1, 2, 3), (2, 1, 2), (2, 2, 1), (1, 1, 2)):
        G, defect = group_commutator(*t); S = commutator(list(t), {(0, 1, 2): 1}, 2)[0]
        e = np.kron(np.eye(G.shape[0] // 2), np.array([[0, 1], [-1, 0]]))   # the matrix index of h carries the dual representation
        diff = min(np.abs(G - S).max(), np.abs(G - e @ S @ e.T).max())
        check(diff < 1e-6, f"twice the spins {t}: both programs give the same operator, difference {diff:.1e}")
        check(defect < 1e-10, "    it does nothing on the other end of the edge")
        V = np.kron(volume(*t), np.eye(2)); wrong = min(np.abs(G - V).max(), np.abs(G + S).max(), np.abs(G + e @ S @ e.T).max())
        check(wrong > 0.05, f"    control: V itself and the opposite sign are rejected, difference {wrong:.3f}")
    print("RESULT ALL CHECKS PASSED" if not failed else f"RESULT {failed} CHECKS FAILED")
    raise SystemExit(failed > 0)
