# Lemmas 8 and 9 of the paper with spin matrices. Floating point arithmetic, a test and not a proof.
# X = h[h^-1, V] = V - V', V = |Q|^(1/2); V' is V with J_K replaced by J_K + T, T a spin l representation on the matrix index of h.
import itertools, math
import numpy as np

HOELDER = 4 * math.sqrt(2) / math.pi
LC = [((0, 1, 2), 1), ((1, 2, 0), 1), ((2, 0, 1), 1), ((0, 2, 1), -1), ((2, 1, 0), -1), ((1, 0, 2), -1)]

def spin(tj):                                  # spin matrices, tj = twice the spin
    d = tj + 1; m = [tj / 2 - k for k in range(d)]; jp = np.zeros((d, d), complex)
    for k in range(1, d): jp[k - 1, k] = math.sqrt(tj / 2 * (tj / 2 + 1) - m[k] * (m[k] + 1))
    return [(jp + jp.conj().T) / 2, (jp - jp.conj().T) / 2j, np.diag(m).astype(complex)]

def embed(op, i, dims):
    return np.kron(np.kron(np.eye(math.prod(dims[:i])), op), np.eye(math.prod(dims[i + 1:])))

def power(q, p):                               # |q|^p for a Hermitian matrix
    w, u = np.linalg.eigh(q); return (u * np.abs(w) ** p) @ u.conj().T

def norm(m): return float(np.abs(np.linalg.eigvalsh((m + m.conj().T) / 2)).max())

def commutator(tjs, signs, K, tl=1, p=0.5):    # returns X, Q' - Q and the Casimir operators
    dims = [t + 1 for t in tjs] + [tl + 1]; n = len(tjs)
    J = [[embed(o, i, dims) for o in spin(t)] for i, t in enumerate(tjs)]
    T = [embed(o, n, dims) for o in spin(tl)]
    J2 = list(J); J2[K] = [a + b for a, b in zip(J[K], T)]
    def Q(J): return sum(e * s * J[a][x] @ J[b][y] @ J[c][z] for (a, b, c), e in signs.items() if e for (x, y, z), s in LC)
    q, q2 = Q(J), Q(J2)
    return power(q, p) - power(q2, p), q2 - q, [sum(o @ o for o in j) for j in J]

if __name__ == "__main__":
    failed = 0
    def check(ok, text):
        global failed
        failed += not ok; print("ok     " if ok else "FAILED ", text)
    three = {(0, 1, 2): 1}
    rows = []
    for t in range(1, 6):
        X, D, C = commutator([t] * 3, three, 2); Y = commutator([t] * 3, three, 2, p=1.0)[0]
        rows.append((t / 2, norm(X), HOELDER * math.sqrt(norm(D)), norm(X) / (1.5 * t), norm(Y) / (1.5 * t), norm(Y), HOELDER * math.sqrt(norm(D))))
    print("three edges with equal spin j:  j, |X|, bound, |X|/s, the same with |Q| in place of |Q|^(1/2), s = sum of the spins")
    for r in rows: print("  ", *(round(x, 4) for x in r[:5]))
    check(all(r[1] <= r[2] + 1e-9 for r in rows), "|X| is below the bound of Lemma 8")
    check(all(r[3] <= math.sqrt(9 / 2) * HOELDER for r in rows), "|X| <= const * s")
    rng = np.random.default_rng(1); bad = 0; worst = 0; keep = 0; cases = 0; coarse = 0
    for _ in range(25):
        n = int(rng.integers(3, 5)); tj = [int(v) for v in rng.integers(1, 5 if n == 3 else 3, size=n)]; tl = int(rng.integers(1, 3))
        signs = {c: int(rng.integers(-1, 2)) for c in itertools.combinations(range(n), 3)}
        if not any(signs.values()): continue
        X, D, C = commutator(tj, signs, int(rng.integers(0, n)), tl); cases += 1
        b = HOELDER * math.sqrt(norm(D)); bad += norm(X) > b + 1e-9; worst = max(worst, norm(X) / b if b > 1e-9 else 0)
        # here Q is the sum over I<J<K, one sixth of the sum in the paper, so the bound 18 l s^2 becomes 3 l s^2
        coarse += norm(D) > 3 * (tl / 2) * (sum(tj) / 2) ** 2 + 1e-9
        keep = max(keep, max(np.abs(X @ c - c @ X).max() for c in C))
    check(bad == 0 and cases > 15, f"{cases} random cases with 3 or 4 edges: |X| <= bound, largest ratio {worst:.3f}")
    check(coarse == 0, "the norm of Q' - Q is at most the bound quadratic in the spins")
    check(keep < 1e-9, "X commutes with the Casimir operators: the edge spins are kept")
    check(any(r[5] > r[6] for r in rows) and rows[-1][4] > 2 * rows[0][4], "control: with |Q| in place of |Q|^(1/2) the bound fails and |X|/s grows")
    print("RESULT ALL CHECKS PASSED" if not failed else f"RESULT {failed} CHECKS FAILED")
    raise SystemExit(failed > 0)
