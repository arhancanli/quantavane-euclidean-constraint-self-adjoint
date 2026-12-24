# Section 9 of the paper: the recursion for M_K (Theorem 19) and the examples after Proposition 20. Floating point, a test and not a proof.
import sys, itertools
import numpy as np
failed = 0
def check(ok, text):
    global failed
    failed += not ok; print("ok     " if ok else "FAILED ", text)
h = lambda t: 1.0 + t * t
both = lambda t: {1: h(t) * h(t + 1) / 2, -1: h(t) * h(t - 1) / 2}              # alpha^2 for the walk with steps up and down, probability 1/2
up = lambda t: {1: h(t) * h(t + 1)}                                             # the walk that goes only upwards
def recursion(al, y, K, t0=0):                                                  # M_1, ..., M_K at the state t0
    old = {}; out = []
    for k in range(1, K + 1):
        new = {}
        for t in range(t0 - (K - k), t0 + (K - k) + 1):
            G = P = R = 0.0
            for s, a2 in al(t).items():
                A, B, C, D = old.get(t + s, (0.0, 0.0, 0.0, 0.0)); G += a2 / (1 + A); P += a2 * B / (1 + A); R += a2 * (C + D) / (1 + A)
            new[t] = ((y + P) ** 2 / G + R, (y + P) / G, 1 / G, R / G)
        old = new; out.append(1 + old[t0][0])
    return out
def direct(al, y, K, t0=0):                                                     # the same minimum by linear algebra on the whole tree
    nodes = [()]; level = [()]; st = {(): t0}
    for _ in range(K):
        nxt = []
        for p in level:
            for s in al(st[p]): st[p + (s,)] = st[p] + s; nxt.append(p + (s,))
        nodes += nxt; level = nxt
    ix = {p: i for i, p in enumerate(nodes)}; rows = [p for p in nodes if len(p) < K]; M = np.zeros((len(rows) + 1, len(nodes))); M[0, 0] = 1; b = np.zeros(len(rows) + 1); b[0] = 1
    for r, p in enumerate(rows, 1):
        for s, a2 in al(st[p]).items(): M[r, ix[p + (s,)]] = a2 ** .5
        M[r, ix[p]] -= y
        if p: M[r, ix[p[:-1]]] -= al(st[p[:-1]])[p[-1]] ** .5
    x = np.linalg.lstsq(M, b, rcond=None)[0]; return float(x @ x) if np.linalg.norm(M @ x - b) < 1e-8 else float("inf")
y = .3
d = max(abs(recursion(al, y, K, t)[-1] / direct(al, y, K, t) - 1) for al in (both, up) for K in (1, 2, 4, 6) for t in (0, 1, -2)); check(d < 1e-8, f"recursion against linear algebra on the whole tree: relative difference {d:.0e}")
r = recursion(both, y, 640); v = [r[k - 1] for k in (40, 160, 640)]; check(v[1] > 1.5 * v[0] and v[2] > 1.5 * v[1], f"steps up and down: M_40, M_160, M_640 = {[round(x, 3) for x in v]} grow")
r = recursion(up, y, 640); v = [r[k - 1] for k in (40, 160, 640)]; check(v[2] < v[0] * 1.02, f"control, only upwards, not essentially self-adjoint: {[round(x, 4) for x in v]} stay bounded")
# conditions (i) to (iv) of Proposition 20 for the example and, as a control, for the walk that goes only upwards
def conditions(al, T):
    hat = lambda t: 1 / sum(a / h(t + s) for s, a in al(t).items()); c3 = c4 = 0.0; ok = True
    for t in range(-T, T + 1):
        Z = sum(a * hat(t + s) for s, a in al(t).items()); ok &= h(t) <= Z * (1 + 1e-12) and h(t) * hat(t) > .999
        c3 = max(c3, sum(a * hat(t + s) ** 2 for s, a in al(t).items()))
        c4 = max(c4, sum(a * hat(t + s) ** 2 * b / h(t + s + s1) * h(t + s + s1) for s, a in al(t).items() for s1, b in al(t + s).items()) / Z - h(t))
    return ok, c3, c4
ok, c3, c4 = conditions(both, 300); check(ok and c3 <= 3 and abs(c4 - 2) < 1e-6, f"conditions of Proposition 20: (i), (iii) hold, constant in (iii) {c3:.3f}, growth in (iv) {c4:.6f}")
ok, c3, c4 = conditions(up, 300); check(c4 > 1000, f"control, only upwards: growth in (iv) {c4:.0f}, not bounded")
print("RESULT ALL CHECKS PASSED" if not failed else f"RESULT {failed} CHECKS FAILED")
sys.exit(failed > 0)
