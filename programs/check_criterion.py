# Lemma 5 of the paper for Jacobi matrices with off-diagonal entries a_n and diagonal entries b_n. Floating point arithmetic, a
# test and not a proof. The matrix is essentially self-adjoint exactly if the solution p_n of J p = i p has infinite sum |p_n|^2.
import math

def sums(a, b, marks):                         # logarithms of the partial sums at the given places; rescaled, so no overflow
    p0, p1, off = 1 + 0j, (1j - b(0)) / a(0), 0.0; s = 1 + abs(p1) ** 2; out = []
    for n in range(1, max(marks)):
        p0, p1 = p1, ((1j - b(n)) * p1 - a(n - 1) * p0) / a(n); s += abs(p1) ** 2
        if s > 1e100: p0, p1, s, off = p0 * 1e-50, p1 * 1e-50, s * 1e-100, off + 100 * math.log(10)
        if n + 1 in marks: out.append(math.log(s) + off)
    return out

if __name__ == "__main__":
    failed = 0
    def check(ok, text):
        global failed
        failed += not ok; print("ok     " if ok else "FAILED ", text)
    N = (200, 2000, 20000)
    for name, a, b in (("a_n = n+1, b_n = 0", lambda n: n + 1, lambda n: 0),
                       ("a_n = n+1, b_n = (-1)^n n^3", lambda n: n + 1, lambda n: (-1) ** n * float(n) ** 3),
                       ("a_n = (n+1) log(n+3), b_n = 0", lambda n: (n + 1) * math.log(n + 3), lambda n: 0)):
        s = sums(a, b, N); check(s[1] - s[0] > 0.05 and s[2] - s[1] > 0.05, f"{name}: the sums grow, logarithms {[round(x, 3) for x in s]}")
    s = sums(lambda n: (n + 1) ** 2, lambda n: 0, N)
    check(s[2] - s[1] < 0.02 and s[1] - s[0] < 0.1, f"control a_n = (n+1)^2, not covered by the lemma: the sums converge, logarithms {[round(x, 4) for x in s]}")
    print("RESULT ALL CHECKS PASSED" if not failed else f"RESULT {failed} CHECKS FAILED")
    raise SystemExit(failed > 0)
