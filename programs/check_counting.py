# Lemmas 11 to 13 of the paper, exactly, on finite trees. A tree is 'L' (a leaf) or (level, sorted tuple of children); levels grow
# from the root to the leaves. 'M', 'X', 'Y' are marked leaves. Integer arithmetic, except for the logarithm in Lemma 12.
import itertools, math

def key(t): return repr(t)
def node(k, ch): return (k, tuple(sorted(ch, key=key)))
def leaf(t): return isinstance(t, str)
def size(t): return 1 if leaf(t) else sum(size(c) for c in t[1])
def beta(t): return 0 if leaf(t) else max(0, len(t[1]) - 2) + sum(beta(c) for c in t[1])

def replace(t, pos, new):                      # replace the leaf at the path pos; new = None removes it
    if not pos: return new
    ch = list(t[1]); c = replace(ch[pos[0]], pos[1:], new)
    if c is None: ch.pop(pos[0])
    else: ch[pos[0]] = c
    return ch[0] if len(ch) == 1 else (t[0], tuple(ch))
def canon(t): return t if leaf(t) else node(t[0], [canon(c) for c in t[1]])
def paths(t): return [()] if leaf(t) else [(i,) + p for i, c in enumerate(t[1]) for p in paths(c)]
def sub(t, p):
    for i in p: t = t[1][i]
    return t

def balanced(t, p, above=0):                   # number of balanced binary nodes on the path p, from depth 'above' downwards
    b = 0
    for d in range(above, len(p)):
        nu = sub(t, p[:d])
        if len(nu[1]) == 2:
            A, B = nu[1][p[d]], nu[1][1 - p[d]]
            if not leaf(A): b += canon(replace(A, p[d + 1:], None)) == canon(B)
    return b

def grow(t, level=0):                          # attach a new leaf next to an old one, one level above its last branching
    if leaf(t): return [node(level + 1, ['L', 'L'])]
    return [node(t[0], t[1][:i] + t[1][i + 1:] + (g,)) for i, c in enumerate(t[1]) for g in grow(c, t[0])]

if __name__ == "__main__":
    failed = 0
    def check(ok, text):
        global failed
        failed += not ok; print("ok     " if ok else "FAILED ", text)
    level = {node(0, ['L', 'L']), node(0, ['L'] * 3), node(0, ['L', 'L', node(2, ['L'] * 3)])}; trees = set(level)
    while level:
        level = {canon(g) for t in level if size(t) < 8 for g in grow(t)}; trees |= level
    similar = few = total = 0; loops = tangent = seen = bad = 0
    for t in sorted(trees, key=key):
        P = paths(t); n = len(P); b3 = 3 ** beta(t); L2 = math.log2(2 * n)
        cls = {}
        for p in P: cls.setdefault(canon(replace(t, p, None)), set()).add(canon(replace(t, p, 'M')))
        similar += any(len(v) > 1 for v in cls.values())                              # Lemma 11
        s = sum(4 ** balanced(t, p) for p in P); total += s > 9 * b3 * n * n * L2      # Lemma 12
        for p, q in itertools.combinations(P, 2):                                     # all possible loops with ends p, q
            c1, c2 = sub(t, p[:-1]), sub(t, q[:-1])
            if p[:-1] == q[:-1] or len(c1[1]) != 2 or len(c2[1]) != 2 or not leaf(c1[1][1 - p[-1]]) or not leaf(c2[1][1 - q[-1]]): continue
            seen += 1
            if n > 7 and seen % 4: continue                                            # every fourth case for the largest trees
            m = next(i for i in range(len(p)) if p[i] != q[i])                        # the ends separate at the node mu = p[:m]
            g = replace(replace(t, p[:-1], 'X'), q[:-1], 'Y'); g0 = replace(replace(t, p[:-1], 'L'), q[:-1], 'L')
            w = canon(g); c = 0
            size_o = sum(canon(replace(replace(g0, x, 'X'), y, 'Y')) == w for x, y in itertools.permutations(paths(g0), 2))
            for d in range(m):                                                        # binary nodes above mu with isometric children in g
                nu = sub(g0, p[:d]); c += len(nu[1]) == 2 and canon(nu[1][0]) == canon(nu[1][1])
            b1, b2 = balanced(t, p, m + 1), balanced(t, q, m + 1); mu = size(sub(t, p[:m]))
            loops += 1; tangent += m > 0
            bad += size_o > 9 ** beta(t) * 2 * 2 ** (c + b1 + b2) or 2 ** c * mu > 2 * n
            few += size_o > 9 ** beta(t) * 2 * 2 ** (b1 + b2)
    print(f"{len(trees)} trees with at most 8 leaves, {loops} pairs of ends of a loop, {tangent} of them on tangent edges")
    check(similar == 0, "Lemma 11: leaves with isometric complements are images of each other")
    check(total == 0, "Lemma 12: sum of 4^b <= 9 * 3^beta * n^2 * log2(2n)")
    check(bad == 0 and tangent > 100, "Lemma 13: size of the orbit of the pair <= 2 * 9^beta * 2^(c+b1+b2), and 2^c <= 2n/|mu|")
    check(few > 0, f"control: without the factor 2^c, which tangent edges need, the bound fails ({few} cases)")
    print("RESULT ALL CHECKS PASSED" if not failed else f"RESULT {failed} CHECKS FAILED")
    raise SystemExit(failed > 0)
