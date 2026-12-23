"""Degree-d part of the ideal of R_1 = {Alt_L(u (x) v)} (or of R_k) in W = Lambda^2 L (x) M (x) M^*, by torus weight spaces.
Prints, per weight (L-weight, M-weight), dim of monomial space and dim of ideal; and the dominant-weight
character of the ideal (multiplicities of irreducibles via peeling).  usage: python3 r1ideal.py n m d [k]"""
import sys, itertools, collections
import numpy as np
from lammod import P, rank
n, m, d = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); k = int(sys.argv[4]) if len(sys.argv) > 4 else 1
rng = np.random.default_rng(7)
coords = [(i, j, a, b) for i in range(n) for j in range(i + 1, n) for a in range(m) for b in range(m)]
def wt(c):
    i, j, a, b = c
    wl = [0] * n; wl[i] += 1; wl[j] += 1
    wm = [0] * m; wm[a] += 1; wm[b] -= 1
    return tuple(wl), tuple(wm)
groups = collections.defaultdict(list)
for mono in itertools.combinations_with_replacement(range(len(coords)), d):
    wl = [0] * n; wm = [0] * m
    for c in mono:
        a1, a2 = wt(coords[c])
        wl = [x + y for x, y in zip(wl, a1)]; wm = [x + y for x, y in zip(wm, a2)]
    groups[(tuple(wl), tuple(wm))].append(mono)
def point():
    U = rng.integers(0, P, (k, n, m)); V = rng.integers(0, P, (k, n, m))
    N = np.einsum('sia,sjb->ijab', U, V) % P
    C = (N - np.transpose(N, (1, 0, 2, 3))) % P
    return np.array([C[c] for c in coords], dtype=object)
maxg = max(len(g) for g in groups.values())
pts = [point() for _ in range(maxg + 10)]
ideal = {}
for w, monos in groups.items():
    # only dominant weights needed for character: L-weight non-increasing, M-weight non-increasing
    if list(w[0]) != sorted(w[0], reverse=True) or list(w[1]) != sorted(w[1], reverse=True): continue
    A = np.array([[int(np.prod([pt[c] for c in mono]) % P) for mono in monos] for pt in pts[:len(monos) + 10]], dtype=np.int64)
    ideal[w] = len(monos) - rank(A)
# peel dominant character into irreducibles (weight multiplicities of irreps via Kostka-like computation by sampling)
def schur_wtmult(lam, n_):
    """weight multiplicities of S_lam C^n_ (lam may have negative parts) via semistandard tableaux of shifted lam"""
    sh = -min(lam) if min(lam) < 0 else 0
    lam2 = [x + sh for x in lam]
    from functools import lru_cache
    res = collections.Counter()
    # enumerate SSYT by rows: brute-force via Gelfand-Tsetlin patterns
    def gt(top):
        if len(top) == 1:
            yield [top]; return
        ranges = [range(top[i + 1], top[i] + 1) for i in range(len(top) - 1)]
        for row in itertools.product(*ranges):
            for rest in gt(list(row)):
                yield [top] + rest
    for pat in gt(lam2):
        sums = [sum(r) for r in pat][::-1]   # sizes of rows from bottom (len 1) to top (len n)
        w = [sums[0]] + [sums[i] - sums[i - 1] for i in range(1, len(sums))]
        res[tuple(x - sh for x in w)] += 1
    return res
char = dict(ideal)
irreps = []
cache = {}
while True:
    dom = [w for w, c in char.items() if c > 0]
    if not dom: break
    # pick highest: maximal in dominance order -> lexicographically largest works
    w = max(dom, key=lambda w: (w[0], w[1]))
    c = char[w]
    irreps.append((w, c))
    ml = schur_wtmult(list(w[0]), n); mm = schur_wtmult(list(w[1]), m)
    for wl, x in ml.items():
        for wm, y in mm.items():
            if (wl, wm) in char: char[(wl, wm)] -= c * x * y
total = sum(c * np.prod([0]) for w, c in irreps)
def dimS(lam, n_):
    num = den = 1
    for i in range(n_):
        for j in range(i + 1, n_):
            num *= lam[i] - lam[j] + j - i; den *= j - i
    return num // den
tot = 0
for w, c in irreps:
    dd = dimS(w[0], n) * dimS(w[1], m); tot += c * dd
    print('ideal component L%s M%s mult %d dim %d' % (w[0], w[1], c, dd))
print('# R_%d n=%d m=%d degree %d: ideal dim %d of %d' % (k, n, m, d, tot, sum(len(g) for g in groups.values())))
