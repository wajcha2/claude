"""Priority list for 555 d=8 (kz555d8a/b): triples (la|lb|lc) of partitions of 8 (<=5 rows), Kronecker g>0, obtained
by adding two boxes to each factor of a d=6 hit (222|222|3111) or (3111|3111|51), up to S3; then all other g>0 components.
Order: priority group first, each group sorted by cost = g * prod(dim S_l C^5), ties lexicographic.
Even positions (0,2,..) -> kz555d8a, odd -> kz555d8b.  usage: python3 prio.py > prio_d8.txt"""
import sys, os, itertools, math
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', 'isotypic_flattenings'))
import isoflat, hwv
from isoflat import partitions, kronecker
from hwv import dim_schur
def parts(n): return [tuple(p) for p in partitions(n) if len(p) <= 5]
def contains(big, small): return len(small) <= len(big) and all(big[i] >= small[i] for i in range(len(small)))
P8 = parts(8)
canon = lambda t: tuple(sorted(t, reverse=True))
hits = [((2,2,2),(2,2,2),(3,1,1,1)), ((3,1,1,1),(3,1,1,1),(5,1))]
prio = set()
for h in hits:
    opts = [[p for p in P8 if contains(p, s)] for s in h]
    for t in itertools.product(*opts): prio.add(canon(t))
allc = set(canon(t) for t in itertools.combinations_with_replacement(P8, 3))
def info(t):
    g = kronecker(*t); dims = [dim_schur(l, 5) for l in t]
    return g, dims, g * math.prod(dims)
rows = []
for grp, S in ((0, prio), (1, allc - prio)):
    L = []
    for t in S:
        g, dims, c = info(t)
        if g > 0: L.append((c, t, g, dims))
    L.sort()
    rows += [(grp,) + x for x in L]
for i, (grp, c, t, g, dims) in enumerate(rows):
    print(i, 'P' if grp == 0 else 'R', t, g, dims, c, 'd8a' if i % 2 == 0 else 'd8b')
