"""Priority list for 555 d=8 (agents kz555d8a/kz555d8b): triples (la|lb|lc) of partitions of 8 (<=5 rows) with
la_i obtained from the d=6 hit factors by adding 2 boxes, bases (222|222|3111) and (3111|3111|51); up to S3; g>0.
Sorted by cost g*prod(dims) (then lex).  Usage: python3 genlist.py [all|even|odd] -> 'lam;lam;...' """
import sys, os, itertools
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'kk455'))
from stackkk import kronecker, dim_schur

def add_box(mu, n=5):
    mu = list(mu); out = set()
    for i in range(min(len(mu) + 1, n)):
        nu = mu + [0]
        if i == 0 or nu[i - 1] > nu[i]:
            nu[i] += 1; out.add(tuple(x for x in nu if x))
    return out

def add2(mu):
    return {b for a in add_box(mu) for b in add_box(a)}

bases = [((2, 2, 2), (2, 2, 2), (3, 1, 1, 1)), ((3, 1, 1, 1), (3, 1, 1, 1), (5, 1))]
cands = set()
for B in bases:
    for t in itertools.product(*[sorted(add2(m)) for m in B]):
        cands.add(tuple(sorted(t)))
rows = []
for t in cands:
    g = kronecker(*t)
    if g <= 0: continue
    dims = [dim_schur(l, 5) for l in t]
    rows.append((g * dims[0] * dims[1] * dims[2], t, g, dims))
rows.sort()
mode = sys.argv[1] if len(sys.argv) > 1 else 'all'
if mode == 'table':
    for i, (c, t, g, dims) in enumerate(rows): print(i, t, g, dims, c)
else:
    sel = [r for i, r in enumerate(rows) if mode == 'all' or (i % 2 == 0) == (mode == 'even')]
    print(';'.join(str(r[1]) for r in sel))
