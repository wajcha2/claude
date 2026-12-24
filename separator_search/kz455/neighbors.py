"""d+1 neighbours of a list of 455 components: add one box to each of the three partitions (rows <= 4,5,5),
keep g >= 1; print 'lam g dims done_in_big455' sorted by cost.  usage: python3 neighbors.py 'lam;lam' donefile"""
import sys, os, ast, math
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'kk455'))
from stackkk import kronecker, dim_schur
ns = (4, 5, 5)
def add_box(l, n):
    l = list(l) + [0]
    for i in range(len(l)):
        if i < n and (i == 0 or l[i] < l[i - 1]):
            m = l[:]; m[i] += 1; yield tuple(x for x in m if x)
seeds = [tuple(tuple(x) for x in ast.literal_eval(s)) for s in sys.argv[1].split(';')]
done = set(open(sys.argv[2]).read().split('\n')) if len(sys.argv) > 2 else set()
out = set()
for lam in seeds:
    import itertools
    for trip in itertools.product(*[list(add_box(lam[i], ns[i])) for i in range(3)]):
            new = list(trip)
            # B, C symmetric: normalise lb <= lc
            if new[1] > new[2]: new[1], new[2] = new[2], new[1]
            out.add(tuple(new))
rows = []
for lam in out:
    if sum(lam[0]) != sum(lam[1]) or sum(lam[1]) != sum(lam[2]): continue
    g = kronecker(*lam)
    if not g: continue
    dims = [dim_schur(l, n) for l, n in zip(lam, ns)]
    rows.append((g * math.prod(dims), lam, g, dims, str(lam) in done))
for c, lam, g, dims, dn in sorted(rows): print(lam, g, dims, 'big455' if dn else 'new')
