"""Build the list of 455 d=9 components with g >= 2 whose V-stack pass (VN, all 3 directions) is NOT in the logs of
v455a/b/c.  Same enumeration and cost order as sweep_fast.py (ONLYV=1, ROWCAP cost proxy).
Output: all_g2.txt (cost-sorted, 'pos li g dims lam'), remaining.txt (same columns, cost order),
remaining_even.txt / remaining_odd.txt = ONLY files (one lam per line) for v455d9resta / v455d9restb.
Run from isotypic_flattenings/:  python3 ../separator_search/v455d9rest_common/build_list.py"""
import sys, os, glob, itertools, re
sys.path.insert(0, os.getcwd())
from hwv import dim_schur
from isoflat import partitions, kronecker
here = os.path.dirname(os.path.abspath(__file__))
ns, d = (4, 5, 5), 9
def dims_of(lam): return tuple(dim_schur(l, ns[t]) for t, l in enumerate(lam))
def cost_proxy(lam, g):
    dims = dims_of(lam); tot = 0
    for t in range(3):
        n1 = dims[t]; n23 = dims[(t + 1) % 3] * dims[(t + 2) % 3]
        tot += (min(n1, g * n23) + 8) * (min(n1, n23) + 8)
    return g * tot
comps = []
triples = ((l1, l2, l3) for l1 in partitions(d, 4) for l2, l3 in itertools.combinations_with_replacement(partitions(d, 5), 2))
for li, lam in enumerate(triples):
    g = kronecker(*lam)
    if g >= 2: comps.append((cost_proxy(lam, g), li, lam, g))
comps.sort()
done = {}
for f in sorted(glob.glob(here + '/../v455[abc]/logs/*d9*.log')):
    for l in open(f):
        if l.startswith('lam=') and 'NOT CHECKED' not in l:
            g = int(re.search(r' g=(\d+)', l).group(1))
            sp = [int(x) for x in re.search(r'span=([\d,]+)', l).group(1).split(',')]
            if len(sp) == 3 and min(sp) >= g and len(re.findall(r'V\d:', l)) == 3:
                done[l.split(' g=')[0][4:]] = f
with open(here + '/all_g2.txt', 'w') as fa, open(here + '/remaining.txt', 'w') as fr, \
     open(here + '/remaining_even.txt', 'w') as fe, open(here + '/remaining_odd.txt', 'w') as fo:
    j = 0
    for pos, (c, li, lam, g) in enumerate(comps):
        row = '%d %d %d %s %s\n' % (pos, li, g, str(dims_of(lam)).replace(' ', ''), lam)
        fa.write(row)
        if str(lam) not in done:
            fr.write(row); (fe if j % 2 == 0 else fo).write('%s\n' % (lam,)); j += 1
print('g>=2 components', len(comps), 'done', len(done), 'remaining', j)
