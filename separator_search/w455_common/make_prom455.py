"""python3 make_prom455.py d   (run from isotypic_flattenings/ or with it on PYTHONPATH)
'Promising' component lists for 455 = C^4 (x) C^5 (x) C^5 in degree d, analogous to make_prom5.py, all three directions.
A component lam = (l1 on C^4; l2 <= l3 on C^5, unordered as in sweep_fast.py) is listed if g > 0 and for SOME direction t
  * the source l_t has <= R rows (tier 1: R = 2; tier 2: exactly 3 rows and not already in tier 1),
  * the two target partitions have many rows: >= 3 on C^4, >= 4 on C^5,
  * g * dim S^{l_t} >= dim(target) / 2   (make_prom5's size condition with the multiplicity stack allowed on the source side).
Output (cost = sweep_fast's rowcap cost proxy, ties broken by lam; this order defines the even/odd split):
  prom455_d<d>_t1.txt (+ _even/_odd), prom455_d<d>_t2.txt (+ _even/_odd), prom455_d<d>_table.txt (tier, pos, cost, g, dims, dirs).
even = positions 0,2,4,.. (w455d11a), odd = 1,3,5,.. (w455d11b).
The non-deficiency screen (rank at r = 9 equal to the source or target bound) is NOT a separate pass: sweep_fast computes
the r = 9 rank of every listed component anyway, so a separate screen would cost more than it saves (73% of the screened
3-row components were non-deficient in separator_search/screen3row)."""
import sys, itertools
from isoflat import partitions, kronecker
from hwv import dim_schur
d = int(sys.argv[1]); ns = (4, 5, 5); mins = (3, 4, 4)
def cost(dims, g):
    tot = 0
    for t in range(3):
        n1 = dims[t]; n23 = dims[(t + 1) % 3] * dims[(t + 2) % 3]
        tot += (min(n1, g * n23) + 8) * (min(n1, n23) + 8)
    return g * tot
tiers = {1: [], 2: []}
for l1 in partitions(d, 4):
    for l2, l3 in itertools.combinations_with_replacement(list(partitions(d, 5)), 2):
        lam = (l1, l2, l3); rows = [len(x) for x in lam]
        cand = [t for t in range(3) if rows[t] <= 3 and all(rows[s] >= mins[s] for s in range(3) if s != t)]
        if not cand:
            continue
        g = kronecker(*lam)
        if not g:
            continue
        dims = tuple(dim_schur(l, ns[t]) for t, l in enumerate(lam))
        good = [t for t in cand if 2 * g * dims[t] >= dims[(t + 1) % 3] * dims[(t + 2) % 3]]
        g2 = [t for t in good if rows[t] <= 2]
        if g2:
            tiers[1].append((cost(dims, g), lam, g, dims, g2))
        elif good:
            tiers[2].append((cost(dims, g), lam, g, dims, good))
tab = open('prom455_d%d_table.txt' % d, 'w')
for k in (1, 2):
    tiers[k].sort()
    for suf, sl in (('', slice(None)), ('_even', slice(0, None, 2)), ('_odd', slice(1, None, 2))):
        with open('prom455_d%d_t%d%s.txt' % (d, k, suf), 'w') as f:
            for c, lam, g, dims, good in tiers[k][sl]:
                f.write(repr(lam) + '\n')
    for i, (c, lam, g, dims, good) in enumerate(tiers[k]):
        tab.write('t%d %4d cost=%.2e g=%d dims=%s dirs=%s %r\n' % (k, i, c, g, dims, ','.join(str(t + 1) for t in good), lam))
    print('tier', k, len(tiers[k]))
