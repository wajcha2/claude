"""python3 make_prom455.py d [maxrows_src] [ratio]  (run with PYTHONPATH=isotypic_flattenings)
'Promising' components for C^4 (x) C^5 (x) C^5 in degree d, analogue of make_prom5.py for all three directions.
A component lam = (l1 on C^4, l2 <= l3 on C^5 as enumerated by sweep_fast.py) is listed if g > 0 and for at least one
direction t (source = factor t, targets = the other two):
  * the source partition has <= maxrows_src rows (default 2),
  * a target on C^4 has >= 3 rows, a target on C^5 has >= 4 rows,
  * ratio * dim(source) >= dim(target1) * dim(target2)   (default ratio 2, as in make_prom5.py).
Output: one line per component 'repr(lam)  # g dims dirs cost', sorted by sweep_fast's cost proxy (rowcap mode)."""
import sys, itertools
from isoflat import partitions, kronecker
from hwv import dim_schur
d = int(sys.argv[1]); MR = int(sys.argv[2]) if len(sys.argv) > 2 else 2; RATIO = float(sys.argv[3]) if len(sys.argv) > 3 else 2
ns = (4, 5, 5); minrows = (3, 4, 4)
out = []
for l1 in partitions(d, 4):
    for l2, l3 in itertools.combinations_with_replacement(partitions(d, 5), 2):
        lam = (l1, l2, l3)
        dims = [dim_schur(l, ns[t]) for t, l in enumerate(lam)]
        dirs = []
        for t in range(3):
            a, b = (t + 1) % 3, (t + 2) % 3
            if len(lam[t]) <= MR and len(lam[a]) >= minrows[a] and len(lam[b]) >= minrows[b] and RATIO * dims[t] >= dims[a] * dims[b]:
                dirs.append(t + 1)
        if not dirs:
            continue
        g = kronecker(*lam)
        if not g:
            continue
        tot = 0
        for t in range(3):
            n1 = dims[t]; n23 = dims[(t + 1) % 3] * dims[(t + 2) % 3]
            tot += (min(n1, g * n23) + 8) * (min(n1, n23) + 8)
        out.append((g * tot, lam, g, dims, dirs))
out.sort()
for cost, lam, g, dims, dirs in out:
    print('%r  # g=%d dims=%s dirs=%s cost=%.2e' % (lam, g, tuple(dims), dirs, cost))
