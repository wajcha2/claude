"""python3 make_prom455.py d maxrows  -> promising list for 4,5,5 in degree d (one repr(lam) per line, sweep_fast order).
A component (l1 on C^4, l2 <= l3 on C^5) is listed if g > 0 and for some direction t: source l_t has <= maxrows rows,
the two target partitions have many rows (>= 3 on C^4, >= 4 on C^5) and 2 dim S^{l_t} >= product of target dims
(the make_prom5.py criteria, in all three directions)."""
import sys, itertools
from isoflat import partitions, kronecker
from hwv import dim_schur
ns = (4, 5, 5); d = int(sys.argv[1]); mr = int(sys.argv[2]); minrows = (3, 4, 4)
for l1 in partitions(d, 4):
    for l2, l3 in itertools.combinations_with_replacement(partitions(d, 5), 2):
        lam = (l1, l2, l3); dims = [dim_schur(l, n) for l, n in zip(lam, ns)]
        ok = False
        for t in range(3):
            o = [u for u in range(3) if u != t]
            if len(lam[t]) <= mr and all(len(lam[u]) >= minrows[u] for u in o) and 2 * dims[t] >= dims[o[0]] * dims[o[1]]:
                ok = True
        if ok and kronecker(*lam) > 0:
            print(repr(lam))
