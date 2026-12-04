import sys, json
sys.path.insert(0, '/home/user/repo/isotypic_flattenings/combined'); sys.path.insert(0, '/home/user/repo/isotypic_flattenings')
from combflat import Context
ns = tuple(int(x) for x in sys.argv[1].split(',')); r = int(sys.argv[2]); dmax = int(sys.argv[3])
for d in range(1, dmax + 1):
    hits = []
    for dirn in range(3):
        ctx = Context(ns, d, [r, r + 1], seed=5, dirn=dirn, cache=None, verbose=False)
        for (lam, mu, nu), g in ctx.g.items():
            for k, l in {(1, 1), (1, g), (g, 1)}:
                rk, ex = ctx.block_rank([(lam, k)], [((mu, nu), l)])
                if rk[1] > rk[0]:
                    hits.append((dirn, lam, mu, nu, g, k, l, rk, ex))
    print(json.dumps(dict(ns=ns, r=r, d=d, hits=hits)), flush=True)
    if hits: break
