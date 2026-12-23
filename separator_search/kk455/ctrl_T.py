# calibration (a): KK flattenings of T itself (dense), random rank r tensors; prints configs that separate q|q+1
import sys, math, numpy as np
from stackkk import *
ns = tuple(int(x) for x in sys.argv[1].split(',')); q = int(sys.argv[2]); k = int(sys.argv[3]); dpmax = int(sys.argv[4]); cap = int(sys.argv[5])
rng = np.random.default_rng(1)
def dense(v): return (np.einsum('ri,rj,rk->ijk', *[x.astype(object) for x in v]) % P).astype(np.float64)
Ts = {r: dense(rvecs(rng, r, ns)) for r in (q - 1, q, q + 1)}
for cfg in configs(k, dpmax):
    if any(len(cp) + dp > ns[i] for i, cp, dp in cfg): continue
    sz = space_sizes(cfg, ns); n = len(sz); tot = math.prod(sz)
    masks = [m for m in range(1 << n) if not m & 1 and max(math.prod(sz[j] for j in range(n) if m >> j & 1), tot // math.prod(sz[j] for j in range(n) if m >> j & 1)) <= cap and min(math.prod(sz[j] for j in range(n) if m >> j & 1), tot // math.prod(sz[j] for j in range(n) if m >> j & 1)) > 1]
    if not masks: continue
    TT = {r: kk_tensor(Ts[r], cfg, k) for r in Ts}
    sp = TT[q][1]
    for m in masks:
        rk = [flat_rank(TT[r][0], sp, m) for r in sorted(Ts)]
        dm = math.prod(sz[j] for j in range(n) if m >> j & 1)
        print(desc(cfg), format(m, '0%db' % n)[::-1], '%dx%d' % (dm, tot // dm), rk, '***' if rk[1] < rk[2] else '', flush=True)
