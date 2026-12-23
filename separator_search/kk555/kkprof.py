"""Rank profiles r -> rank of KK / Koszul flattenings of a (stacked) isotypic tensor, to find sensitive sizes.
usage: python3 kkprof.py n d "l|m|n" r1,r2,... --ms a,b,c --merge s|gen [--ks 1,2] [--family tang1] [--cap 3000]"""
import argparse, sys, time, math
from kkgen import *
ap = argparse.ArgumentParser()
ap.add_argument('n', type=int); ap.add_argument('d', type=int); ap.add_argument('comp'); ap.add_argument('rs')
ap.add_argument('--ms', default='5,5,5'); ap.add_argument('--merge', default='gen'); ap.add_argument('--ks', default='1,2')
ap.add_argument('--dpmax', type=int, default=2); ap.add_argument('--family', default='tang1'); ap.add_argument('--cap', type=int, default=3000)
ap.add_argument('--minside', type=int, default=16); ap.add_argument('--maxmasks', type=int, default=4)
ap.add_argument('--maxtot', type=float, default=1.5e7); ap.add_argument('--seed', type=int, default=1)
ap.add_argument('--only', default='')
a = ap.parse_args()
n = a.n; lam = tuple(tuple(int(c) for c in s) for s in a.comp.split('|'))
rs = [int(x) for x in a.rs.split(',')]
rng = np.random.default_rng(a.seed)
g = kronecker(*lam); dims = [dim_schur(l, n) for l in lam]
ms = [min(int(x), dd) for x, dd in zip(a.ms.split(','), dims)]
V = {r: tuple(rng.integers(0, P, (r, n)) for _ in range(3)) for r in rs}
fills = find_fills(lam, n, g, rng, V[rs[-1]])
gs = [rng.integers(0, P, (ms[i], n, n)) for i in range(3)]
Y4 = {r: stacked_Y4(lam, fills, V[r], *gs) for r in rs}
if a.merge == 'gen':
    c = rng.integers(0, P, g); Ys = {r: np.tensordot(c, Y, axes=([0], [0])) % P for r, Y in Y4.items()}
else:
    Ys = {r: merge(Y, int(a.merge)) for r, Y in Y4.items()}
ds = Ys[rs[0]].shape
print('# kkprof %s g=%d dims=%s ms=%s merge=%s Y%s r=%s' % (a.comp, g, dims, ms, a.merge, ds, rs)); sys.stdout.flush()
for k in [int(x) for x in a.ks.split(',')]:
    for cfg in all_configs(ds, k, a.dpmax):
        dsc = desc(cfg)
        if a.only and a.only not in dsc: continue
        if k == 2:
            nb2 = sum(1 for (i, cp, dp) in cfg if len(cp) == 2)
            if a.family == 'tang1' and (nb2 != 1 or sum(dp for (i, cp, dp) in cfg if len(cp) == 1) > 1): continue
        sizes = cfg_sizes(cfg, ds)
        if math.prod(sizes) > a.maxtot: continue
        mks = masks_of(sizes, a.cap, a.minside, space_perms(cfg, k))
        def bal(mk):
            dm = math.prod(sizes[j] for j in range(len(sizes)) if mk >> j & 1); return -min(dm, math.prod(sizes) // dm)
        mks = sorted(mks, key=bal)[:a.maxmasks]
        if not mks: continue
        Ts = {r: kk_tensor(Ys[r], cfg, k)[0] for r in rs}
        for mk in mks:
            F = flat(Ts[rs[0]], mk); side = min(F.shape)
            prof = [modrank(flat(Ts[r], mk)) for r in rs]
            print('k=%d [%s] mask %s %s  %s%s' % (k, dsc, format(mk, '0%db' % len(sizes))[::-1], F.shape, prof,
                  '  ***' if len(prof) > 1 and prof[-2] < prof[-1] else '')); sys.stdout.flush()
