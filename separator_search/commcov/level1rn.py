"""Flattenings of C in Lambda^2 L (x) M (x) M' on the secant varieties R_k = {sum_{s<=k} Alt_L(u_s (x) v_s)},
u_s in L (x) M, v_s in L (x) M' (the level-1 relaxation of 555 rank r = 5 + k), and on C(T) for random rank-r T.
Looking for flattenings with rank(R_4) < rank(C(T), r = 10).  Prints the rank profile over k = 1..5 and r = 9, 10.
usage: python3 level1r.py --ks 1,2 --dpmax 2 --dpM 2 --cap 5000 [--allmasks]"""
import argparse, math, sys, itertools
import numpy as np
from gkk import *
from kkgen import masks_of
ap = argparse.ArgumentParser()
ap.add_argument('--ks', default='1'); ap.add_argument('--dpmax', type=int, default=2); ap.add_argument('--dpM', type=int, default=2)
ap.add_argument('--cap', type=int, default=5000); ap.add_argument('--minside', type=int, default=4); ap.add_argument('--seed', type=int, default=1)
ap.add_argument('--maxmasks', type=int, default=0); ap.add_argument('--minL', type=int, default=0)
ap.add_argument('--maxtot', type=float, default=3e7); ap.add_argument('--n', type=int, default=5); ap.add_argument('--rs', default='9,10')
a = ap.parse_args()
n = a.n; L = a.n - 1
rng = np.random.default_rng(a.seed)
def inv_mod(A):
    import sympy
    return np.array(sympy.Matrix(A.tolist()).inv_mod(P).tolist(), dtype=np.int64)
def commut(r):
    U, V, W = (rng.integers(0, P, (r, n)) for _ in range(3))
    T = np.einsum('li,lj,lk->ijk', U, V, W) % P
    Ti = inv_mod(T[0]); X = [(T[i] @ Ti) % P for i in range(1, n)]
    C4 = np.zeros((L, L, n, n), dtype=np.int64)
    for i in range(L):
        for j in range(L):
            C4[i, j] = (X[i] @ X[j] - X[j] @ X[i]) % P
    return C4
def Rk(k):
    U = rng.integers(0, P, (k, L, n)); V = rng.integers(0, P, (k, L, n))
    N = np.einsum('sia,sjb->ijab', U, V) % P
    return (N - np.transpose(N, (1, 0, 2, 3))) % P
rs_ = [int(x) for x in a.rs.split(',')]
pts = [('R%d' % k, Rk(k)) for k in range(1, n + 1)] + [('T%d' % r, commut(r)) for r in rs_]
NK = n
ds = pts[0][1].shape
print('# level1r ks=%s dpmax=%d dpM=%d cap=%d p=%d seed=%d   profile order: %s' % (a.ks, a.dpmax, a.dpM, a.cap, P, a.seed, [p[0] for p in pts]))
sys.stdout.flush()
nt = nsep = 0
for k in [int(x) for x in a.ks.split(',')]:
    seen = set()
    for blocks in gconfigs(ds, k, [[0, 1], [2], [3]], a.dpmax):
        Lb = [len(m) for m, dp in blocks if m[0][0] in (0, 1)]
        if max(Lb) < a.minL: continue
        if any(dp > a.dpM for m, dp in blocks if m[0][0] >= 2): continue
        if k > 1:
            par = list(range(k))
            def fnd(x):
                while par[x] != x: x = par[x]
                return x
            for m, dp in blocks:
                for (f, t) in m[1:]: par[fnd(t)] = fnd(m[0][1])
            if len({fnd(t) for t in range(k)}) > 1: continue
        keys = []
        for pm in itertools.permutations(range(k)):
            for sw in (0, 1):
                mp = lambda f: (1 - f) if (sw and f < 2) else f
                keys.append(tuple(sorted((tuple(sorted((mp(f), pm[t]) for f, t in m)), dp) for m, dp in blocks)))
        key = min(keys)
        if key in seen: continue
        seen.add(key)
        sizes = []
        for m, dp in blocks:
            nn = ds[m[0][0]]; sizes.append(math.comb(nn, len(m) + dp))
            if dp: sizes.append(math.comb(nn, dp))
        if math.prod(sizes) > a.maxtot: continue
        mks = masks_of(sizes, a.cap, a.minside)
        if not mks: continue
        if a.maxmasks:
            def bal(mk):
                dm = math.prod(sizes[j] for j in range(len(sizes)) if mk >> j & 1); return -min(dm, math.prod(sizes) // dm)
            mks = sorted(mks, key=bal)[:a.maxmasks]
        Ts = {nm: gkk_tensor(C, blocks, k)[0] for nm, C in pts}
        for mk in mks:
            F9 = flat(Ts['T%d' % rs_[-2]], mk); side = min(F9.shape); r9 = modrank(F9); nt += 1
            if r9 == side: continue
            r10 = modrank(flat(Ts['T%d' % rs_[-1]], mk))
            prof = [modrank(flat(Ts[nm], mk)) for nm, _ in pts[:NK]] + [r9, r10]
            tag = '   *** SEP' if r9 < r10 else ''
            if r9 < r10: nsep += 1
            if prof[0] < prof[NK - 1] or tag:
                print('k=%d %s mask %s side %d ranks %s%s' % (k, gdesc(blocks), format(mk, '0%db' % len(sizes))[::-1], side, prof, tag)); sys.stdout.flush()
    print('# k=%d done (%d flattenings, %d SEP)' % (k, nt, nsep)); sys.stdout.flush()
