"""KK / Koszul flattenings of the commutator covariant of 555 tensors (level-1 reformulation, METHODS section 7):
X_i = T_i T_0^{-1} (i=1..4), C_ij = [X_i, X_j] in Lambda^2 L (x) M (x) M' (L = C^4).  sigma_9(555) maps into
R_4 (codim 6 in C-space, while the level-1 variety has codim 6 < 8 in X-space but is proper), so a flattening of C(T)
whose rank is lower on rank-9 T than on rank-10 T is a separator.
usage: python3 level1kk.py r1,r2,.. [--k 1,2] [--dpmax 3] [--cap 5000] [--groups all] [--seed 1]"""
import argparse, math, itertools, sys
import numpy as np
from kkgen import *
ap = argparse.ArgumentParser()
ap.add_argument('rs'); ap.add_argument('--ks', default='1,2'); ap.add_argument('--dpmax', type=int, default=3)
ap.add_argument('--cap', type=int, default=5000); ap.add_argument('--minside', type=int, default=4); ap.add_argument('--seed', type=int, default=1)
ap.add_argument('--groups', default='L2,LLM,LML,LL'); ap.add_argument('--family', default='all'); ap.add_argument('--n', type=int, default=5)
a = ap.parse_args()
rs = [int(x) for x in a.rs.split(',')]
rng = np.random.default_rng(a.seed)
n = a.n

def inv_mod(A):
    import sympy
    return np.array(sympy.Matrix(A.tolist()).inv_mod(P).tolist(), dtype=np.int64)

def commut(r):
    U, V, W = (rng.integers(0, P, (r, n)) for _ in range(3))
    T = np.einsum('li,lj,lk->ijk', U, V, W) % P          # T[i] = slice i (B x C)
    Ti = inv_mod(T[0])
    X = [(T[i] @ Ti) % P for i in range(1, n)]
    L = n - 1
    C4 = np.zeros((L, L, n, n), dtype=np.int64)
    for i in range(L):
        for j in range(L):
            C4[i, j] = (X[i] @ X[j] - X[j] @ X[i]) % P
    return C4

C4s = {r: commut(r) for r in rs}
L = n - 1
pairs = list(itertools.combinations(range(L), 2))
def grouped(C4, gname):
    if gname == 'L2':   # Lambda^2 L x M x M'
        return np.array([C4[i, j] for i, j in pairs])
    if gname == 'LLM':  # L x (L M) x M'
        return C4.reshape(L, L * n, n)
    if gname == 'LML':  # (L M) x L x M'   (same up to order) -> use L x L x (M M')
        return np.transpose(C4, (0, 2, 1, 3)).reshape(L * n, L, n)
    if gname == 'LL':
        return C4.reshape(L, L, n * n)
print('# level1kk r=%s p=%d' % (rs, P))
for r in rs:
    M20 = np.transpose(C4s[r], (0, 2, 1, 3)).reshape(L * n, L * n)
    print('r=%d  20x20 (L M)x(L M\') rank %d; (L L)x(M M\') rank %d' % (r, modrank(M20), modrank(C4s[r].reshape(L * L, n * n))))
for gname in a.groups.split(','):
    Ys = {r: grouped(C4s[r], gname) % P for r in rs}
    ds = Ys[rs[0]].shape
    for k in [int(x) for x in a.ks.split(',')]:
        for cfg in all_configs(ds, k, a.dpmax):
            if k == 2 and a.family == 'tang1':
                nb2 = sum(1 for (i, cp, dp) in cfg if len(cp) == 2)
                if nb2 != 1 or sum(dp for (i, cp, dp) in cfg if len(cp) == 1) > 1: continue
            sizes = cfg_sizes(cfg, ds)
            if math.prod(sizes) > 3e7: continue
            mks = masks_of(sizes, a.cap, a.minside, space_perms(cfg, k))
            if not mks: continue
            Ts = {r: kk_tensor(Ys[r], cfg, k)[0] for r in rs}
            for mk in mks:
                prof = [modrank(flat(Ts[r], mk)) for r in rs]
                side = min(flat(Ts[rs[0]], mk).shape)
                tag = ''
                if prof[-2] < prof[-1]: tag = '   *** SEP %d|%d' % (rs[-2], rs[-1])
                if prof[-2] < prof[-1] or len(set(prof)) > 1 and prof[-1] < side:
                    print('%s Y%s k=%d [%s] mask %s side %d ranks %s%s' % (gname, ds, k, desc(cfg), format(mk, '0%db' % len(sizes))[::-1], side, prof, tag)); sys.stdout.flush()
    print('# group %s done' % gname); sys.stdout.flush()
