"""Generalised Koszul flattenings (gkk blocks: wedge any subset of the L-slots together, Koszul shifts dp) of
matrix-word covariants of X_i = T_i T_0^{-1} (i = 1..4, L = C^4, M = C^5):
   CC:  C_ab C_cd        CX: C_ab X_c      XC: X_c C_ab     XCX: X_a C_bc X_d     XXX: X_a X_b X_c
   CXC: C_ab X_c C_de (6 L-slots)  CCC (6)
as tensors in L^{(x) m} (x) M (x) M'.  Rank profiles at random rank-r tensors (r = 8, 9, 10 for 555).
usage: python3 wordscan.py WORD [--n 5] [--rs 8,9,10] [--dpmax 2] [--dpM 2] [--cap 4000] [--seed 1]"""
import argparse, math, sys, itertools
import numpy as np
sys.path.insert(0, '../kk555')
from gkk import gkk_tensor, gconfigs, gdesc
from kkgen import masks_of, flat, modrank
import lammod
from lammod import P
ap = argparse.ArgumentParser()
ap.add_argument('word'); ap.add_argument('--n', type=int, default=5); ap.add_argument('--nL', type=int, default=0); ap.add_argument('--rs', default='8,9,10')
ap.add_argument('--dpmax', type=int, default=2); ap.add_argument('--dpM', type=int, default=2); ap.add_argument('--cap', type=int, default=4000)
ap.add_argument('--seed', type=int, default=1); ap.add_argument('--maxtot', type=float, default=4e7); ap.add_argument('--minside', type=int, default=6); ap.add_argument('--maxmasks', type=int, default=8)
a = ap.parse_args()
rng = np.random.default_rng(a.seed)
m = a.n; nL = a.nL if a.nL else a.n - 1
rs = [int(x) for x in a.rs.split(',')]

def word_tensor(X, C, word):
    mm = lambda *A: np.linalg.multi_dot(A) if len(A) > 2 else A[0] @ A[1]
    def prod(*A):
        R = A[0]
        for B in A[1:]: R = (R @ B) % P
        return R
    Xs = [x % P for x in X]
    if word == 'CC':
        Y = np.zeros((nL,) * 4 + (m, m), dtype=np.int64)
        for a_, b, c, d in itertools.product(range(nL), repeat=4): Y[a_, b, c, d] = prod(C[a_, b], C[c, d])
    elif word == 'CX':
        Y = np.zeros((nL,) * 3 + (m, m), dtype=np.int64)
        for a_, b, c in itertools.product(range(nL), repeat=3): Y[a_, b, c] = prod(C[a_, b], Xs[c])
    elif word == 'XC':
        Y = np.zeros((nL,) * 3 + (m, m), dtype=np.int64)
        for a_, b, c in itertools.product(range(nL), repeat=3): Y[a_, b, c] = prod(Xs[c], C[a_, b])
    elif word == 'XCX':
        Y = np.zeros((nL,) * 4 + (m, m), dtype=np.int64)
        for a_, b, c, d in itertools.product(range(nL), repeat=4): Y[a_, b, c, d] = prod(Xs[a_], C[b, c], Xs[d])
    elif word == 'XXX':
        Y = np.zeros((nL,) * 3 + (m, m), dtype=np.int64)
        for a_, b, c in itertools.product(range(nL), repeat=3): Y[a_, b, c] = prod(Xs[a_], Xs[b], Xs[c])
    elif word == 'XX':
        Y = np.zeros((nL,) * 2 + (m, m), dtype=np.int64)
        for a_, b in itertools.product(range(nL), repeat=2): Y[a_, b] = prod(Xs[a_], Xs[b])
    elif word == 'CXC':
        Y = np.zeros((nL,) * 5 + (m, m), dtype=np.int64)
        for a_, b, c, d, e in itertools.product(range(nL), repeat=5): Y[a_, b, c, d, e] = prod(C[a_, b], Xs[c], C[d, e])
    else:
        raise ValueError(word)
    return Y % P

pts = []
for r in rs:
    C, X = lammod.commut(rng, r, nL, m)
    pts.append(('T%d' % r, word_tensor(X, C, a.word)))
ds = pts[0][1].shape; nLs = len(ds) - 2
print('# wordscan %s n=%d rs=%s dpmax=%d dpM=%d cap=%d P=%d seed=%d shape %s' % (a.word, m, rs, a.dpmax, a.dpM, a.cap, P, a.seed, ds)); sys.stdout.flush()
nt = nsep = nz = 0
seen = set()
for blocks in gconfigs(ds, 1, [list(range(nLs)), [nLs], [nLs + 1]], a.dpmax):
    if any(dp > a.dpM for mm_, dp in blocks if mm_[0][0] >= nLs): continue
    sizes = []
    for mm_, dp in blocks:
        nn = ds[mm_[0][0]]; sizes.append(math.comb(nn, len(mm_) + dp))
        if dp: sizes.append(math.comb(nn, dp))
    if math.prod(sizes) > a.maxtot or 0 in sizes: continue
    mks = masks_of(sizes, a.cap, a.minside)
    if not mks: continue
    def bal(mk):
        dm = math.prod(sizes[j] for j in range(len(sizes)) if mk >> j & 1); return -min(dm, math.prod(sizes) // dm)
    mks = sorted(mks, key=bal)[:a.maxmasks]
    Ts = {nm: gkk_tensor(Y, blocks, 1)[0] for nm, Y in pts}
    if not np.any(Ts[pts[-1][0]]): nz += 1; continue
    for mk in mks:
        Fl = flat(Ts[pts[-2][0]], mk); side = min(Fl.shape); nt += 1
        rprev = modrank(Fl)
        if rprev == side: continue
        rgen = modrank(flat(Ts[pts[-1][0]], mk))
        prof = [modrank(flat(Ts[nm], mk)) for nm, _ in pts[:-2]] + [rprev, rgen]
        key = (gdesc(blocks), tuple(prof), side)
        tag = ''
        if prof[-2] < prof[-1]: tag = '   *** SEP T%d<T%d' % (rs[-2], rs[-1]); nsep += 1
        if prof[0] < prof[-1] or tag:
            print('%s mask %s side %d ranks %s%s' % (gdesc(blocks), format(mk, '0%db' % len(sizes))[::-1], side, prof, tag)); sys.stdout.flush()
print('# done: %d flattenings, %d SEP, %d zero configs' % (nt, nsep, nz))
