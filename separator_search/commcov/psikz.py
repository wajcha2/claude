"""Koszul-type (gkk) flattenings of the KK quadric Psi(C) in S^2M (x) S^2M' (the only quadric vanishing on R_1),
viewed as 4-tensor M (x) M (x) M' (x) M'.  On R_k Psi = sum of C(k,2) cross terms.  Profiles R1..R5, T8..T10."""
import sys, math, itertools
import numpy as np
sys.path.insert(0, '../kk555')
from gkk import gkk_tensor, gconfigs, gdesc
from kkgen import masks_of, flat, modrank
import lammod
from psi import Psi
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 3)
pts = [('R%d' % k, lammod.Rk(rng, k)) for k in range(1, 6)] + [('T%d' % r, lammod.commut(rng, r)[0]) for r in (8, 9, 10)]
Ys = {nm: Psi(C) for nm, C in pts}
ds = (5, 5, 5, 5)
nt = 0
for groups in ([[0], [1], [2], [3]], [[0, 2], [1], [3]]):
    for blocks in gconfigs(ds, 1, groups, 3):
        sizes = []
        for mm, dp in blocks:
            sizes.append(math.comb(5, len(mm) + dp))
            if dp: sizes.append(math.comb(5, dp))
        Ts = {nm: gkk_tensor(Y, blocks, 1)[0] for nm, Y in Ys.items()}
        for mk in masks_of(sizes, 6000, 4):
            prof = [modrank(flat(Ts[nm], mk)) for nm, _ in pts]; nt += 1
            side = min(flat(Ts['R1'], mk).shape)
            tag = ' *** R4<R5' if prof[3] < prof[4] else ''
            if prof[-2] < prof[-1]: tag += ' *** T9<T10'
            print('%s mask %s side %d ranks %s%s' % (gdesc(blocks), format(mk, '0%db' % len(sizes))[::-1], side, prof, tag)); sys.stdout.flush()
print('# done %d' % nt)
