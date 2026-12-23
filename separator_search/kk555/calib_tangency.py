import sys, numpy as np
from kkgen import *
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
n = 4
cfg = ((0, (0, 1), 1), (1, (0,), 0), (1, (1,), 0), (2, (0,), 0), (2, (1,), 0))
for r in (5, 6, 7):
    a, b, c = (rng.integers(0, P, (r, n)) for _ in range(3))
    Y = np.einsum('li,lj,lk->ijk', a, b, c) % P
    Tt, sizes = kk_tensor(Y, cfg, 2)
    res = [(format(m, '06b'), modrank(flat(Tt, m))) for m in masks_of(sizes, 5000, 30)]
    print(r, sizes, res)
