import sys, os
sys.path.insert(0, '/home/user/kz555d7/separator_search/big555'); sys.path.insert(0, '/home/user/kz555d7/separator_search/kk455')
from stackkk import *
import fastrank, ast
lam = tuple(tuple(x) for x in ast.literal_eval(sys.argv[1])); ns = (5, 5, 5)
rng = np.random.default_rng(1)
g = kronecker(*lam); dims = tuple(dim_schur(l, 5) for l in lam)
rs = [int(x) for x in sys.argv[2].split(',')]
vecs = {r: rvecs(rng, r, ns) for r in rs}
fills = pick_fills(lam, ns, rng, vecs[max(rs)], g)
gp = tuple(rng.integers(0, P, (dims[i], 5, 5)) for i in range(3))
coeffs = rng.integers(1, P, g)
for r in rs:
    Y = iso4(lam, fills, vecs[r], gp); Z = stack3(Y, 'gen', coeffs)
    print(r, [fastrank.rank2(np.ascontiguousarray(np.moveaxis(Z, i, 0).reshape(Z.shape[i], -1)), P) for i in range(3)], flush=True)
