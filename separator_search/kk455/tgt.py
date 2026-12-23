"""targeted profile: python3 tgt.py ns 'lam' place 'cfg' 'ms1;ms2;..' maskstr rlist [seed]
ranks of the flattening at each r in rlist plus a random tensor of the concise shape."""
import sys, ast
from stackkk import *
ns = tuple(int(x) for x in sys.argv[1].split(',')); lam = ast.literal_eval(sys.argv[2]); pl = sys.argv[3]
cfg = ast.literal_eval(sys.argv[4]); mss = [tuple(int(x) for x in m.split(',')) for m in sys.argv[5].split(';')]
mask = int(sys.argv[6][::-1], 2); rl = [int(x) for x in sys.argv[7].split(',')]
seed = int(sys.argv[8]) if len(sys.argv) > 8 else 3
k = 1 + max(t for _, cp, _ in cfg for t in cp)
rng = np.random.default_rng(seed)
g = kronecker(*lam); dims = tuple(dim_schur(l, n) for l, n in zip(lam, ns)); N = [min(x + 2, 60) for x in dims]
vecs = {r: rvecs(rng, r, ns) for r in rl}
fills = pick_fills(lam, ns, rng, vecs[max(rl)], g)
gpts = tuple(rng.integers(0, P, (N[i], ns[i], ns[i])) for i in range(3))
coeffs = rng.integers(1, P, g)
s = pl if pl == 'gen' else int(pl)
Z = {r: stack3(iso4(lam, fills, vecs[r], gpts), s, coeffs) for r in rl}
nz = Z[max(rl)].shape
fr = [modrank(np.ascontiguousarray(np.moveaxis(Z[max(rl)], i, 0).reshape(nz[i], -1))) for i in range(3)]
Q0 = [rng.integers(0, P, (fr[i], nz[i])) if fr[i] < nz[i] else None for i in range(3)]
Z = {r: quotient(Z[r], Q0) for r in rl}; nz = tuple(fr)
Z['gen'] = rng.integers(0, P, nz).astype(np.float64)
for ms in mss:
    Qs = [rng.integers(0, P, (ms[i], nz[i])) if ms[i] != nz[i] else None for i in range(3)]
    out = []
    for r in rl + ['gen']:
        t0 = time.time()
        Tt, sp = kk_tensor(quotient(Z[r], Qs), cfg, k)
        out.append(flat_rank(Tt, sp, mask))
    n = len(sp); dm = math.prod(sp[j][2] for j in range(n) if mask >> j & 1); cd = math.prod(sp[j][2] for j in range(n)) // dm
    print('%s %s %s m=%s mask %s %dx%d ranks r=%s: %s' % (lam, pl, desc(cfg), ms, sys.argv[6], dm, cd, rl + ['gen'], out), flush=True)
