"""Re-check one KK-of-stacked-isotypic flattening with fresh seeds (and optionally a second prime via env PRIME).
usage: PRIME=524269 python3 verify.py n0,n1,n2 q 'lam' place 'cfg' ms mask [--seeds 11,12] [--k 2]
  cfg = python tuple ((i, copies, dp), ...) as in stackkk (copies 0-based), ms = quotient dims 'm0,m1,m2',
  mask = bit string as printed by scan.py (bit j = space j in the domain, printed reversed: string[j])."""
import sys, ast, argparse
from stackkk import *
ap = argparse.ArgumentParser()
ap.add_argument('ns'); ap.add_argument('q', type=int); ap.add_argument('lam'); ap.add_argument('place')
ap.add_argument('cfg'); ap.add_argument('ms'); ap.add_argument('mask')
ap.add_argument('--seeds', default='11,12'); ap.add_argument('--extra', type=int, default=2); ap.add_argument('--Nmax', type=int, default=60)
a = ap.parse_args()
ns = tuple(int(x) for x in a.ns.split(',')); q = a.q
lam = ast.literal_eval(a.lam); cfg = ast.literal_eval(a.cfg); ms = tuple(int(x) for x in a.ms.split(','))
mask = int(a.mask[::-1], 2); k = 1 + max(t for _, cp, _ in cfg for t in cp)
g = kronecker(*lam); dims = tuple(dim_schur(l, n) for l, n in zip(lam, ns))
N = [min(x + a.extra, a.Nmax) for x in dims]
for seed in [int(s) for s in a.seeds.split(',')]:
    rng = np.random.default_rng(seed)
    rs = (q - 1, q, q, q + 1)
    vecs = [rvecs(rng, r, ns) for r in rs]
    fills = pick_fills(lam, ns, rng, vecs[-1], g)
    gpts = tuple(rng.integers(0, P, (N[i], ns[i], ns[i])) for i in range(3))
    coeffs = rng.integers(1, P, g)
    s = a.place if a.place == 'gen' else int(a.place)
    Zs = [stack3(iso4(lam, fills, v, gpts), s, coeffs) for v in vecs]
    nz = Zs[-1].shape
    fr = [modrank(np.ascontiguousarray(np.moveaxis(Zs[-1], i, 0).reshape(nz[i], -1))) for i in range(3)]
    Q0 = [rng.integers(0, P, (fr[i], nz[i])) if fr[i] < nz[i] else None for i in range(3)]
    Qs = [rng.integers(0, P, (ms[i], fr[i])) if ms[i] != fr[i] else None for i in range(3)]
    out = []
    for Z in Zs:
        Tt, sp = kk_tensor(quotient(quotient(Z, Q0), Qs), cfg, k)
        out.append(flat_rank(Tt, sp, mask))
    print('P=%d seed %d lam %s place %s cfg %s m=%s mask %s: ranks r=%d,%d,%d,%d -> %s%s' % (
        P, seed, lam, a.place, desc(cfg), ms, a.mask, *rs, out, '  SEPARATES' if max(out[1], out[2]) < out[3] else ''), flush=True)
