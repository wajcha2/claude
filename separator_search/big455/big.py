"""Large-matrix Koszul / multi-factor-wedge (k=1) flattenings of (stacked) isotypic tensors, exact rank mod p via
fastrank.frank (random compression + recursive LU).  Agent big455.  Reuses kk455/stackkk.py (iso4, stack3, quotient,
kk_tensor)."""
import sys, os, math, time, itertools
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'kk455'))
sys.path.insert(0, HERE)
from stackkk import *          # sets P from env PRIME (default 524287) on isoflat/hwv/hwv_fast
import stackkk, isoflat, hwv, hwv_fast
isoflat.p = P; hwv.p = P; hwv_fast.p = P
import fastrank
assert fastrank.P == P

def build_Y4(ns, lam, rs, seed, Nmax=60, extra=2, Nlist=None):
    rng = np.random.default_rng(seed)
    g = kronecker(*lam); dims = tuple(dim_schur(l, n) for l, n in zip(lam, ns))
    N = Nlist or [min(x + extra, Nmax) for x in dims]
    vecs = {r: rvecs(rng, r, ns) for r in rs}
    fills = pick_fills(lam, ns, rng, vecs[max(rs)], g)
    gpts = tuple(rng.integers(0, P, (N[i], ns[i], ns[i])) for i in range(3))
    coeffs = rng.integers(1, P, g)
    t0 = time.time()
    Y4 = {r: iso4(lam, fills, vecs[r], gpts) for r in rs}
    return Y4, dict(g=g, dims=dims, N=N, tY=time.time() - t0, rng=rng, coeffs=coeffs)

def Z_from(Y4, place, info):
    """concise 3-tensors Z[r] (M placed at `place`), Z['gen'] random of the same shape; adds fr/frs to a copy of info."""
    rng = info['rng']; rs = sorted(Y4)
    s = place if place == 'gen' else int(place)
    Z = {r: stack3(Y4[r], s, info['coeffs']) for r in rs}
    rmax = max(rs); nz = Z[rmax].shape
    fr = [fastrank.frank(np.ascontiguousarray(np.moveaxis(Z[rmax], i, 0).reshape(nz[i], -1))) for i in range(3)]
    frs = {r: [fastrank.frank(np.ascontiguousarray(np.moveaxis(Z[r], i, 0).reshape(nz[i], -1))) for i in range(3)] for r in rs}
    Q0 = [rng.integers(0, P, (fr[i], nz[i])) if fr[i] < nz[i] else None for i in range(3)]
    Z = {r: quotient(Z[r], Q0) for r in rs}
    Z['gen'] = rng.integers(0, P, tuple(fr)).astype(np.float64)
    inf = dict(info); inf.update(fr=fr, frs=frs)
    return Z, inf

def build_Z(ns, lam, place, rs, seed, Nmax=60, extra=2, Nlist=None):
    Y4, info = build_Y4(ns, lam, rs, seed, Nmax, extra, Nlist)
    return Z_from(Y4, place, info)

def koszul_matrix(Z, cfg, mask):
    T, sp = kk_tensor(Z, cfg, 1)
    n = len(sp)
    dom = [j for j in range(n) if mask >> j & 1]; cod = [j for j in range(n) if not mask >> j & 1]
    M = np.transpose(T, dom + cod).reshape(math.prod(sp[j][2] for j in dom), -1)
    return M, sp

def sides(cfg, ms, mask):
    s = space_sizes(cfg, ms)
    dm = math.prod(s[j] for j in range(len(s)) if mask >> j & 1)
    return dm, math.prod(s) // dm

def masks_for(cfg):
    """masks (space 0 always in codomain) with J and I of each shifted block on opposite sides."""
    nsp = sum(2 if dp else 1 for _, _, dp in cfg)
    pairs, pos = [], 0
    for (_, _, dp) in cfg:
        if dp: pairs.append((pos, pos + 1)); pos += 2
        else: pos += 1
    out = []
    for mask in range(1 << nsp):
        if mask & 1: continue
        if any((mask >> u & 1) == (mask >> v & 1) for u, v in pairs): continue
        out.append(mask)
    return out, nsp

def flat_ranks(Z, cfg, ms, mask, keys, rng):
    Qs = [rng.integers(0, P, (ms[i], Z['gen'].shape[i])) if ms[i] != Z['gen'].shape[i] else None for i in range(3)]
    out = {}
    for r in keys:
        t0 = time.time()
        M, sp = koszul_matrix(quotient(Z[r], Qs), cfg, mask)
        out[r] = fastrank.frank(M, rng); del M
    return out, Qs
