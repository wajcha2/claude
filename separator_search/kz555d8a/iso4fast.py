"""kz555d8a: faster isotypic 4-tensor Y4[j, a, b, c] (same values as stackkk.iso4): the three evaluation-point
indices a, b, c are separate output indices of ONE tensor network (iso4 pairs b and c into a product index of
nb*nc columns and re-evaluates the A part for every pair).  Splits the largest point index while the largest
intermediate exceeds CAP elements."""
import numpy as np, opt_einsum as oe
import hwv_fast
CAP = 1 << 26

def _net(fill, vm, pm):
    sym = oe.get_symbol
    bat = [sym(0), sym(1), sym(2)]
    d = sum(len(c) for c in fill[0]); s = [sym(3 + j) for j in range(d)]; nxt = 3 + d; ops = []
    for t in range(3):
        for col in fill[t]:
            ell = len(col); I = sym(nxt); nxt += 1
            ops.append((bat[t] + I, pm[t][ell]))
            ops.append((I + ''.join(s[b] for b in col), vm[t][ell]))
    return ops, ''.join(bat)

def _eval(fill, vm, pm):
    ops, out = _net(fill, vm, pm)
    path, _ = hwv_fast.find_path(ops, out, CAP, 'auto-hq')
    sizes = [next(iter(pm[t].values())).shape[0] for t in range(3)]
    if hwv_fast.largest_intermediate(ops, out, path) > CAP and max(sizes) > 1:
        t = int(np.argmax(sizes)); h = sizes[t] // 2
        A = _eval(fill, vm, hwv_fast._slice_pm(pm, t, 0, h)); B = _eval(fill, vm, hwv_fast._slice_pm(pm, t, h, sizes[t]))
        return np.concatenate([A, B], axis=t)
    return hwv_fast.execute(ops, out, path)

def iso4_fast(lam, fills, vecs, gpts):
    vm, pm = hwv_fast.prepare(vecs, gpts)
    return np.stack([_eval(f, vm, pm) for f in fills]).astype(np.float64) % hwv_fast.p

def fill_cost(fill, dims, r, ns=(5, 5, 5)):
    """flop estimate of _eval for one filling INCLUDING the point-index splitting while the largest intermediate
    exceeds CAP (dummy zero-stride arrays, nothing computed): 2^k * flops of the sliced network."""
    from math import comb
    dims = list(dims); mult = 1
    vm = [{l: np.broadcast_to(0., (comb(ns[t], l),) + (r,) * l) for l in range(1, ns[t] + 1)} for t in range(3)]
    while True:
        pm = [{l: np.broadcast_to(0., (dims[t], comb(ns[t], l))) for l in range(1, ns[t] + 1)} for t in range(3)]
        ops, out = _net(fill, vm, pm)
        path, info = hwv_fast.find_path(ops, out, CAP, 'auto-hq')
        if hwv_fast.largest_intermediate(ops, out, path) <= CAP or max(dims) <= 1:
            return float(info.opt_cost) * mult
        t = int(np.argmax(dims)); dims[t] = (dims[t] + 1) // 2; mult *= 2

def pick_fills_cheap(lam, ns, rng, vecs_high, g, dims, ncand=None):
    """like stackkk.pick_fills (g fillings with independent probes), but candidates tried in order of increasing
    network cost (ncand random fillings, default max(60, 30 g)); falls back to more random fillings if needed."""
    import stackkk
    from hwv import random_fillings
    r = vecs_high[0].shape[0]
    ncand = ncand or max(60, 30 * g)
    scored = []
    while True:   # adaptive: keep sampling (up to 6x) while fewer than 3g candidates are cheap (< 3e10 flops)
        for _ in range(ncand if not scored else 60):
            f = random_fillings(rng, lam); scored.append((fill_cost(f, dims, r, ns), len(scored), f))
        if sum(c < 3e10 for c, _, _ in scored) >= 3 * g or len(scored) >= 6 * ncand: break
    cands = [f for _, _, f in sorted(scored, key=lambda t: (t[0], t[1]))]
    ncand = len(cands)
    G = tuple(rng.integers(0, stackkk.P, (8, n, n)) for n in ns)
    fills, probes = [], []
    k = 0
    while len(fills) < g and k < 100 * g + ncand:
        f = cands[k] if k < len(cands) else random_fillings(rng, lam); k += 1
        Pq = stackkk.probe3(lam, f, vecs_high, G)
        if np.any(Pq) and stackkk.modrank(np.array([q.ravel() for q in probes] + [Pq.ravel()])) == len(fills) + 1:
            fills.append(f); probes.append(Pq)
    assert len(fills) == g, 'only %d of %d fillings' % (len(fills), g)
    return fills
