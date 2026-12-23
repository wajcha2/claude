"""Scan of large k=1 (Koszul / multi-factor-wedge) flattenings of (stacked) isotypic tensors.  Agent big455.

Rule learned on 444 d=5 (311|221|221) Koszul p=2 (big455 calibration): the rank-6 defect (12) is visible only if
the plain (unwedged) factor on the SMALLER side of the flattening is kept at its FULL concise dimension (any
quotient of it kills the defect), while the wedged factor and the plain factor on the bigger side may be quotiented
as long as the generic map stays injective on the small side.  So for every config/mask/orientation:
plain factors on the small side = full concise dim; wedged factors m_i as large as the size limits allow; plain
factors on the big side reduced to the minimum keeping big >= small + margin.

usage: python3 bigscan.py ns d q [--lams 'lam;..'] [--place gen,0,1,2] [--smax 8000] [--ent 6e7] [--log F]
per flattening: rank at q; if < small side: rank at q+1; if equal: rank of a random tensor of the concise shape (gen).
'*** SEPARATES' = rank(q) < rank(q+1)."""
import argparse, ast, json
from big import *

ap = argparse.ArgumentParser()
ap.add_argument('ns'); ap.add_argument('d', type=int); ap.add_argument('q', type=int)
ap.add_argument('--lams', default=''); ap.add_argument('--place', default='gen,0,1,2')
ap.add_argument('--smax', type=int, default=8000); ap.add_argument('--ent', type=float, default=6e7)
ap.add_argument('--lmax', type=int, default=40000)
ap.add_argument('--wmax', type=float, default=2e7); ap.add_argument('--dpmax', type=int, default=2)
ap.add_argument('--nwedge', default='1,2,3'); ap.add_argument('--Nmax', type=int, default=400)
ap.add_argument('--maxcost', type=float, default=2e7); ap.add_argument('--seed', type=int, default=1)
ap.add_argument('--gmin', type=int, default=1); ap.add_argument('--gmax', type=int, default=99)
ap.add_argument('--maxdim', type=int, default=10 ** 9, help='skip components with a Schur dim > this')
ap.add_argument('--gen', type=int, default=2000, help='compute gen rank when rank(q)=rank(q+1)<S and S<=this'); ap.add_argument('--resume', default='')
ap.add_argument('--worker', type=int, default=0); ap.add_argument('--nworkers', type=int, default=1)
ap.add_argument('--dry', type=int, default=0)
ap.add_argument('--dp3max', type=int, default=1, help='3-wedge configs: 1 = only (1,1,1), 2 = also one dp=2')
ap.add_argument('--maxflat', type=int, default=10 ** 9, help='max flattenings per component/placement (largest S first)')
a = ap.parse_args()
ns = tuple(int(x) for x in a.ns.split(',')); d, q = a.d, a.q
nwedge = [int(x) for x in a.nwedge.split(',')]
done = set()
for lf in a.resume.split(':'):
    if lf and os.path.exists(lf):
        done |= {l.split(' DONE')[0][5:] for l in open(lf) if l.startswith('#END ')}

if a.lams:
    lams = [tuple(tuple(l) for l in ast.literal_eval(x)) for x in a.lams.split(';')]
else:
    lams = []
    for la in partitions(d, ns[0]):
        for lb in partitions(d, ns[1]):
            for lc in partitions(d, ns[2]):
                if ns[1] == ns[2] and lb > lc: continue
                if ns[0] == ns[1] == ns[2] and not (la <= lb <= lc): continue
                g = kronecker(la, lb, lc)
                if g < max(1, a.gmin) or g > a.gmax: continue
                dd = [dim_schur(l, n) for l, n in zip((la, lb, lc), ns)]
                if max(dd) > a.maxdim: continue
                lams.append((tuple(la), tuple(lb), tuple(lc)))
def ccost(lam):
    g = kronecker(*lam); dd = [dim_schur(l, n) for l, n in zip(lam, ns)]
    return g * math.prod(min(x + 2, a.Nmax) for x in dd)
lams.sort(key=ccost)
lams = [l for i, l in enumerate(lams) if i % a.nworkers == a.worker]

def plan(c, cfg, mask):
    """best quotient dims for this config/mask: returns list of (S, L, ms, small_is_dom)."""
    sp_of = []      # per factor: list of (space index, side bit)
    pos = 0
    for (i, cp, dp) in cfg:
        if dp: sp_of.append((i, dp, [pos, pos + 1])); pos += 2
        else: sp_of.append((i, dp, [pos])); pos += 1
    res = []
    wedged = [i for i, cp, dp in cfg if dp]
    plain = [i for i, cp, dp in cfg if not dp]
    rng_w = {}
    for i, cp, dp in cfg:
        if dp:
            hi = c[i]
            while hi > 2 + dp and hi * math.comb(hi, 1 + dp) * math.comb(hi, dp) > a.wmax: hi -= 1
            rng_w[i] = range(2 + dp, hi + 1) if hi >= 2 + dp else range(0)
    for small_dom in (True, False):
        best = None
        for mw in itertools.product(*[rng_w[i] for i in wedged]):
            ms = list(c)
            for i, m in zip(wedged, mw): ms[i] = m
            s = space_sizes(cfg, ms)
            dm = math.prod(s[j] for j in range(len(s)) if mask >> j & 1); cd = math.prod(s) // dm
            S0, L0 = (dm, cd) if small_dom else (cd, dm)
            if S0 > a.smax: continue
            # reduce plain factors on the big side
            bigside_plain = []
            for (i, dp, poss) in sp_of:
                if dp == 0:
                    on_dom = bool(mask >> poss[0] & 1)
                    if on_dom != small_dom: bigside_plain.append(i)
            margin = max(16, S0 // 50)
            if L0 < S0 + margin: continue
            L = L0
            for i in bigside_plain:
                per = L // ms[i]
                mi = max(1, -(-(S0 + margin) // per))
                mi = min(mi, ms[i]); ms[i] = mi; L = per * mi
            if L < S0 + margin or L > a.lmax or S0 * L > a.ent: 
                # try to fit ent by reducing nothing else: skip
                continue
            key = (S0, -L)
            if best is None or key > best[0]: best = (key, (S0, L, tuple(ms), small_dom))
        if best: res.append(best[1])
    return res

print('# bigscan %s d=%d q=%d places=%s smax=%d ent=%.2g wmax=%.2g nwedge=%s dpmax=%d Nmax=%d seed=%d P=%d (%d comps, worker %d/%d)' % (
    ns, d, q, a.place, a.smax, a.ent, a.wmax, nwedge, a.dpmax, a.Nmax, a.seed, P, len(lams), a.worker, a.nworkers), flush=True)
for lam in lams:
    if str(lam) in done: continue
    g = kronecker(*lam)
    cost = ccost(lam)
    if cost > a.maxcost:
        print('#SKIP %s g=%d cost %.2g' % (lam, g, cost), flush=True); continue
    t0 = time.time()
    Y4 = None
    for pl in a.place.split(','):
        if g == 1 and pl != 'gen': continue
        if Y4 is None: Y4, info0 = build_Y4(ns, lam, (q, q + 1), a.seed, a.Nmax)
        Z, info = Z_from(Y4, pl, info0)
        rng = info['rng']; c = tuple(info['fr'])
        print('#COMP %s g=%d dims=%s N=%s place %s concise %s flat ranks q %s (%.0fs)%s' % (
            lam, g, info['dims'], info['N'], pl, c, info['frs'][q], time.time() - t0,
            '  *** FLAT' if info['frs'][q] != info['frs'][q + 1] else ''), flush=True)
        if min(c) <= 1: continue
        flats = []
        for dps in itertools.product(range(a.dpmax + 1), repeat=3):
            nw = sum(1 for x in dps if x)
            if nw not in nwedge: continue
            if nw == 3 and sum(dps) > 3 + a.dp3max - 1: continue
            if any(dp and c[i] < 3 + dp for i, dp in enumerate(dps)): continue
            cfg = tuple((i, (0,), dps[i]) for i in range(3))
            masks, nsp = masks_for(cfg)
            for mask in masks:
                for S, L, ms, sd in plan(c, cfg, mask):
                    flats.append((S, L, cfg, mask, nsp, ms, sd))
        # dedupe identical (cfg, ms, mask-side-structure)
        seen = set(); fl2 = []
        for f in sorted(flats, key=lambda f: (-f[0], f[1])):
            key = (f[2], f[3], f[5])
            if key in seen: continue
            seen.add(key); fl2.append(f)
        if a.dry:
            print('#DRY %d flattenings, S range %s, est %.0fs' % (len(fl2), (fl2[-1][0], fl2[0][0]) if fl2 else None,
                  sum(2 * (f[0] / 2808.) ** 2 * (f[1] / 2808.) * 0.8 + 0.2 for f in fl2[:a.maxflat])), flush=True)
            continue
        for S, L, cfg, mask, nsp, ms, sd in fl2[:a.maxflat]:
            t1 = time.time()
            Qs = [rng.integers(0, P, (ms[i], c[i])) if ms[i] != c[i] else None for i in range(3)]
            def rk(r):
                M, sp = koszul_matrix(quotient(Z[r], Qs), cfg, mask)
                v = fastrank.frank(M, rng); del M
                return v
            rq = rk(q); rh = rg = '-'
            if rq < S:
                rh = rk(q + 1)
                if rh == rq and S <= a.gen: rg = rk('gen')
            tag = '   *** SEPARATES' if rh != '-' and rq < rh else ''
            print('%s | %s | %s m=%s mask %s %s %dx%d ranks q=%s q+1=%s gen=%s (%.0fs)%s  cfg=%s' % (
                lam, pl, desc(cfg), ms, format(mask, '0%db' % nsp)[::-1], 'S=dom' if sd else 'S=cod', S, L, rq, rh, rg,
                time.time() - t1, tag, str(cfg).replace(' ', '')), flush=True)
        del Z
    del Y4
    print('#END %s DONE (%.0fs)' % (lam, time.time() - t0), flush=True)
