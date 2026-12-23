"""Scan KK flattenings of (stacked) isotypic tensors.  Agent kk455.
usage: python3 scan.py n0,n1,n2 d q [--lams 'lam;lam'] [--cap 3000] [--k 1,2] [--dpmax1 2] [--dpmax2 1]
        [--place gen,0,1,2] [--Nmax 60] [--seed 1] [--gmin 1] [--maxcost 3e6] [--resume log]
For each component: Y4 for random tensors of rank q-1, q, q+1 (one seed); for each placement of the multiplicity
space and each KK config / flattening: quotient dims chosen to fit cap; rank at q+1 first; if < min side, ranks at q
and q-1.  '***' = rank(q) < rank(q+1) (candidate; verify with verify.py)."""
import argparse, ast, json
from stackkk import *

ap = argparse.ArgumentParser()
ap.add_argument('ns'); ap.add_argument('d', type=int); ap.add_argument('q', type=int)
ap.add_argument('--lams', default=''); ap.add_argument('--cap', type=int, default=3000)
ap.add_argument('--k', default='1,2'); ap.add_argument('--dpmax1', type=int, default=2); ap.add_argument('--dpmax2', type=int, default=1)
ap.add_argument('--place', default='gen,0,1,2'); ap.add_argument('--Nmax', type=int, default=60)
ap.add_argument('--extra', type=int, default=2)
ap.add_argument('--seed', type=int, default=1); ap.add_argument('--gmin', type=int, default=1)
ap.add_argument('--gmax', type=int, default=10 ** 6)
ap.add_argument('--maxcost', type=float, default=3e6); ap.add_argument('--resume', default='')
ap.add_argument('--minside', type=int, default=20)
ap.add_argument('--family', default='tang', help='all | tang (k=2: exactly one 2-block, singletons dp<=1)')
ap.add_argument('--maxmasks', type=int, default=6)
ap.add_argument('--skip_koszul_stacked', type=int, default=1, help='plain Koszul of stacked tensors = agent kstack')
ap.add_argument('--generic', type=int, default=1, help='rank of a random tensor of the same shape when rank(q)=rank(q+1)<side')
ap.add_argument('--concmin', type=int, default=0, help='only components whose smallest concise dim >= this')
ap.add_argument('--concmax', type=float, default=0, help='only components whose concise-dims product <= this (0 = all)')
ap.add_argument('--oppose', type=int, default=1, help='J and I of a shifted block on opposite sides')
ap.add_argument('--pad', type=int, default=0)
ap.add_argument('--koszul_only', type=int, default=0)
ap.add_argument('--masks', default='all', help="all | bal (only the most balanced mask per config)")
a = ap.parse_args()
ns = tuple(int(x) for x in a.ns.split(',')); d, q = a.d, a.q
rng = np.random.default_rng(a.seed)
done = set()
for lf in a.resume.split(':'):
    if lf and os.path.exists(lf):
        done |= {l.split(' DONE')[0][5:] for l in open(lf) if l.startswith('#END ')}
if a.lams:
    lams = [ast.literal_eval(x) for x in a.lams.split(';')]
else:
    lams = []
    for la in partitions(d, ns[0]):
        for lb in partitions(d, ns[1]):
            for lc in partitions(d, ns[2]):
                if ns[1] == ns[2] and lb > lc: continue      # B <-> C symmetry of the format
                if ns[0] == ns[1] == ns[2] and not (la <= lb): continue
                g = kronecker(la, lb, lc)
                if g < a.gmin or g > a.gmax: continue
                if a.concmax:
                    dd = [dim_schur(l, n) for l, n in zip((la, lb, lc), ns)]
                    tot = math.prod(dd)
                    conc = [min(x, tot // x) for x in dd]
                    if min(conc) < max(2, a.concmin) or math.prod(conc) > a.concmax: continue
                lams.append((la, lb, lc))
def gridsize(lam):
    return [min(dim_schur(l, n) + a.extra, a.Nmax) for l, n in zip(lam, ns)]
def concprod(lam):
    dd = [dim_schur(l, n) for l, n in zip(lam, ns)]; tot = math.prod(dd)
    return kronecker(*lam) * math.prod(min(x, tot // x) for x in dd)
lams.sort(key=concprod if a.concmax else (lambda lam: kronecker(*lam) * math.prod(gridsize(lam))))
ks = [int(x) for x in a.k.split(',')]
places = a.place.split(',')
print('# scan %s d=%d q=%d cap=%d k=%s dpmax=%d/%d places=%s Nmax=%d seed=%d P=%d  (%d components)' % (
    ns, d, q, a.cap, ks, a.dpmax1, a.dpmax2, places, a.Nmax, a.seed, P, len(lams)), flush=True)
for lam in lams:
    lam = tuple(tuple(l) for l in lam)
    if str(lam) in done: continue
    g = kronecker(*lam); dims = tuple(dim_schur(l, n) for l, n in zip(lam, ns)); N = gridsize(lam)
    cost = g * math.prod(N)
    if cost > a.maxcost:
        print('#SKIP %s g=%d dims=%s grid=%s cost %.2g' % (lam, g, dims, N, cost), flush=True); continue
    t0 = time.time()
    rs = (q - 1, q, q + 1)
    vecs = {r: rvecs(rng, r, ns) for r in rs}
    fills = pick_fills(lam, ns, rng, vecs[q + 1], g)
    gpts = tuple(rng.integers(0, P, (N[i], ns[i], ns[i])) for i in range(3))
    Y4 = {r: iso4(lam, fills, vecs[r], gpts) for r in rs}
    coeffs = rng.integers(1, P, g)
    print('#COMP %s g=%d dims=%s grid=%s (Y4 %.0fs)' % (lam, g, dims, N, time.time() - t0), flush=True)
    for pl in places:
        if pl != 'gen' and g == 1: continue          # g = 1: only the 1-dim tensor
        if pl == 'gen' and g == 1: pass
        s = pl if pl == 'gen' else int(pl)
        Z = {r: stack3(Y4[r], s, coeffs) for r in rs}
        nz = Z[q].shape
        # true dimension of each factor (flattening ranks of the q+1 tensor)
        fr = [modrank(np.ascontiguousarray(np.moveaxis(Z[q + 1], i, 0).reshape(nz[i], -1))) for i in range(3)]
        frl = [modrank(np.ascontiguousarray(np.moveaxis(Z[q], i, 0).reshape(nz[i], -1))) for i in range(3)]
        # project each factor to its true dimension (generic quotient) first
        Q0 = [rng.integers(0, P, (fr[i], nz[i])) if fr[i] < nz[i] else None for i in range(3)]
        Z = {r: quotient(Z[r], Q0) for r in rs}
        nz = Z[q].shape
        print('#PLACE %s Z=%s flat ranks q+1 %s q %s%s' % (pl, nz, fr, frl, '  *** FLAT' if frl != fr else ''), flush=True)
        if min(nz) <= 1: continue          # matrix:: KK ranks are functions of the flattening ranks
        for k in ks:
            dpm = a.dpmax1 if k == 1 else a.dpmax2
            for cfg in configs(k, dpm):
                if any(len(cp) + dp > nz[i] for i, cp, dp in cfg): continue
                if a.koszul_only and sum(1 for _, _, dp in cfg if dp) != 1: continue
                if a.skip_koszul_stacked and pl != 'gen' and k == 1 and sum(1 for _, _, dp in cfg if dp) == 1: continue
                if a.family == 'tang1' and k == 2:
                    big = [b for b in cfg if len(b[1]) == 2]
                    if len(big) != 1 or big[0][2] != 1 or any(dp > 1 for i, cp, dp in cfg if len(cp) == 1): continue
                if a.family == 'tang' and k == 2:
                    big = [b for b in cfg if len(b[1]) == 2]
                    if len(big) != 1 or any(dp > 1 for i, cp, dp in cfg if len(cp) == 1): continue
                nsp = 2 * len(cfg)
                nsp = len(space_sizes(cfg, nz))
                allm = []
                # positions of (J, I) for blocks with dp > 0: J and I must be on opposite sides (else trivial ranks)
                pairs, pos = [], 0
                for (_, _, dpb) in cfg:
                    if dpb: pairs.append((pos, pos + 1)); pos += 2
                    else: pos += 1
                for mask in range(1 << nsp):
                    if mask & 1: continue
                    if a.oppose and any((mask >> u & 1) == (mask >> v & 1) for u, v in pairs): continue
                    ch = choose_dims(cfg, nz, a.cap, mask, a.minside, a.pad)
                    if ch is None: continue
                    allm.append((ch[0], mask, ch[1], ch[2]))
                allm.sort(key=lambda t: (-min(t[2], t[3]), t[1]))
                cands = {}
                for ms, mask, dm, cd in allm[:a.maxmasks]:
                    cands.setdefault(ms, []).append((mask, dm, cd))
                if not cands: continue
                for ms, lst in cands.items():
                    Qs = [rng.integers(0, P, (ms[i], nz[i])) if ms[i] != nz[i] else None for i in range(3)]
                    TT = {}
                    def get(r):
                        if r not in TT:
                            src = Z[r] if r != 'gen' else rng.integers(0, P, nz).astype(np.float64)
                            TT[r] = kk_tensor(quotient(src, Qs), cfg, k)
                        return TT[r]
                    for mask, dm, cd in lst:
                        t1 = time.time()
                        Tq, sp = get(q)
                        rq = flat_rank(Tq, sp, mask)
                        if rq < min(dm, cd):
                            rh = flat_rank(get(q + 1)[0], sp, mask)
                            rl = flat_rank(get(q - 1)[0], sp, mask) if (rq < rh or min(dm, cd) <= 300) else '.'
                            rk = [rl, rq, rh]
                            if rq == rh and a.generic: rk.append('gen=%d' % flat_rank(get('gen')[0], sp, mask))
                        else:
                            rk = ['-', rq, '-']
                        tag = '   *** SEPARATES' if rk[2] != '-' and rk[1] < rk[2] else ''
                        print('%s | %s | k=%d %s m=%s mask %s %dx%d ranks %s (%.1fs)%s  cfg=%s' % (
                            lam, pl, k, desc(cfg), ms, format(mask, '0%db' % nsp)[::-1], dm, cd, rk, time.time() - t1, tag, str(cfg).replace(' ', '')), flush=True)
    print('#END %s DONE (%.0fs)' % (lam, time.time() - t0), flush=True)
