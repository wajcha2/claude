"""(copy of big555/big.py; kz555d8a adds the q-1 profile in --climb mode, iso4fast.py: one network with separate
point indices + cheapest fillings, same Y4 up to GL(g) on the multiplicity space)
LARGE-matrix Koszul / multi-factor-wedge (k=1) flattenings of (stacked) isotypic tensors.  Agent big555, 2026-12-23.
Y4 = isotypic 4-tensor of component lam of T^{(x)d} (kk455/stackkk.iso4) evaluated on a BASIS of orbit points (EXTRA=0,
exactly dim points per factor) and then each factor replaced by a generic random quotient (pre-quotient to <= NQ when the
grid is too big: built slice-wise).  Z = 3-tensor: 'gen' (generic functional on M) or M merged into factor s.
k=1 configs: exterior shift dp_i in {0,1,2} on each factor (not all 0): V_i -> Lambda^{1+dp} V_i (x) Lambda^dp V_i^*, the
J and I spaces of a shifted factor on opposite sides.  Quotient dims chosen per flattening: largest with min side <= S,
max side <= S2 and R*C <= E.  Rank: compress to square (random) + two-level blocked elimination (fastrank.rank2).
Order: rank at q first (skip if full), then q+1; '***' if rank(q) < rank(q+1) -> second q tensor + q-1.
usage: python3 big.py ns d q --lams 'lam;lam' [--place gen,0,1,2] [--S 12000] [--E 1.5e8] [--cfgs all|koszul|multi]"""
import argparse, ast, json, sys, os, math, time, itertools
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'kk455'))
from stackkk import *            # sets PRIME everywhere (env PRIME)
import fastrank
import hwv_fast
from iso4fast import iso4_fast, pick_fills_cheap

def kk1_matrix(Z, cfg, mask):
    """k=1 flattening as a C-contiguous (dom x cod) float64 matrix."""
    sym = oe.get_symbol
    ops = [('abc', Z)]; spaces = []; letters = []
    nxt = 3
    xs = 'abc'
    for bi, (i, cp, dp) in enumerate(cfg):
        W = wedge_tensor(Z.shape[i], 1, dp)
        lj = sym(nxt); nxt += 1
        if dp:
            li = sym(nxt); nxt += 1
            ops.append((xs[i] + lj + li, W)); letters += [lj, li]; spaces += [W.shape[1], W.shape[2]]
        else:
            ops.append((xs[i] + lj, np.ascontiguousarray(W[..., 0]))); letters += [lj]; spaces += [W.shape[1]]
    n = len(spaces)
    dom = [j for j in range(n) if mask >> j & 1]; cod = [j for j in range(n) if not mask >> j & 1]
    out = ''.join(letters[j] for j in dom + cod)
    eq = ','.join(s for s, _ in ops) + '->' + out
    path, info = oe.contract_path(eq, *[A.shape for _, A in ops], shapes=True, optimize='auto-hq')
    T = hwv_fast.execute(ops, out, path)
    R = math.prod(spaces[j] for j in dom)
    return np.ascontiguousarray(T, dtype=np.float64).reshape(R, -1)

CRATIO = 3.0
def compress(K, rng):
    R, C = K.shape
    if C > CRATIO * R: A = K
    elif R > CRATIO * C: A = K.T
    else: return K
    R, C = A.shape
    out = np.zeros((R, R + 4))
    for a in range(0, C, 4096):
        S = rng.integers(0, P, (min(C, a + 4096) - a, R + 4)).astype(np.float64)
        out += A[:, a:a + 4096] @ S; np.fmod(out, P, out=out)
    return out

def mrank(K, rng):
    K2 = compress(K, rng)
    if K2 is K: return fastrank.rank2(K, P, overwrite=True)
    del K
    return fastrank.rank2(K2, P, overwrite=True)

def sides(cfg, ms, mask):
    s = space_sizes(cfg, ms)
    dm = math.prod(s[j] for j in range(len(s)) if mask >> j & 1); cd = math.prod(s) // dm
    return dm, cd

def choose(cfg, nz, mask, S, S2, E):
    ms = list(nz)
    need = [2 + max([dp for i2, cp, dp in cfg if i2 == i] + [0]) for i in range(3)]
    while True:
        dm, cd = sides(cfg, ms, mask)
        if min(dm, cd) <= S and max(dm, cd) <= S2 and dm * cd <= E: return tuple(ms), dm, cd
        best = None
        for i in range(3):
            if ms[i] - 1 < need[i]: continue
            m2 = list(ms); m2[i] -= 1
            a, b = sides(cfg, m2, mask)
            viol = max(min(a, b) / S, max(a, b) / S2, a * b / E)
            key = (viol, -min(a, b))
            if best is None or key < best[0]: best = (key, m2)
        if best is None: return None
        ms = best[1]

def _cands(n, need):
    v = set(range(need, min(n, 40) + 1)) | {n}
    x = float(n)
    while x > need:
        v.add(int(round(x))); x *= 0.96
    return np.array(sorted(m for m in v if need <= m <= n), dtype=np.int64)

def _binom_arr(ms, k):
    out = np.ones_like(ms, dtype=np.float64)
    for j in range(k): out *= (ms - j) / (j + 1)
    return np.round(out)

RATIO = 2.0
def choose2(cfg, nz, mask, S, S2, E, orient):
    """quotient dims for flattening `mask` with side `orient` (0 = dom, 1 = cod) the SMALLER side (the side where an
    extra kernel is looked for).  Priority: (1) plain factors on the small side kept full (a quotient there restricts
    the domain and loses special kernel vectors), (2) small side as large as possible, (3) big side small.
    constraints: small <= big, small <= S, big <= S2, small*big <= E.  returns (ms, dom, cod, fullflag) or None."""
    need = []
    for i in range(3):
        dps = [dp for i2, cp, dp in cfg if i2 == i]
        need.append(2 * dps[0] + 3 if dps and dps[0] else 3)
    C = [_cands(nz[i], min(need[i], nz[i])) for i in range(3)]
    grids = np.meshgrid(*C, indexing='ij')
    dm = np.ones(grids[0].shape); cd = np.ones(grids[0].shape); pos = 0
    keep = np.ones(grids[0].shape); keepall = np.ones(grids[0].shape)
    for (i, cp, dp) in cfg:
        J = _binom_arr(grids[i], 1 + dp)
        side = mask >> pos & 1
        if side: dm = dm * J
        else: cd = cd * J
        if not dp and side == (1 - orient): keep = keep * (grids[i] / nz[i])
        if not dp: keepall = keepall * (grids[i] / nz[i])
        pos += 1
        if dp:
            I = _binom_arr(grids[i], dp)
            if mask >> pos & 1: dm = dm * I
            else: cd = cd * I
            pos += 1
    sm, bg = (dm, cd) if orient == 0 else (cd, dm)
    ok = (sm <= bg) & (sm <= S) & (bg <= S2) & (sm * bg <= E) & (bg <= RATIO * sm)
    if not ok.any(): return None
    kq = np.round(keep, 3)
    smb = np.floor(np.log(np.maximum(sm, 1)) / np.log(1.15))
    score = np.where(ok, kq * 1e18 + smb * 1e14 + np.round(keepall, 2) * 1e10 + sm * 1e3 - bg / 1e5, -1e30)
    idx = np.unravel_index(np.argmax(score), score.shape)
    ms = tuple(int(C[i][idx[i]]) for i in range(3))
    return ms, int(dm[idx]), int(cd[idx]), float(keep[idx])

def canon_ok(cfg, lam, pl):
    """skip cfg unless it is minimal among its images under factor permutations fixing lam (and the placement)."""
    if not CANON: return True
    base = tuple(sorted(cfg)); best = base
    for sg in itertools.permutations(range(3)):
        if any(lam[sg[i]] != lam[i] for i in range(3)): continue
        if pl != 'gen' and sg[int(pl)] != int(pl): continue
        img = tuple(sorted((sg[i], cp, dp) for i, cp, dp in cfg))
        best = min(best, img)
    return best == base
CANON = 1

def mirror(cfg):
    sw = {0: 0, 1: 2, 2: 1}
    return tuple(sorted((sw[i], cp, dp) for i, cp, dp in cfg))

def build_Y4(lam, fills, vecs, ns, dims, rng, NQ, Qpre):
    """Y4 on a basis grid; factors with dims > NQ pre-quotiented by Qpre[i] (NQ x dim), slice-wise over factor 1."""
    gp = [rng_basis[i] for i in range(3)]
    if all(Q is None for Q in Qpre):
        return iso4_fast(lam, fills, vecs, tuple(gp))
    nb = gp[1].shape[0]; out = None
    step = max(1, int(4e6 // (gp[0].shape[0] * gp[2].shape[0])))
    for b0 in range(0, nb, step):
        Yc = iso4_fast(lam, fills, vecs, (gp[0], gp[1][b0:b0 + step], gp[2]))   # (g, n0, nbc, n2)
        for i in (0, 2):
            if Qpre[i] is not None:
                Yc = np.moveaxis(np.tensordot(Qpre[i].astype(np.float64), np.moveaxis(Yc, i + 1, 0), axes=([1], [0])) % P, 0, i + 1)
        if Qpre[1] is not None:
            part = np.moveaxis(np.tensordot(Qpre[1][:, b0:b0 + step].astype(np.float64), np.moveaxis(Yc, 2, 0), axes=([1], [0])) % P, 0, 2)
        else:
            part = Yc
        if Qpre[1] is not None:
            out = part if out is None else (out + part) % P
        else:
            out = part if out is None else np.concatenate([out, part], axis=2)
    return np.ascontiguousarray(out)

if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('ns'); ap.add_argument('d', type=int); ap.add_argument('q', type=int)
    ap.add_argument('--lams', required=True); ap.add_argument('--place', default='gen,0,1,2')
    ap.add_argument('--S', type=int, default=12000); ap.add_argument('--S2', type=int, default=40000)
    ap.add_argument('--E', type=float, default=1.5e8); ap.add_argument('--NQ', type=int, default=400)
    ap.add_argument('--ygrid', type=float, default=3e7, help='max g*prod(grid) of the stored Y4 (NQ lowered to fit)')
    ap.add_argument('--cfgs', default='all', help='all | koszul (one shifted factor) | multi (>=2 shifted)')
    ap.add_argument('--dpmax', type=int, default=2); ap.add_argument('--maxmasks', type=int, default=2)
    ap.add_argument('--minside', type=int, default=1500)
    ap.add_argument('--seed', type=int, default=1); ap.add_argument('--resume', default='')
    ap.add_argument('--generic', type=int, default=0); ap.add_argument('--lo', type=int, default=1)
    ap.add_argument('--only', default='', help='only flattenings whose cfg string contains this')
    ap.add_argument('--dedup', type=int, default=1); ap.add_argument('--qs', type=int, default=0)
    ap.add_argument('--msfix', default='', help='force quotient dims m0,m1,m2')
    ap.add_argument('--maxdpmulti', type=int, default=2); ap.add_argument('--climb', type=int, default=0); ap.add_argument('--mindp', type=int, default=0); ap.add_argument('--hi2', type=int, default=0); ap.add_argument('--ratio', type=float, default=2.0); ap.add_argument('--maxwedge', type=int, default=3)
    a = ap.parse_args()
    RATIO = a.ratio
    ns = tuple(int(x) for x in a.ns.split(',')); d, q = a.d, a.q
    done = set()
    for lf in a.resume.split(':'):
        if lf and os.path.exists(lf):
            for l in open(lf):
                if l.startswith('lam ') and ' ranks ' in l: done.add(l.split(' ranks ')[0].rsplit(' ', 1)[0])
                if l.startswith('#END '): done.add('END ' + l[5:].split(' (')[0].strip() if False else 'END ' + l[5:l.rindex(' (')])
    lams = [tuple(tuple(l) for l in ast.literal_eval(x)) for x in a.lams.strip().split(';') if x.strip()]
    print('# big555 %s d=%d q=%d S=%d S2=%d E=%.2g places=%s cfgs=%s seed=%d P=%d' % (ns, d, q, a.S, a.S2, a.E, a.place, a.cfgs, a.seed, P), flush=True)
    for lam in lams:
        if 'END %s' % (lam,) in done: continue
        rng = np.random.default_rng([a.seed] + [x for l in lam for x in l + (0,)])
        g = kronecker(*lam); dims = tuple(dim_schur(l, n) for l, n in zip(lam, ns))
        t0 = time.time()
        rs = [q, q + 1, q - 1, 'q2'] + ([q + 2] if a.hi2 else []) + (list(range(q + 2, a.climb + 2)) if a.climb else [])
        vecs = {r: rvecs(rng, (a.climb or q) if r == 'q2' else r, ns) for r in dict.fromkeys(rs)}
        fills = pick_fills_cheap(lam, ns, rng, vecs[q + 1], g, dims)
        rng_basis = [rng.integers(0, P, (dims[i], ns[i], ns[i])) for i in range(3)]
        NQ = a.NQ
        while g * math.prod(min(x, NQ) for x in dims) > a.ygrid: NQ -= 10
        Qpre = [rng.integers(0, P, (NQ, dims[i])) if dims[i] > NQ else None for i in range(3)]
        Ycache = {}
        def Y4(r):
            if r not in Ycache: Ycache[r] = build_Y4(lam, fills, vecs[r], ns, dims, rng, NQ, Qpre)
            return Ycache[r]
        coeffs = rng.integers(1, P, g)
        Y4(q)
        print('#COMP %s g=%d dims=%s NQ=%d Y4=%s (%.0fs)' % (lam, g, dims, NQ, Y4(q).shape, time.time() - t0), flush=True)
        for pl in a.place.split(','):
            if pl != 'gen' and g == 1: continue
            s = pl if pl == 'gen' else int(pl)
            Zq = stack3(Y4(q), s, coeffs); nz0 = Zq.shape
            # true dims (flattening ranks at q+1) and generic projection to them
            # kz555d8a: flattening ranks of Z at r=q first; if all full they are full at q+1 too (semicontinuity),
            # which saves building Y4(q+1) when every flattening is full at q
            fr = [fastrank.rank2(np.array(np.moveaxis(Zq, i, 0).reshape(nz0[i], -1), dtype=np.float64), P) for i in range(3)]
            if fr != list(nz0):
                Zh = stack3(Y4(q + 1), s, coeffs)
                fr = [fastrank.rank2(np.array(np.moveaxis(Zh, i, 0).reshape(nz0[i], -1), dtype=np.float64), P) for i in range(3)]
            Q0 = [rng.integers(0, P, (fr[i], nz0[i])) if fr[i] < nz0[i] else None for i in range(3)]
            def Z(r, _s=s, _Q0=Q0):
                if r == 'gen': return rng.integers(0, P, tuple(fr)).astype(np.float64)
                return quotient(stack3(Y4(r), _s, coeffs), _Q0)
            nz = tuple(fr)
            print('#PLACE %s Z=%s' % (pl, nz), flush=True)
            for cfg in configs(1, a.dpmax):
                nsh = sum(1 for _, _, dp in cfg if dp)
                if a.cfgs == 'koszul' and nsh != 1: continue
                if a.cfgs == 'multi' and nsh < 2: continue
                if a.only and a.only not in desc(cfg): continue
                if any(1 + dp > nz[i] for i, cp, dp in cfg): continue
                if a.dedup and not canon_ok(cfg, lam, pl): continue
                if nsh > a.maxwedge: continue
                if nsh > 1 and max(dp for _, _, dp in cfg) > a.maxdpmulti: continue
                if a.mindp and max(dp for _, _, dp in cfg) < a.mindp: continue
                nsp = len(space_sizes(cfg, nz)); pairs, pos = [], 0
                for (_, _, dpb) in cfg:
                    if dpb: pairs.append((pos, pos + 1)); pos += 2
                    else: pos += 1
                allm = []
                for mask in range(1 << nsp):
                    if mask & 1: continue
                    if any((mask >> u & 1) == (mask >> v & 1) for u, v in pairs): continue
                    fac = [cfg[j][0] for j in range(len(cfg)) for _ in range(2 if cfg[j][2] else 1)]
                    if len({fac[j] for j in range(nsp) if mask >> j & 1}) < 2 or len({fac[j] for j in range(nsp) if not mask >> j & 1}) < 2: continue
                    if a.msfix:
                        ms = tuple(int(x) for x in a.msfix.split(',')); dm, cd = sides(cfg, ms, mask); chs = [(ms, dm, cd, 1.0)]
                    else:
                        chs = [choose2(cfg, nz, mask, a.S, a.S2, a.E, o) for o in (0, 1)]
                    for ch in chs:
                        if ch is None or min(ch[1], ch[2]) < a.minside: continue
                        if ch[3] < 1 and not a.qs: continue
                        if (ch[0], mask) in [(t[0], t[1]) for t in allm]: continue
                        allm.append((ch[0], mask, ch[1], ch[2], ch[3]))
                for ms, mask, dm, cd, kp in allm:
                    key = 'lam %s | %s | %s m=%s mask %s%s' % (lam, pl, desc(cfg), ms, format(mask, '0%db' % nsp)[::-1], '' if kp == 1 else ' qs')
                    if key in done: continue
                    Qs = [rng.integers(0, P, (ms[i], nz[i])) if ms[i] != nz[i] else None for i in range(3)]
                    def rk(r):
                        return mrank(kk1_matrix(quotient(Z(r), Qs), cfg, mask), rng)
                    t1 = time.time(); full = min(dm, cd)
                    out = {q: rk(q)}
                    if a.climb and out[q] < full:
                        r_ = q
                        while out[r_] < full and r_ <= a.climb:
                            r_ += 1; out[r_] = rk(r_)
                        sep = [r for r in range(q, r_) if out[r] < out[r + 1]]
                        if (a.climb in out) and (a.climb + 1) in out and out[a.climb] < out[a.climb + 1]:
                            out['q2'] = rk('q2')
                        if a.lo: out[q - 1] = rk(q - 1)   # kz555d8a: profile level q-1 when rank(q) is not full
                    elif out[q] < full:
                        out[q + 1] = rk(q + 1)
                        if a.hi2 and out[q + 1] < full: out[q + 2] = rk(q + 2)
                        if out[q] < out[q + 1]:
                            out['q2'] = rk('q2'); out[q - 1] = rk(q - 1)
                        elif a.lo:
                            out[q - 1] = rk(q - 1)
                        if a.generic and out[q] == out[q + 1]: out['gen'] = rk('gen')
                    tag = '   *** SEPARATES %d|%d' % (q, q + 1) if (q + 1) in out and out[q] < out[q + 1] and out.get('q2', 0) < out[q + 1] else ''
                    if a.climb:
                        tag = ''.join('  %d|%d' % (r, r + 1) for r in range(q, a.climb + 1) if r in out and (r + 1) in out and out[r] < out[r + 1])
                        if tag: tag = '   sep' + tag
                        if 'q2' in out and out['q2'] < out[a.climb + 1]: tag += '   *** SEPARATES %d|%d (two seeds)' % (a.climb, a.climb + 1)
                    if (q + 2) in out and out[q + 1] < out[q + 2]: tag += '   *** %d<%d (check %d|%d!)' % (q + 1, q + 2, q + 1, q + 2)
                    print('%s %dx%d ranks %s (%.0fs)%s' % (key, dm, cd, json.dumps({str(k): v for k, v in out.items()}), time.time() - t1, tag), flush=True)
        print('#END %s (%.0fs)' % (lam, time.time() - t0), flush=True)
        del Ycache
