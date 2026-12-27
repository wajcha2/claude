"""combo.py -- COMBINED isotypic flattenings (several components sharing a target or a source), evaluated with the
hwv_fast / sweep_fast scheme (fast at d = 11, where combflat.py's networks cost 1e12..1e14 flops per block).

usage: python3 combo.py n1,n2,n3 d r_lo,r_hi FAM DIR SHARED MEMBERS [seed]
  FAM B: shared target.  DIR = source factor (0, 1, 2); SHARED = "mu|nu" = the partitions of the two other factors in
         factor order; MEMBERS = "lam1;lam2;..." source partitions.  Block i: S^{lam_i}V_DIR^* (x) M_i -> target
         (level 'g' = generic functional on the multiplicity space M_i, level 'V' = full M_i stacked on the source side).
         Rank of a subset = dim of the sum of the row spaces in the (sampled) target.
  FAM A: shared source.  SHARED = "lam" (partition of factor DIR); MEMBERS = "mu|nu;..." targets (other two factors in
         order).  Block j: S^{lam}V_DIR^* -> target_j (x) M_j^* (level 'g' generic functional, 'H' = full M_j on the
         target side).  Rank of a subset = dim of the sum of the column spaces in the (sampled) source.
  Partitions are written as digit strings, or with dots when a part is >= 10 (10.1).

Points: one set of K target pairs (FAM B) / N1 source points (FAM A) shared by every block, so the stacked sampled
matrix is P M Q with generic P, Q and has the exact rank when the samples exceed the rank bounds (+8): FAM B
K = min(n23, sum of block bounds) + 8, N1_i = min(n1_i, n23) + 8;  FAM A  N1 = min(n1, sum bounds) + 8, K_j = min(n1, n23_j) + 8.
Fillings: g independent fillings per component chosen as in sweep_fast.py (probe on the rank-r_hi tensor, cheapest
path first).  Tensors: the random rank-r tensors of sweep_fast.py for the same seed (rng(seed), r_lo then r_hi).
Each block is compressed by a random matrix to (bound + 8) rows (B) / columns (A); a subset rank is the rank of the
stacked compressed blocks.  Subsets: singles, all, all-but-one, pairs, triples (<= MAXTRIPLES), NRAND random ones, and
greedy growth; at each level choice all-g, all-full and random mixtures.
Env: PRIME (default 524287), MEMCAP (2^26), MAXFLOPS (inf; a member above it is dropped and reported),
     POOLMULT (5), MAXTRYMULT (20), NRAND (300), MAXTRIPLES (2000), MAXSUBSECS (time budget for subset tests, 1800).
Output: one line per member, subset lines '*** SEPARATES' (rank at r_lo < rank at r_hi) and a final 'GROUP' summary."""
import sys, os, time, itertools
ISO = os.environ.get('ISO', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'isotypic_flattenings'))
sys.path.insert(0, ISO)
import numpy as np
import opt_einsum as oe
import hwv, hwv_fast, isoflat
PRIME = int(os.environ.get('PRIME', '524287'))
hwv.p = isoflat.p = hwv_fast.p = PRIME
p = PRIME
from hwv import dim_schur, random_fillings, random_gs
from hwv_fast import prepare, build_network, find_path, execute
from isoflat import kronecker, modrank

MEMCAP = int(os.environ.get('MEMCAP', str(1 << 26)))
MAXFLOPS = float(os.environ.get('MAXFLOPS', 'inf'))
POOLMULT = int(os.environ.get('POOLMULT', '5'))
MAXTRYMULT = int(os.environ.get('MAXTRYMULT', '20'))
NRAND = int(os.environ.get('NRAND', '300'))
MAXTRIPLES = int(os.environ.get('MAXTRIPLES', '2000'))
MAXSUBSECS = float(os.environ.get('MAXSUBSECS', '1800'))
DPMAX = 24
PR1, PR2, EXTRA = 8, 16, 8

class TooExpensive(Exception):
    pass

def slice_pm(pm, ys, zs):
    return [{l: A[ys] for l, A in pm[0].items()}, {l: A[zs] for l, A in pm[1].items()}, {l: A[zs] for l, A in pm[2].items()}]

def best_path(ops, out, repeats=128, cheap=False):
    path, info = find_path(ops, out, None, 'greedy' if cheap else oe.RandomGreedy(max_repeats=repeats))
    big = hwv_fast.largest_intermediate(ops, out, path)
    if big > MEMCAP and len(ops) <= DPMAX:
        path2, info2 = find_path(ops, out, None, oe.DynamicProgramming(minimize='size'))
        big2 = hwv_fast.largest_intermediate(ops, out, path2)
        if big2 < big:
            path, info, big = path2, info2, big2
    return path, info, big

def compute_F(f, vm, pm, path=None, info=None, cheap=False):
    """F[Y, Z] as float64 residues (as in sweep_fast.compute_F, with block splitting above MEMCAP)."""
    N1, K = next(iter(pm[0].values())).shape[0], next(iter(pm[1].values())).shape[0]
    ops, out = build_network(f, vm, pm)
    if path is None:
        path, info, big = best_path(ops, out, cheap=cheap)
    else:
        big = hwv_fast.largest_intermediate(ops, out, path)
        if big > MEMCAP:
            path, info, big = best_path(ops, out)
    if big <= MEMCAP:
        if info is not None and float(info.opt_cost) > MAXFLOPS:
            raise TooExpensive(float(info.opt_cost))
        return execute(ops, out, path)
    best = None
    for order in ('Z', 'Y'):
        yb, zb = N1, K
        while zb > 1 or yb > 1:
            if order == 'Z':
                if zb > 1: zb = (zb + 1) // 2
                else: yb = (yb + 1) // 2
            else:
                if yb > 1: yb = (yb + 1) // 2
                else: zb = (zb + 1) // 2
            ops, out = build_network(f, vm, slice_pm(pm, slice(0, yb), slice(0, zb)))
            pb, ib, bb = best_path(ops, out)
            if bb <= MEMCAP: break
        total = float(ib.opt_cost) * (-(-N1 // yb)) * (-(-K // zb))
        if best is None or total < best[0]:
            best = (total, order, yb, zb, pb, ib, bb)
    total, order, yb, zb, pb, ib, bb = best
    if total > MAXFLOPS:
        raise TooExpensive(total)
    F = np.zeros((N1, K), dtype=np.float64)
    for y0 in range(0, N1, yb):
        for z0 in range(0, K, zb):
            ys, zs = slice(y0, min(N1, y0 + yb)), slice(z0, min(K, z0 + zb))
            ops, out = build_network(f, vm, slice_pm(pm, ys, zs))
            F[ys, zs] = execute(ops, out, pb)
    return F

class Echelon:
    def __init__(self):
        self.rows, self.piv = [], []
    def add(self, v):
        v = np.array(v, dtype=np.int64) % p
        for row, c in zip(self.rows, self.piv):
            if v[c]:
                v = (v - v[c] * row) % p
        nz = np.nonzero(v)[0]
        if nz.size == 0:
            return False
        c = nz[0]
        self.rows.append((v * pow(int(v[c]), p - 2, p)) % p); self.piv.append(c)
        return True

def choose_fillings(lam_p, ns_p, g, Vhi, pre_hi, crng):
    """g fillings with independent functionals (probe on the rank-r_hi tensor), cheapest contraction first."""
    gp = random_gs(crng, ns_p, PR1, PR2)
    prb = prepare(Vhi, gp, lams=lam_p)
    ech, chosen, tried = Echelon(), [], 0
    maxtry = MAXTRYMULT * (60 * g + 100)
    while len(chosen) < g and tried < maxtry:
        batch = []
        while len(batch) < POOLMULT * (2 * (g - len(chosen)) + 4) and tried < maxtry:
            f = random_fillings(crng, lam_p); tried += 1
            v = compute_F(f, *prb, cheap=True).ravel()
            if v.any():
                batch.append((f, v))
        scored = []
        for f, v in batch:
            ops, out = build_network(f, *pre_hi)
            path, info = find_path(ops, out, None, oe.RandomGreedy(max_repeats=32))
            scored.append((float(info.opt_cost), tried, f, v, path, info))
        scored.sort(key=lambda x: x[:2])
        for c, _, f, v, path, info in scored:
            if len(chosen) < g and ech.add(v):
                if c > 1e8:
                    ops, out = build_network(f, *pre_hi)
                    path, info = find_path(ops, out, None, oe.RandomGreedy(max_repeats=128))
                chosen.append((f, path, info))
    return chosen

def fmm(A, B):
    return hwv_fast.fmatmul(np.ascontiguousarray(A)[None], np.ascontiguousarray(B)[None])[0]

def parse_lam(s):
    return tuple(int(c) for c in s.split('.') if c) if '.' in s else tuple(int(c) for c in s)

def fmt(lam):
    return '.'.join(map(str, lam)) + ('.' if len(lam) == 1 and lam[0] >= 10 else '') if max(lam) >= 10 else ''.join(map(str, lam))

def main():
    a = sys.argv[1:]
    ns = tuple(int(x) for x in a[0].split(',')); ns = ns * 3 if len(ns) == 1 else ns
    d = int(a[1]); ranks = [int(x) for x in a[2].split(',')]; rlo, rhi = ranks[0], ranks[-1]
    fam, dirn = a[3], int(a[4]); shared = a[5]; members = [m for m in a[6].split(';') if m]
    seed = int(a[7]) if len(a) > 7 else 5
    perm = [dirn] + [t for t in range(3) if t != dirn]; ns_p = tuple(ns[t] for t in perm)
    rng = np.random.default_rng(seed)
    vecs = {r: tuple(rng.integers(0, p, (r, ns[t])) for t in range(3)) for r in ranks}
    V = {r: tuple(vecs[r][t] for t in perm) for r in ranks}
    comps = []          # (name, lam_p, g, n1, n23)
    if fam in ('B', 'D'):
        tgt = tuple(parse_lam(x) for x in shared.split('|'))
        for m in members:
            lam_p = (parse_lam(m),) + tgt
            comps.append((m, lam_p))
    else:                                   # A, C: shared source
        src = parse_lam(shared)
        for m in members:
            lam_p = (src,) + tuple(parse_lam(x) for x in m.split('|'))
            comps.append((m, lam_p))
    info = []
    for m, lam_p in comps:
        lam = [None] * 3
        for i, t in enumerate(perm): lam[t] = lam_p[i]
        g = kronecker(*lam)
        n1 = dim_schur(lam_p[0], ns_p[0]); n23 = dim_schur(lam_p[1], ns_p[1]) * dim_schur(lam_p[2], ns_p[2])
        if g == 0:
            print('member %s: g = 0, dropped' % m); continue
        info.append((m, lam_p, g, n1, n23))
    print('# combo n=%s d=%d ranks=%s fam=%s dir=%d shared=%s seed=%d p=%d members=%d MEMCAP=%d'
          % (a[0], d, ranks, fam, dirn, shared, seed, p, len(info), MEMCAP)); sys.stdout.flush()
    # sample sizes
    AUX = max(g for _, _, g, _, _ in info)
    if fam == 'D':
        n23 = info[0][4]
        bounds = {m: (min(n1, n23), min(n1, AUX * n23)) for m, lam_p, g, n1, n23_ in info}
        K = min(n23, sum(b[1] for b in bounds.values())) + EXTRA
        N1s = {m: min(n1, AUX * n23) + EXTRA for m, lam_p, g, n1, _ in info}
        prng = np.random.default_rng([seed, 105, dirn] + [x for l in info[0][1][1:] for x in l + (0,)])
        G = random_gs(prng, ns_p, max(N1s.values()), K)
        gsm = {m: (G[0][:N1s[m]], G[1], G[2]) for m in N1s}
        space = AUX * K
        print('# family D: shared Y = C^%d on the target side' % AUX)
    elif fam == 'B':
        n23 = info[0][4]
        bounds = {m: (min(n1, n23), min(g * n1, n23)) for m, lam_p, g, n1, n23_ in info}
        K = min(n23, sum(b[1] for b in bounds.values())) + EXTRA
        N1s = {m: min(n1, n23) + EXTRA for m, lam_p, g, n1, _ in info}
        prng = np.random.default_rng([seed, 101, dirn] + [x for l in info[0][1][1:] for x in l + (0,)])
        G = random_gs(prng, ns_p, max(N1s.values()), K)
        gsm = {m: (G[0][:N1s[m]], G[1], G[2]) for m in N1s}
        space = K
    elif fam == 'C':
        n1 = info[0][3]
        bounds = {m: (min(n1, n23), min(AUX * n1, n23)) for m, lam_p, g, n1_, n23 in info}
        N1 = min(n1, sum(b[1] for b in bounds.values())) + EXTRA
        Ks = {m: min(AUX * n1, n23) + EXTRA for m, lam_p, g, n1_, n23 in info}
        prng = np.random.default_rng([seed, 106, dirn] + list(info[0][1][0]))
        G = random_gs(prng, ns_p, N1, max(Ks.values()))
        gsm = {m: (G[0], G[1][:Ks[m]], G[2][:Ks[m]]) for m in Ks}
        space = AUX * N1
        print('# family C: shared X = C^%d on the source side' % AUX)
    else:
        n1 = info[0][3]
        bounds = {m: (min(n1, n23), min(n1, g * n23)) for m, lam_p, g, n1_, n23 in info}
        N1 = min(n1, sum(b[1] for b in bounds.values())) + EXTRA
        Ks = {m: min(n1, n23) + EXTRA for m, lam_p, g, n1_, n23 in info}
        prng = np.random.default_rng([seed, 102, dirn] + list(info[0][1][0]))
        G = random_gs(prng, ns_p, N1, max(Ks.values()))
        gsm = {m: (G[0], G[1][:Ks[m]], G[2][:Ks[m]]) for m in Ks}
        space = N1
    blocks = {}        # (m, level, r) -> compressed matrix (rows = vectors in the shared sampled space)
    single = {}
    T0 = time.time()
    for m, lam_p, g, n1_, n23_ in info:
        t0 = time.time()
        crng = np.random.default_rng([seed, 103, dirn] + [x for l in lam_p for x in l + (0,)])
        pre = {r: prepare(V[r], gsm[m], lams=lam_p) for r in ranks}
        chosen = choose_fillings(lam_p, ns_p, g, V[rhi], pre[rhi], crng)
        if len(chosen) < g:
            print('member %s: only %d of g=%d independent fillings found' % (m, len(chosen), g))
        coeffs = [int(c) for c in crng.integers(1, p, len(chosen))]
        levels = ['g'] + (['V' if fam == 'B' else 'H'] if g >= 2 else [])
        if fam in ('C', 'D'):
            levels = ['X' if fam == 'C' else 'Y']
            Psi = crng.integers(0, p, (AUX, len(chosen))).astype(np.int64)
        try:
            for r in ranks:
                Fs = [compute_F(f, *pre[r], path, inf) for f, path, inf in chosen]
                Fg = np.zeros_like(Fs[0])
                for c, F in zip(coeffs, Fs):
                    Fg = hwv_fast._fmod(Fg + c * F)
                for lev in levels:
                    if fam == 'C':
                        M = np.vstack([hwv_fast._fmod(sum(int(Psi[y, j]) * Fs[j] for j in range(len(Fs)))) for y in range(AUX)])
                        b = bounds[m][1]
                        if M.shape[1] > b + EXTRA:
                            R = crng.integers(0, p, (M.shape[1], b + EXTRA)).astype(np.float64)
                            M = fmm(M, R)
                        blocks[(m, lev, r)] = np.ascontiguousarray(M.T)
                    elif fam == 'D':
                        M = np.hstack([hwv_fast._fmod(sum(int(Psi[y, j]) * Fs[j] for j in range(len(Fs)))) for y in range(AUX)])
                        b = bounds[m][1]
                        if M.shape[0] > b + EXTRA:
                            R = crng.integers(0, p, (b + EXTRA, M.shape[0])).astype(np.float64)
                            M = fmm(R, M)
                        blocks[(m, lev, r)] = M
                    elif fam == 'B':
                        M = Fg if lev == 'g' else np.vstack(Fs)          # rows: source samples, cols: K shared
                        b = bounds[m][0 if lev == 'g' else 1]
                        if M.shape[0] > b + EXTRA:
                            R = crng.integers(0, p, (b + EXTRA, M.shape[0])).astype(np.float64)
                            M = fmm(R, M)
                        blocks[(m, lev, r)] = M
                    else:
                        M = Fg if lev == 'g' else np.hstack(Fs)          # rows: N1 shared, cols: target samples
                        b = bounds[m][0 if lev == 'g' else 1]
                        if M.shape[1] > b + EXTRA:
                            R = crng.integers(0, p, (M.shape[1], b + EXTRA)).astype(np.float64)
                            M = fmm(M, R)
                        blocks[(m, lev, r)] = np.ascontiguousarray(M.T)  # store as row vectors in the N1-space
                    single[(m, lev, r)] = modrank(blocks[(m, lev, r)])
                    blocks[(m, lev, r)] = blocks[(m, lev, r)].astype(np.float32)     # entries < p < 2^24: exact
                del Fs, Fg
        except TooExpensive as e:
            print('member %s: dropped, a flattening needs %.2e flops > MAXFLOPS' % (m, e.args[0]))
            for k in [k for k in blocks if k[0] == m]: del blocks[k]
            continue
        print('member %s lam=%s g=%d n1=%d n23=%d %s (%.1fs)' % (m, lam_p, g, n1_, n23_, ' '.join(
            '%s:%d/%d(bd %d)' % (lev, single[(m, lev, rlo)], single[(m, lev, rhi)], bounds[m][0 if lev == 'g' else 1])
            for lev in levels), time.time() - t0)); sys.stdout.flush()
    mems = sorted({k[0] for k in blocks})
    levs = {m: sorted({k[1] for k in blocks if k[0] == m}, key=lambda x: x != 'g') for m in mems}
    seen = {}
    hits = []
    crk = np.random.default_rng([seed, 107])
    def stackrank(Bs):
        rows = sum(b.shape[0] for b in Bs); w = Bs[0].shape[1]
        if rows <= w + EXTRA or rows * w < (1 << 24):
            return modrank(np.vstack(Bs).astype(np.float64), overwrite=True)
        # memory (2026-12-27): compress the stack to w + 8 random combinations of its rows (same rank unless an event
        # of probability < p^-8), accumulated block by block, instead of materialising the whole float64 stack
        C = np.zeros((w + EXTRA, w))
        for b in Bs:
            for i0 in range(0, b.shape[0], 2048):
                bb = b[i0:i0 + 2048].astype(np.float64)
                R = crk.integers(0, p, (w + EXTRA, bb.shape[0])).astype(np.float64)
                C += fmm(R, bb); hwv_fast._fmod(C)
        return modrank(C, overwrite=True)
    def test(sub, tag):
        key = tuple(sorted(sub))
        if key in seen or len(key) == 0: return seen.get(key)
        rk = tuple(stackrank([blocks[(m, lv, r)] for m, lv in key]) for r in (rlo, rhi))
        seen[key] = rk
        if rk[0] < rk[1]:
            new = not any(single[(m, lv, rlo)] < single[(m, lv, rhi)] for m, lv in key)
            line = '*** SEPARATES%s r%d<r%d fam%s dir%d %s [%s] %d/%d (%s)' % (' NEW' if new else '', rlo, rhi, fam, dirn, shared,
                    ' + '.join('%s:%s' % x for x in key), rk[0], rk[1], tag)
            print(line); sys.stdout.flush(); hits.append(line)
        return rk
    srng = np.random.default_rng([seed, 104, dirn, len(mems)])
    t1 = time.time()
    full = lambda S: [(m, levs[m][-1]) for m in S]
    gen = lambda S: [(m, levs[m][0]) for m in S]
    for m in mems:
        for lv in levs[m]: test([(m, lv)], 'single')
    if len(mems) >= 2:
        for f in (full, gen):
            test(f(mems), 'all');
            for m in mems: test(f([x for x in mems if x != m]), 'all-but-one')
        for S in itertools.combinations(mems, 2):
            for f in (full, gen): test(f(S), 'pair')
            if time.time() - t1 > MAXSUBSECS: break
        tri = list(itertools.combinations(mems, 3))
        if len(tri) > MAXTRIPLES:
            tri = [tri[i] for i in srng.choice(len(tri), MAXTRIPLES, replace=False)]
        for S in tri:
            if time.time() - t1 > MAXSUBSECS: break
            for f in (full, gen): test(f(S), 'triple')
        for _ in range(NRAND):
            if time.time() - t1 > MAXSUBSECS: break
            k = int(srng.integers(2, len(mems) + 1)); S = list(srng.choice(len(mems), k, replace=False))
            test([(mems[i], levs[mems[i]][int(srng.integers(len(levs[mems[i]])))]) for i in S], 'random')
        # greedy: add the member that keeps the r_lo rank lowest relative to r_hi (largest drop, then smallest r_hi gain)
        for start in mems[:min(len(mems), 6)]:
            if time.time() - t1 > MAXSUBSECS: break
            cur = full([start])
            while len(cur) < len(mems) and time.time() - t1 <= MAXSUBSECS:
                best = None
                for m in mems:
                    if any(x[0] == m for x in cur): continue
                    rk = test(cur + full([m]), 'greedy')
                    sc = (rk[1] - rk[0], -rk[1])
                    if best is None or sc > best[0]: best = (sc, m)
                cur = cur + full([best[1]])
    if len(mems) < 2 and not seen:
        print('GROUP fam%s dir%d %s SKIPPED: fewer than 2 members within MAXFLOPS=%.0e (%.0fs)' % (fam, dirn, shared, MAXFLOPS, time.time() - T0))
        return
    md = max(seen.items(), key=lambda kv: (kv[1][1] - kv[1][0], -len(kv[0])))
    allf = seen.get(tuple(sorted(full(mems)))); allg = seen.get(tuple(sorted(gen(mems))))
    print('GROUP fam%s dir%d %s members=%d space=%d tested=%d hits=%d maxdrop=%d at [%s] %d/%d  all(full)=%s all(g)=%s sum_singles_hi=%d (%.0fs, subsets %.0fs)'
          % (fam, dirn, shared, len(mems), space, len(seen), len(hits), md[1][1] - md[1][0], ' + '.join('%s:%s' % x for x in md[0]),
             md[1][0], md[1][1], '%d/%d' % allf if allf else '-', '%d/%d' % allg if allg else '-',
             sum(single[(m, levs[m][-1], rhi)] for m in mems), time.time() - T0, time.time() - t1))

if __name__ == '__main__':
    main()
