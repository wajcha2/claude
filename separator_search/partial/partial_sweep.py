"""python3 partial_sweep.py n d r_low,r_high [seed] [worker nworkers]     (n = 4 or n1,n2,n3)

PARTIAL multiplicity stacks of isotypic flattenings (agent 'partial', 2026-12-23).  For a component lam with Kronecker
coefficient g and a direction t (source S^{l_t}V^*), the g independent fillings F_1..F_g (as in sweep_fast.py) are mixed
by a random g x g matrix A, G_i = sum_j A_ij F_j, so that span(G_1..G_k) is the flattening family of a GENERIC
k-dimensional subspace U of the multiplicity space.  For every k = 1..g:
   H_k = [G_1 | ... | G_k]   (S^{l_t}V^* -> U^* (x) S^{l_i}V (x) S^{l_j}V),   rank <= min(n_t, k n_i n_j)
   V_k = [G_1 ; ... ; G_k]   (U (x) S^{l_t}V^* -> S^{l_i}V (x) S^{l_j}V),     rank <= min(k n_t, n_i n_j)
All prefix ranks come from ONE elimination (modrank_pivots: left-to-right row-pivoted elimination; the pivot columns
are the greedy leftmost independent columns, so rank of the first m columns = number of pivot columns < m).
k = 1 is gN (generic functional) and k = g is HN / VN of sweep_fast.
Sampling: N1 = min(n_t, g n_ij) + 8 source points, K = min(g n_t, n_ij) + 8 target pairs; H uses the first
min(n_t, n_ij) + 8 columns of each block, V the first min(n_t, n_ij) + 8 rows (rank of every block <= min(n_t, n_ij)).
Env: PMODE = H | V | HV (default HV), DIRS (e.g. 0,2; default all), ONLY=file (one component per line, processed in
FILE ORDER), PRIME (default 524287; e.g. 524269), CLAIMDIR, RESUME=log1:log2, MEMCAP, MAXFLOPS, MAXELEM (skip a
direction whose g*N1*K exceeds it, default 1.2e8 = 1 GB), plus sweep_fast's path options.
Output: 'lam=... g=.. dims=..  H1:[a1,..,ag]/[b1,..,bg] V1:... ' with a = rank profile at r_low, b at r_high;
'*** SEPARATES' if a_k < b_k for some k."""
import os, sys
P = int(os.environ.get('PRIME', '524287'))
import hwv; hwv.p = P
import isoflat; isoflat.p = P
import hwv_fast; hwv_fast.p = P
import numpy as np
import time, itertools, ast, fcntl
import opt_einsum as oe
from hwv import dim_schur, random_fillings, random_gs
from hwv_fast import prepare, build_network, find_path, execute
from isoflat import partitions, kronecker
p = P
ns = tuple(int(x) for x in sys.argv[1].split(','))
ns = ns * 3 if len(ns) == 1 else ns
d = int(sys.argv[2]); ranks = [int(x) for x in sys.argv[3].split(',')]
SEED = int(sys.argv[4]) if len(sys.argv) > 4 else 5
WORKER, NWORKERS = (int(sys.argv[5]), int(sys.argv[6])) if len(sys.argv) > 6 else (0, 1)
NOV = False
MEMCAP = int(os.environ.get('MEMCAP', str(1 << 25)))
DPMAX = int(os.environ.get('DPMAX', '24'))     # max number of tensors for the DynamicProgramming path fallback
MAXCOST = float(os.environ.get('MAXCOST', 'inf'))
MAXDIM = float(os.environ.get('MAXDIM', 'inf'))
MAXFLOPS = float(os.environ.get('MAXFLOPS', 'inf'))

class TooExpensive(Exception):
    """raised by compute_F before any work when the estimated flop count of one flattening exceeds MAXFLOPS"""
ROWCAP = os.environ.get('ROWCAP', '1') == '1'   # cap the number of sampled rows/columns by the rank bounds (noV only)
# path refinement (2026-10-23, see refine_path): contractions estimated above REFINE flops get a RandomGreedy search with
# REFINE_REPEATS trials (REFINE_REPEATS <= 128: off, the old paths)
REFINE = float(os.environ.get('REFINE', '1e11'))
REFINE_REPEATS = int(os.environ.get('REFINE_REPEATS', '1024'))
CLAIMDIR = os.environ.get('CLAIMDIR', 'claims_n%s_d%d' % ('x'.join(map(str, ns)) if len(set(ns)) > 1 else ns[0], d))
PR1, PR2 = 8, 16                       # probe size (source points x target pairs)
EXTRA = 8                              # extra columns in the random compression of HN
# Memory of the V-stack pass (2026-10-19): with V-stacks a direction held the g flattenings (S = g*N1*K*8 bytes), the H
# compression matrix R (about S), np.vstack (S) and modrank's float64 copy (S), up to ~4S = 11 GB for the C^4x5x5 d=8
# components with a 1440-dimensional factor; a worker was OOM-killed with four running.  VONLY=1 skips the H-stack
# in V mode (gN and HN of the same components come from the noV pass), the g flattenings are freed before modrank, and
# with VLOCK_GB > 0 a V-stack larger than that is stacked and ranked by one worker at a time (flock on
# CLAIMDIR/.vstack.lock), so a worker peaks at ~2S and the waiting ones hold S.  Defaults keep the old behaviour.
VONLY = os.environ.get('VONLY', '0') == '1'
VLOCK_GB = float(os.environ.get('VLOCK_GB', '0'))
# Restarts (2026-10-22): with CKPT_SECS > 0 the noV streaming path below saves the partial sums of a direction (Fgen, H,
# the generator states and the rank results so far) every CKPT_SECS seconds to CLAIMDIR/ckpt/<component>_s<seed>_d<dirn>.npz,
# and a relaunch that resumes this direction (from its '#partial' line) continues after the last folded flattening.  The
# filling choice before the loop is deterministic, so results are identical.  0 (default) = off.
CKPT_SECS = float(os.environ.get('CKPT_SECS', '0'))
# LOWMEM=1 (default since 2026-10-23): the noV streaming path keeps F as float64, updates Fgen and H in row chunks and
# ranks H in place; LOWMEM=0 gives the previous code (identical results)
LOWMEM = os.environ.get('LOWMEM', '1') == '1'
rlo, rhi = ranks[0], ranks[-1]

def dims_of(lam):
    return tuple(dim_schur(l, ns[t]) for t, l in enumerate(lam))

def cost_proxy(lam, g):
    """ordering of the components: cheapest first.  COSTMODE=rowcap (default with ROWCAP): g * N1 * K with the
    row/column caps, i.e. small targets first; otherwise the original g * sum_i (n_i + 4)^2."""
    dims = dims_of(lam)
    if ROWCAP and os.environ.get('COSTMODE', 'rowcap') == 'rowcap':
        tot = 0
        for t in range(3):
            n1 = dims[t]; n23 = dims[(t + 1) % 3] * dims[(t + 2) % 3]
            tot += (min(n1, g * n23) + 8) * (min(n1, n23) + 8)
        return g * tot
    return g * sum((x + 4) ** 2 for x in dims)

def slice_pm(pm, ys, zs):
    return [{l: A[ys] for l, A in pm[0].items()}, {l: A[zs] for l, A in pm[1].items()}, {l: A[zs] for l, A in pm[2].items()}]

def best_path(ops, out, repeats=128, cheap=False):
    """flop-optimised RandomGreedy path; if its largest intermediate (exact simulation of execute()) exceeds MEMCAP,
    the size-minimising dynamic-programming path is tried and kept when smaller.  RandomGreedy is unseeded and
    occasionally returns a path with an intermediate carrying only word indices (up to r^d elements), which no
    batch splitting can shrink -- that was the cause of 13 GB OOM kills at d = 9."""
    path, info = find_path(ops, out, None, 'greedy' if cheap else oe.RandomGreedy(max_repeats=repeats))   # cheap: probes (8 x 16 points)
    big = hwv_fast.largest_intermediate(ops, out, path)
    if big > MEMCAP and len(ops) <= DPMAX:
        # the DP optimiser's subset table grows exponentially with the number of tensors: 7 GB observed for a d = 14
        # network (block loop, 2508 x 1 points); above DPMAX tensors the RandomGreedy path is kept (more block
        # splitting, identical results)
        path2, info2 = find_path(ops, out, None, oe.DynamicProgramming(minimize='size'))
        big2 = hwv_fast.largest_intermediate(ops, out, path2)
        if big2 < big:
            path, info, big = path2, info2, big2
    return path, info, big

def refine_path(ops, out, path, info, big, mult=1):
    """(2026-10-23) for an expensive contraction (path estimate x mult blocks > REFINE flops) a longer RandomGreedy search
    (REFINE_REPEATS trials; its trials include the 128 seeded trials of best_path) replaces the path when it needs fewer
    flops and its largest intermediate stays within max(MEMCAP, big).  Seconds against hours: on a C^5 d = 14 block
    network (1 x 2454 points) 1.45e9 -> 9.8e8 flops per block and the largest intermediate 3.8e7 -> 5.0e6.  Any path
    gives the same matrix (exact arithmetic)."""
    if info is None or REFINE_REPEATS <= 128 or float(info.opt_cost) * mult <= REFINE:
        return path, info, big
    p2, i2 = find_path(ops, out, None, oe.RandomGreedy(max_repeats=REFINE_REPEATS))
    b2 = hwv_fast.largest_intermediate(ops, out, p2)
    if float(i2.opt_cost) < float(info.opt_cost) and b2 <= max(MEMCAP, big):
        return p2, i2, b2
    return path, info, big

def compute_F(f, vm, pm, path=None, info=None, cheap=False, as_float=False):
    """flattening matrix F[Y, Z]; if the path's largest intermediate exceeds MEMCAP, the evaluation points are
    split into blocks (first over Z, then over Y, down to single points) until every intermediate fits.
    as_float: F as float64 residues (what execute() produces; saves the int64 copy), else int64."""
    N1, K = next(iter(pm[0].values())).shape[0], next(iter(pm[1].values())).shape[0]
    ops, out = build_network(f, vm, pm)
    if path is None:
        path, info, big = best_path(ops, out, cheap=cheap)
    else:
        big = hwv_fast.largest_intermediate(ops, out, path)      # exact simulation of execute()
        if big > MEMCAP:
            path, info, big = best_path(ops, out)
    if big <= MEMCAP:
        if info is not None and float(info.opt_cost) > MAXFLOPS:
            raise TooExpensive(float(info.opt_cost))
        if not cheap:
            path, info, big = refine_path(ops, out, path, info, big)
        F = execute(ops, out, path)
        return F if as_float else F.astype(np.int64)
    # Block splitting.  Two halving orders are tried, Z (target pairs) first and Y (source points) first, each down
    # to the first block shape whose path fits MEMCAP, and the order with the smaller total flop count
    # (flops per block x number of blocks) is used.  The point-independent parts of the network are recomputed in
    # every block, so the total cost depends strongly on which side is cut: for ((9,4),(3,3,3,3,1),(3,3,3,3,1)) at
    # d = 13 (683 x 233 points) Z-first ends at 6 x 1 blocks with 4.2e13 flops, Y-first at 1 x 233 blocks with
    # 5.7e12.  The result F is the same (exact arithmetic, block-wise assembly).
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
    if total > MAXFLOPS:                     # decided on the unrefined estimate, as before 2026-10-23
        raise TooExpensive(total)
    if not cheap:
        nblk = (-(-N1 // yb)) * (-(-K // zb))
        ops, out = build_network(f, vm, slice_pm(pm, slice(0, yb), slice(0, zb)))
        pb, ib, bb = refine_path(ops, out, pb, ib, bb, nblk)
        total = float(ib.opt_cost) * nblk
    print("# blocks: %s-first (%d x %d) of %d x %d, %.2e flops, largest intermediate %.2e" % (order, yb, zb, N1, K, total, bb), file=sys.stderr); sys.stderr.flush()
    if total > MAXFLOPS:
        raise TooExpensive(total)
    if bb > MEMCAP:
        print("# memory: no path within MEMCAP even for 1x1 blocks (largest intermediate %.2e elements); proceeding" % bb, file=sys.stderr); sys.stderr.flush()
    F = np.zeros((N1, K), dtype=np.float64 if as_float else np.int64)
    for y0 in range(0, N1, yb):
        for z0 in range(0, K, zb):
            ys, zs = slice(y0, min(N1, y0 + yb)), slice(z0, min(K, z0 + zb))
            ops, out = build_network(f, vm, slice_pm(pm, ys, zs))
            # the full-block path pb is used for the partial edge blocks as well: the network is the same (only the
            # Y/Z dimensions shrink), so every intermediate is at most the full block's, i.e. <= MEMCAP.  The former
            # best_path(ops, out, 32)[0] here returned an UNCHECKED RandomGreedy path; for a d = 9 edge block of 8
            # rows it carried a word-index-only intermediate (r^d elements): 13 GB anon-rss, OOM kill (2026-10-04).
            F[ys, zs] = execute(ops, out, pb)
    return F


PMODE = PMODE0 = os.environ.get('PMODE', 'HV')
DIRS = [int(x) for x in os.environ.get('DIRS', '0,1,2').split(',')]
MAXELEM = float(os.environ.get('MAXELEM', '1.2e8'))

def modrank_pivots(M, block=32):
    """pivot columns of left-to-right, row-pivoted elimination of M over F_p (copy of isoflat.modrank that returns
    the list of pivot columns; float64 exact, M is destroyed if it is a float64 C-contiguous array)."""
    A = np.ascontiguousarray(M, dtype=np.float64)
    np.mod(A, p, out=A)
    n, m = A.shape
    r = 0; pivs = []
    for c0 in range(0, m, block):
        if r == n:
            break
        c1 = min(m, c0 + block)
        piv_cols = []; k = 0
        for c in range(c0, c1):
            nz = np.flatnonzero(A[r + k:, c])
            if nz.size == 0:
                continue
            i = r + k + nz[0]
            if i != r + k:
                A[[r + k, i]] = A[[i, r + k]]
            inv = float(pow(int(A[r + k, c]), p - 2, p))
            below = A[r + k + 1:, c]
            if below.size:
                np.mod(below * inv, p, out=below)
                rest = A[r + k + 1:, c + 1:c1]
                if rest.size:
                    rest -= np.outer(below, A[r + k, c + 1:c1])
                    np.mod(rest, p, out=rest)
            piv_cols.append(c); k += 1
            if r + k == n:
                break
        if k == 0:
            continue
        if c1 < m:
            L = A[r:, piv_cols]
            U12 = A[r:r + k, c1:]
            for j in range(k - 1):
                U12[j + 1:] -= np.outer(L[j + 1:k, j], U12[j])
                np.mod(U12[j + 1:], p, out=U12[j + 1:])
            L21 = L[k:]
            tstep = max(1, (1 << 23) // max(1, m - c1))
            for i0 in range(0, L21.shape[0], tstep):
                T = A[r + k + i0:r + k + i0 + tstep, c1:]
                T -= L21[i0:i0 + tstep] @ U12
                np.mod(T, p, out=T)
        r += k; pivs += piv_cols
    return pivs

def prefix_ranks(blocks, transpose):
    """blocks G_1..G_g (float64, entries in [0,p)); ranks of [G_1..G_k] (H) or [G_1;..;G_k] (V) for k = 1..g"""
    w = blocks[0].shape[0] if transpose else blocks[0].shape[1]
    M = np.hstack([B.T if transpose else B for B in blocks])
    pivs = np.array(modrank_pivots(M), dtype=np.int64)
    return [int(np.sum(pivs < (k + 1) * w)) for k in range(len(blocks))]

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

def direction(lam, g, dirn, crng):
    perm = [dirn] + [t for t in range(3) if t != dirn]
    lam_p = tuple(lam[t] for t in perm); ns_p = tuple(ns[t] for t in perm)
    n1 = dim_schur(lam_p[0], ns_p[0])
    n23 = dim_schur(lam_p[1], ns_p[1]) * dim_schur(lam_p[2], ns_p[2])
    nb = min(n1, n23) + 8                       # enough rows / columns per block
    N1 = min(n1, g * n23) + 8 if 'H' in PMODE else nb
    K = min(g * n1, n23) + 8 if 'V' in PMODE else nb
    if g * N1 * K > MAXELEM:
        return None, (N1, K)
    gs = random_gs(crng, ns_p, N1, K)
    gp = random_gs(crng, ns_p, PR1, PR2)
    V = {r: tuple(vecs[r][t] for t in perm) for r in ranks}
    pre = {r: prepare(V[r], gs, lams=lam_p) for r in ranks}
    prb = prepare(V[rhi], gp, lams=lam_p)
    ech, chosen, tried = Echelon(), [], 0
    maxtry = 60 * g + 100
    while len(chosen) < g and tried < maxtry:
        batch = []
        while len(batch) < 2 * (g - len(chosen)) + 4 and tried < maxtry:
            f = random_fillings(crng, lam_p); tried += 1
            v = compute_F(f, *prb, cheap=True).ravel()
            if v.any():
                batch.append((f, v))
        scored = []
        for f, v in batch:
            ops, out = build_network(f, *pre[rhi])
            path, info = find_path(ops, out, None, oe.RandomGreedy(max_repeats=32))
            scored.append((float(info.opt_cost), tried, f, v, path, info))
        scored.sort(key=lambda x: x[:2])
        for c, _, f, v, path, info in scored:
            if len(chosen) < g and ech.add(v):
                if c > 1e8:
                    ops, out = build_network(f, *pre[rhi])
                    path, info = find_path(ops, out, None, oe.RandomGreedy(max_repeats=128))
                chosen.append((f, path, info))
    if len(chosen) < g:
        return {'span': len(chosen)}, (N1, K)
    A = crng.integers(0, p, (g, g)).astype(np.float64)
    res = {}
    for r in ranks:
        Fst = np.empty((g, N1, K))
        for j, (f, path, info) in enumerate(chosen):
            Fst[j] = compute_F(f, *pre[r], path, info, as_float=True)
        if r == rhi:
            assert all(Fst[j].any() for j in range(g)), 'zero flattening'
        Fst = Fst.reshape(g, N1 * K)
        Gst = np.empty_like(Fst)
        step = 1 << 20
        for c0 in range(0, N1 * K, step):            # exact: g * p^2 < 2^53
            Gst[:, c0:c0 + step] = np.fmod(A @ Fst[:, c0:c0 + step], p)
        del Fst
        Gs = list(Gst.reshape(g, N1, K))
        if 'H' in PMODE:
            res.setdefault('H', []).append(prefix_ranks([G[:, :min(K, nb)] for G in Gs], False))
        if 'V' in PMODE:
            res.setdefault('V', []).append(prefix_ranks([G[:min(N1, nb), :] for G in Gs], True))
        del Gs, Gst
    return res, (N1, K)

rng = np.random.default_rng(SEED)
vecs = {r: tuple(rng.integers(0, p, (r, ns[t])) for t in range(3)) for r in ranks}
DONE = set()
for lf in os.environ.get('RESUME', '').split(':'):
    if lf and os.path.exists(lf):
        for l in open(lf):
            if l.startswith('lam='):
                DONE.add(l.split(' g=')[0])
if ns[0] == ns[1] == ns[2]:
    triples = itertools.combinations_with_replacement(partitions(d, ns[0]), 3)
elif ns[1] == ns[2]:
    triples = ((l1, l2, l3) for l1 in partitions(d, ns[0]) for l2, l3 in itertools.combinations_with_replacement(partitions(d, ns[1]), 2))
else:
    triples = itertools.product(*(partitions(d, nt) for nt in ns))
ONLY = None
if os.environ.get('ONLY'):
    # line: <component> [TAB spec], spec = space-separated tokens like H1 V3 (which stacks/directions to compute)
    ONLY, SPEC = [], {}
    for l in open(os.environ['ONLY']):
        if not l.strip(): continue
        parts = l.rstrip('\n').split('\t')
        lam = tuple(tuple(x) for x in eval(parts[0])); ONLY.append(lam)
        if len(parts) > 1 and parts[1].strip():
            SPEC[lam] = parts[1].split()
    order = {lam: i for i, lam in enumerate(ONLY)}
comps = []
for li, lam in enumerate(triples):
    if ONLY is not None and tuple(tuple(x) for x in lam) not in order:
        continue
    g = kronecker(*lam)
    if g >= int(os.environ.get('GMIN', '3')):
        key = order[tuple(tuple(x) for x in lam)] if ONLY is not None else cost_proxy(lam, g)
        comps.append((key, li, lam, g))
comps.sort()
os.makedirs(CLAIMDIR, exist_ok=True)
print("# partial_sweep n=%s d=%d ranks=%s seed=%d worker %d/%d p=%d PMODE=%s DIRS=%s MEMCAP=%d MAXELEM=%.1e: %d components, %d already done"
      % (','.join(map(str, ns)), d, ranks, SEED, WORKER, NWORKERS, p, PMODE, DIRS, MEMCAP, MAXELEM, len(comps), len(DONE)))
sys.stdout.flush()
found = []
T0 = time.time()
for key, li, lam, g in comps:
    if ('lam=%s' % (lam,)) in DONE:
        continue
    try:
        fd = os.open(os.path.join(CLAIMDIR, str(li)), os.O_CREAT | os.O_EXCL | os.O_WRONLY)
        os.write(fd, ('%d\n' % WORKER).encode()); os.close(fd)
    except FileExistsError:
        continue
    print('#claim %d %s' % (li, lam)); sys.stdout.flush()
    t0 = time.time()
    toks, sep, notes = [], [], []
    spec = SPEC.get(tuple(tuple(x) for x in lam)) if ONLY is not None else None
    for dirn in DIRS:
        if spec is not None:
            modes = ''.join(S for S in 'HV' if '%s%d' % (S, dirn + 1) in spec)
            if not modes: continue
            PMODE = modes
        else:
            PMODE = PMODE0
        crng = np.random.default_rng([SEED, li, dirn, 7])
        try:
            res, (N1, K) = direction(lam, g, dirn, crng)
        except TooExpensive as e:
            notes.append('d%d:NOTCHECKED(flops %.1e)' % (dirn + 1, e.args[0])); continue
        if res is None:
            notes.append('d%d:SKIP(g*N1*K=%.1e)' % (dirn + 1, g * N1 * K)); continue
        if 'span' in res:
            notes.append('d%d:span=%d' % (dirn + 1, res['span'])); continue
        for S in 'HV':
            if S in res:
                a, b = res[S][0], res[S][-1]
                toks.append('%s%d:%s/%s' % (S, dirn + 1, ','.join(map(str, a)), ','.join(map(str, b))))
                ks = [k + 1 for k in range(g) if a[k] < b[k]]
                if ks:
                    sep.append('%s%d k=%s' % (S, dirn + 1, ks))
        sys.stdout.flush()
    line = "lam=%s g=%d dims=%s  %s %s (%.1fs)" % (lam, g, dims_of(lam), ' '.join(toks), ' '.join(notes), time.time() - t0)
    if sep:
        line += "  *** SEPARATES %s" % sep; found.append((lam, sep))
    print(line); sys.stdout.flush()
print("total %.0fs FOUND: %s" % (time.time() - T0, found))
