"""sflib.py -- flattening-matrix evaluation copied verbatim from isotypic_flattenings/sweep_fast.py (Echelon, slice_pm,
best_path, refine_path, compute_F), importable without running a sweep.  Exact mod p (hwv.p)."""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', 'isotypic_flattenings'))
import numpy as np
import hwv_fast
import opt_einsum as oe
from hwv import p, dim_schur, random_fillings, random_gs
from hwv_fast import prepare, build_network, find_path, execute, matmul_mod
from isoflat import partitions, kronecker, modrank
MEMCAP = int(os.environ.get('MEMCAP', str(1 << 25)))
DPMAX = int(os.environ.get('DPMAX', '24'))
MAXFLOPS = float(os.environ.get('MAXFLOPS', 'inf'))
REFINE = float(os.environ.get('REFINE', '1e11'))
REFINE_REPEATS = int(os.environ.get('REFINE_REPEATS', '1024'))
class TooExpensive(Exception):
    pass

class Echelon:
    """incremental linear independence test mod p."""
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

