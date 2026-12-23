"""Generalised Kronecker-Koszul flattenings of a tensor Y of any order: a config is a list of blocks
(members, dp) where members = list of (factor f, copy t) whose vectors (all factors in one block have the same dim)
are wedged together, then ^ Lambda^dp (Koszul shift).  Every (f, t) lies in exactly one block.
T_pi(Y) = sum prod_t Y[x_{0,t}, x_{1,t}, ...] prod_b E_b.  Spaces: per block J (Lambda^{m+dp}) and I (Lambda^dp, if dp)."""
import math, itertools
import numpy as np
from kkgen import Eblock, P, LET, hwv_fast, modrank, flat, set_partitions
import opt_einsum as oe

def gkk_tensor(Y, blocks, k):
    Yf = (np.asarray(Y) % P).astype(np.float64)
    F = Yf.ndim; ds = Yf.shape
    syms = iter(oe.get_symbol(i) for i in range(10000))
    idx = {(f, t): next(syms) for t in range(k) for f in range(F)}
    ops = [(''.join(idx[(f, t)] for f in range(F)), Yf) for t in range(k)]
    out = ''; sizes = []
    for members, dp in blocks:
        n = ds[members[0][0]]
        assert all(ds[f] == n for f, t in members)
        E = Eblock(n, len(members), dp)
        lj = next(syms); s = ''.join(idx[mt] for mt in members) + lj; sizes.append(E.shape[-2])
        if dp:
            lI = next(syms); ops.append((s + lI, E)); out += lj + lI; sizes.append(E.shape[-1])
        else:
            ops.append((s, np.ascontiguousarray(E[..., 0]))); out += lj
    eq = ','.join(i for i, _ in ops) + '->' + out
    path, _ = oe.contract_path(eq, *[A.shape for _, A in ops], shapes=True, optimize='greedy')
    return hwv_fast.execute(ops, out, path), sizes

def gconfigs(ds, k, groups, dpmax):
    """groups: list of lists of factors sharing a space (e.g. [[0,1],[2],[3]]); blocks never mix groups."""
    per = []
    for gr in groups:
        mem = [(f, t) for t in range(k) for f in gr]
        opts = []
        for part in set_partitions(mem):
            n = ds[gr[0]]
            if any(len(b) > n for b in part): continue
            rngs = [range(0, min(dpmax, n - len(b)) + 1) for b in part]
            for dps in itertools.product(*rngs):
                opts.append([(sorted(b, key=lambda x: (x[1], x[0])), dp) for b, dp in zip(part, dps)])
        per.append(opts)
    for combo in itertools.product(*per):
        yield [b for opts in combo for b in opts]

def gdesc(blocks):
    return ' '.join('{%s}%s' % (','.join('%d.%d' % (f, t + 1) for f, t in m), '+%d' % dp if dp else '') for m, dp in blocks)
