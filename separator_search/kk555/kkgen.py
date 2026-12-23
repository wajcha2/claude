"""Kronecker-Koszul flattenings (Dolezalek-Michalek, arXiv 2602.12762) of an ARBITRARY 3-tensor Y, exact mod p,
applied to STACKED isotypic tensors of T^{(x)d}.

T_pi(Y) = sum over basis index tuples of prod_t Y[x_t, y_t, z_t] * prod_blocks E_b, E_b = (wedge_{t in b} e_{i, x_t}) ^ (.)
in Lambda^{m_b+dp} V_i (x) Lambda^{dp} V_i^*  (kkeval.py with the rank-one vectors replaced by the standard basis).
A config is a tuple of blocks (factor i, copies, dp) as in kkeval.configs; a flattening is a mask over its spaces.

Stacked isotypic tensor: Y4[j, a, b, c] = <F_{phi_j}(T^{(x)d}), g_a v1 (x) g'_b v2 (x) g''_c v3> (g fillings phi_j =
basis of the multiplicity space, a, b, c running over m_A, m_B, m_C random orbit points = generic quotients);
the multiplicity index j is merged into factor s (optionally projected to q dims by a random matrix)."""
import sys, os, itertools, math, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
ISO = os.path.join(HERE, '..', '..', 'isotypic_flattenings')
KK = os.environ.get('KKDIR', '/mnt/attach/project-files/flattening_candidates/opus/kk')
sys.path.insert(0, ISO); sys.path.insert(0, KK)
P = int(os.environ.get('PRIME', '524287'))
import isoflat, hwv, hwv_fast
hwv.flattening_matrix = hwv_fast.flattening_matrix_fast
import specialU, koszul
for _m in (isoflat, hwv, hwv_fast, specialU, koszul):
    _m.p = P
import kkeval
kkeval.P = P
from kkenum import set_partitions, chromatic, vanishes
from isoflat import modrank, partitions, kronecker
from hwv import dim_schur, random_fillings
import opt_einsum as oe

_Ecache = {}
def Eblock(n, m, dp):
    key = (n, m, dp)
    if key not in _Ecache:
        _Ecache[key] = kkeval.block_tensor(np.eye(n, dtype=np.int64), m, dp).astype(np.float64)
    return _Ecache[key]

LET = 'abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ'

def kk_tensor(Y, cfg, k):
    """T_pi(Y) as float64 array of residues, axes = spaces (J_b, then I_b if dp) in block order; returns (T, sizes)."""
    Yf = (np.asarray(Y) % P).astype(np.float64)
    ds = Yf.shape
    idx = [[LET[3 * t + i] for i in range(3)] for t in range(k)]   # idx[t][i] = basis index of factor i, copy t
    ops = [(''.join(idx[t]), Yf) for t in range(k)]
    nxt = 3 * k; out = ''; sizes = []
    for (i, cp, dp) in cfg:
        E = Eblock(ds[i], len(cp), dp)
        lj = LET[nxt]; nxt += 1
        s = ''.join(idx[t][i] for t in cp) + lj
        sizes.append(E.shape[-2])
        if dp:
            lI = LET[nxt]; nxt += 1
            ops.append((s + lI, E)); out += lj + lI; sizes.append(E.shape[-1])
        else:
            ops.append((s, np.ascontiguousarray(E[..., 0]))); out += lj
    eq = ','.join(i for i, _ in ops) + '->' + out
    path, _ = oe.contract_path(eq, *[A.shape for _, A in ops], shapes=True, optimize='greedy')
    Tt = hwv_fast.execute(ops, out, path)
    return Tt, sizes

def flat(Tt, mask):
    n = Tt.ndim
    dom = [j for j in range(n) if mask >> j & 1]; cod = [j for j in range(n) if not mask >> j & 1]
    M = np.transpose(Tt, dom + cod).reshape(math.prod(Tt.shape[j] for j in dom), -1)
    if M.shape[0] > M.shape[1]: M = M.T
    return np.ascontiguousarray(M)

def cfg_sizes(cfg, ds):
    s = []
    for (i, cp, dp) in cfg:
        s.append(math.comb(ds[i], len(cp) + dp))
        if dp: s.append(math.comb(ds[i], dp))
    return s

def space_perms(cfg, k):
    """permutations of the spaces induced by copy permutations fixing cfg (as a set of blocks)."""
    blocks = list(cfg); sp = []
    for bi, (i, cp, dp) in enumerate(blocks):
        sp.append((bi, 'J'))
        if dp: sp.append((bi, 'I'))
    out = []
    for pm in itertools.permutations(range(k)):
        img = [(i, tuple(sorted(pm[t] for t in cp)), dp) for (i, cp, dp) in blocks]
        try: bmap = [blocks.index(b) for b in img]
        except ValueError: continue
        if sorted(bmap) != list(range(len(blocks))): continue
        out.append([sp.index((bmap[bi], w)) for (bi, w) in sp])
    return out

def masks_of(sizes, cap, minside, perms=None):
    n = len(sizes); tot = math.prod(sizes); out = []; seen = set()
    for mask in range(1 << n):
        if mask & 1: continue
        if any(sizes[j] == 1 and mask >> j & 1 for j in range(n)): continue
        if perms:
            key = min(sum(1 << pm[j] for j in range(n) if mask >> j & 1) for pm in perms)
            cmp_ = min(sum(1 << pm[j] for j in range(n) if not mask >> j & 1) for pm in perms)
            key = min(key, cmp_)
            if key in seen: continue
            seen.add(key)
        dm = math.prod(sizes[j] for j in range(n) if mask >> j & 1); cd = tot // dm
        if dm > cap or cd > cap or min(dm, cd) < minside: continue
        out.append(mask)
    return out

def all_configs(ds, k, dpmax):
    if k == 1:
        # Koszul flattenings: one factor with a shift dp >= 1, others plain
        for i in range(3):
            for dp in range(1, min(dpmax, ds[i] - 1) + 1):
                yield tuple((j, (0,), dp if j == i else 0) for j in range(3))
        return
    yield from kkeval.configs(ds, k, dpmax)

def desc(cfg):
    return kkeval.desc(cfg)

# ---------------- stacked isotypic tensors ----------------
def find_fills(lam, n, g, rng, vecs_high):
    G = tuple(rng.integers(0, P, (8, n, n)) for _ in range(3))
    fills, probes, tries = [], [], 0
    while len(fills) < g and tries < 100 * g:
        f = random_fillings(rng, lam); tries += 1
        Pr = specialU.probe3(lam, f, vecs_high, G)
        if np.any(Pr) and modrank(np.array([q.ravel() for q in probes] + [Pr.ravel()])) == len(fills) + 1:
            fills.append(f); probes.append(Pr)
    assert len(fills) == g, (lam, len(fills), g)
    return fills

def stacked_Y4(lam, fills, vecs, gsA, gsB, gsC):
    return np.stack([koszul.iso_tensor(lam, [f], [1], vecs, gsA, gsB, gsC) % P for f in fills])

def merge(Y4, s, q=None, R=None):
    """merge multiplicity axis into factor s (index s of the 3 plain factors); optionally project to q dims with R."""
    g = Y4.shape[0]
    Z = np.moveaxis(Y4, s + 1, 1)                           # (g, n_s, others)
    Z = Z.reshape((g * Z.shape[1],) + Z.shape[2:])          # (g n_s, o1, o2)
    if R is not None:
        Z = np.tensordot(R, Z, axes=([1], [0])) % P
    return np.moveaxis(Z, 0, s)
