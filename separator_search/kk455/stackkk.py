"""Kronecker-Koszul (Dolezalek-Michalek arXiv 2602.12762) flattenings of an ARBITRARY 3-tensor, applied to
(stacked) isotypic tensors Y(T) of T^{(x)d}, exact mod p.  Agent kk455.

Isotypic tensor: component lam = (la|lb|lc) of T^{(x)d}, T in C^n0 (x) C^n1 (x) C^n2 (rank-one vectors), multiplicity
g = Kronecker coefficient.  g independent tableau functionals f_j give the 4-tensor Y4[j, a, b, c] =
<Y_j, g_a v_la (x) g'_b v_lb (x) g''_c v_lc> over orbit points (an injective coordinate embedding of S_la etc. when
the number of points >= dim).  The 3-tensor Z is Y4 with the multiplicity index j grouped with factor s ('M on s'),
or a generic combination of the g functionals ('gen', 1-dim U).  Every factor of Z is then replaced by a random
quotient C^{N_i} -> C^{m_i} (m_i chosen per flattening to keep both sides <= cap).

KK flattening: k copies of Z; per factor i a set partition of the copies into blocks b with exterior shift dp_b;
T_pi = Z^{(x)k} contracted with W_b : V_i^{(x)m} -> Lambda^{m+dp} V_i (x) Lambda^dp V_i^*  (e_{x1}^...^e_{xm}^e_I),
then each space goes to the domain or codomain.  k = 1, dp on one factor = classical Koszul flattening."""
import sys, os, itertools, math, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', 'isotypic_flattenings'))
sys.path.insert(0, HERE)
import isoflat
P = int(os.environ.get('PRIME', '524287'))
isoflat.p = P
import hwv
hwv.p = P
import hwv_fast
hwv_fast.p = P
isoflat.p = P          # hwv resets isoflat.p on import
from isoflat import modrank, partitions, kronecker
from hwv import dim_schur, random_fillings
import opt_einsum as oe
from kkenum import set_partitions, chromatic, vanishes

def perm_sign(seq):
    inv = sum(1 for i in range(len(seq)) for j in range(i + 1, len(seq)) if seq[i] > seq[j])
    return -1 if inv % 2 else 1

_Wcache = {}
def wedge_tensor(n, m, dp):
    """W[x1..xm, J, I] = sign with e_{x1}^..^e_{xm}^e_I = sign e_J (0 if not distinct / I not in J)."""
    key = (n, m, dp)
    if key in _Wcache: return _Wcache[key]
    Js = list(itertools.combinations(range(n), m + dp)); Is = list(itertools.combinations(range(n), dp))
    Ji = {J: k for k, J in enumerate(Js)}
    W = np.zeros((n,) * m + (len(Js), len(Is)), dtype=np.float64)
    for ii, I in enumerate(Is):
        rest = [x for x in range(n) if x not in I]
        for xs in itertools.permutations(rest, m):
            seq = list(xs) + list(I)
            J = tuple(sorted(seq))
            W[xs + (Ji[J], ii)] = perm_sign([J.index(v) for v in seq]) % P
    _Wcache[key] = W
    return W

def kk_tensor(Z, cfg, k):
    """T_pi for the dense 3-tensor Z (float64 residues) and config cfg = ((i, copies, dp), ...)."""
    sym = oe.get_symbol
    x = {(t, i): sym(3 * t + i) for t in range(k) for i in range(3)}
    nxt = 3 * k
    ops, out, spaces = [], '', []
    for t in range(k):
        ops.append((x[(t, 0)] + x[(t, 1)] + x[(t, 2)], Z))
    for bi, (i, cp, dp) in enumerate(cfg):
        W = wedge_tensor(Z.shape[i], len(cp), dp)
        lj = sym(nxt); nxt += 1
        s = ''.join(x[(t, i)] for t in cp) + lj
        spaces.append((bi, 'J', W.shape[-2]))
        if dp:
            li = sym(nxt); nxt += 1
            s += li; out += lj + li; spaces.append((bi, 'I', W.shape[-1])); ops.append((s, W))
        else:
            out += lj; ops.append((s, np.ascontiguousarray(W[..., 0])))
    eq = ','.join(i for i, _ in ops) + '->' + out
    path, info = oe.contract_path(eq, *[A.shape for _, A in ops], shapes=True, optimize='auto-hq')
    return hwv_fast.execute(ops, out, path), spaces

def flat_rank(Tt, spaces, mask):
    n = len(spaces)
    dom = [j for j in range(n) if mask >> j & 1]; cod = [j for j in range(n) if not mask >> j & 1]
    M = np.transpose(Tt, dom + cod).reshape(math.prod(spaces[j][2] for j in dom), -1)
    if M.shape[0] > M.shape[1]: M = M.T
    return modrank(np.ascontiguousarray(M))

def connected(k, cfg):
    par = list(range(k))
    def f(a):
        while par[a] != a: a = par[a]
        return a
    for i, cp, dp in cfg:
        for t in cp[1:]: par[f(t)] = f(cp[0])
    return len({f(t) for t in range(k)}) == 1

def configs(k, dpmax, maxblock=3):
    """all KK configs with k copies (connected copy graph, not identically zero), up to copy permutations."""
    P_ = list(set_partitions(range(k))); seen = set()
    for combo in itertools.product(P_, repeat=3):
        blocks = [(i, tuple(sorted(b))) for i in range(3) for b in combo[i]]
        if any(len(b) > maxblock for _, b in blocks): continue
        for dps in itertools.product(*[range(0, dpmax + 1) for _ in blocks]):
            cfg = tuple((i, b, dp) for (i, b), dp in zip(blocks, dps))
            if not connected(k, cfg): continue
            if k == 1 and sum(dps) == 0: continue
            key = min(tuple(sorted((i, tuple(sorted(pm[t] for t in b)), dp) for i, b, dp in cfg))
                      for pm in itertools.permutations(range(k)))
            if key in seen: continue
            seen.add(key)
            if vanishes(k, [[(b, dp) for (ii, b, dp) in cfg if ii == i] for i in range(3)]): continue
            yield cfg

def desc(cfg):
    return '; '.join('V%d:' % i + ','.join('{%s}%s' % (''.join(str(t + 1) for t in b), '+%d' % dp if dp else '')
                                          for ii, b, dp in cfg if ii == i) for i in range(3))

def space_sizes(cfg, ms):
    s = []
    for i, cp, dp in cfg:
        s.append(math.comb(ms[i], len(cp) + dp))
        if dp: s.append(math.comb(ms[i], dp))
    return s

def choose_dims(cfg, ns, cap, mask, minside=2, pad=0):
    """largest quotient dims m_i <= n_i (greedy decrease of the factor with the biggest m) such that both sides of the
    flattening `mask` are <= cap; also m_i >= m+dp of every block.  returns (ms, dom, cod) or None."""
    need = [min(ns[i], max([len(cp) + dp + (1 if dp else 0) for i2, cp, dp in cfg if i2 == i] + [3])) for i in range(3)]
    ms = [ns[i] + (pad if any(len(cp) + dp >= 2 for i2, cp, dp in cfg if i2 == i) else 0) for i in range(3)]
    used = {i for i, _, _ in cfg}
    while True:
        s = space_sizes(cfg, ms)
        dm = math.prod(s[j] for j in range(len(s)) if mask >> j & 1); cd = math.prod(s) // dm
        if dm <= cap and cd <= cap:
            return (tuple(ms), dm, cd) if min(dm, cd) >= minside else None
        # shrink the factor whose reduction lowers the larger side most, relative
        best = None
        for i in used:
            if ms[i] - 1 < need[i]: continue
            m2 = list(ms); m2[i] -= 1
            s2 = space_sizes(cfg, m2)
            dm2 = math.prod(s2[j] for j in range(len(s2)) if mask >> j & 1); cd2 = math.prod(s2) // dm2
            key = (max(dm2, cd2), -min(dm2, cd2))
            if best is None or key < best[0]: best = (key, m2)
        if best is None: return None
        ms = best[1]

# ---------------------------------------------------------------- isotypic tensors
def rvecs(rng, r, ns):
    return tuple(rng.integers(0, P, (r, n)) for n in ns)

def probe3(lam, fill, vecs, G):
    PR = G[0].shape[0]
    idx = np.array(list(itertools.product(range(PR), range(PR))))
    F = hwv_fast.flattening_matrix_fast(lam, fill, vecs, (G[0], G[1][idx[:, 0]], G[2][idx[:, 1]]))
    return F.reshape(PR, PR, PR)

def pick_fills(lam, ns, rng, vecs_high, g):
    G = tuple(rng.integers(0, P, (8, n, n)) for n in ns)
    fills, probes, tries = [], [], 0
    while len(fills) < g and tries < 100 * g:
        f = random_fillings(rng, lam); tries += 1
        Pq = probe3(lam, f, vecs_high, G)
        if np.any(Pq) and modrank(np.array([q.ravel() for q in probes] + [Pq.ravel()])) == len(fills) + 1:
            fills.append(f); probes.append(Pq)
    assert len(fills) == g, 'only %d of %d fillings' % (len(fills), g)
    return fills

def iso4(lam, fills, vecs, gpts, chunk=4000):
    """Y4[j, a, b, c] (float64 residues), gpts = (GA (NA,n0,n0), GB, GC)."""
    GA, GB, GC = gpts
    nb, nc = GB.shape[0], GC.shape[0]
    idx = np.array(list(itertools.product(range(nb), range(nc))))
    out = []
    for f in fills:
        cols = []
        for s in range(0, len(idx), chunk):
            cols.append(hwv_fast.flattening_matrix_fast(lam, f, vecs, (GA, GB[idx[s:s + chunk, 0]], GC[idx[s:s + chunk, 1]])))
        out.append(np.hstack(cols).reshape(GA.shape[0], nb, nc))
    return np.stack(out).astype(np.float64) % P

def stack3(Y4, s, coeffs=None):
    """3-tensor: M grouped with factor s (s = 0,1,2), or s = 'gen' (generic combination of the g functionals)."""
    g = Y4.shape[0]
    if s == 'gen':
        return np.tensordot(coeffs.astype(np.float64), Y4, axes=([0], [0])) % P
    Z = np.moveaxis(Y4, s + 1, 1)                     # (g, N_s, ., .)
    Z = Z.reshape((g * Z.shape[1],) + Z.shape[2:])
    return np.moveaxis(Z, 0, s)

def quotient(Z, Qs):
    for i, Q in enumerate(Qs):
        if Q is not None:
            Z = np.moveaxis(np.tensordot(Q.astype(np.float64), np.moveaxis(Z, i, 0), axes=([1], [0])) % P, 0, i)
    return np.ascontiguousarray(Z)
