"""Equations of R_k = Alt(rank <= k matrices in (L (x) M) x (L (x) M'))  inside  Lambda^2 L (x) M (x) M'.
(level-1 commuting-extension variety: for 5x5x5, r = 9 the commutator tuple K(X) must lie in R_4, L = C^4, M = M' = C^5).

For an isotypic type (alpha | beta | gamma), alpha |- 2d (GL(L)), beta, gamma |- d, a filling = tableaux of these shapes
filled with the 2d L-slots (two per copy of C), the d M-slots and the d M'-slots; the polynomial
f(C) = < prod over columns of upper-left column determinants , C^{(x) d} >  is a highest weight vector, and
fillings span the hwv space.  Evaluate many fillings at random points of R_k and at random points of the ambient space:
  #equations of type (alpha|beta|gamma) in degree d  =  rank(generic) - rank(R_k)   (exact mod p, w.h.p.).
usage: python3 r4eq.py nL,m,mp,k d [--types "a1,a2..|b..|c.." ...] [--fill 40] [--seed 1]"""
import numpy as np, itertools, sys, math, argparse, time
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'isotypic_flattenings'))
import hwv, isoflat
P = 524287; hwv.p = P; isoflat.p = P
from isoflat import modrank, partitions
import opt_einsum as oe
from hwv import canonical_columns, find_path, contract

def perm_sign(seq):
    return -1 if sum(1 for i in range(len(seq)) for j in range(i + 1, len(seq)) if seq[i] > seq[j]) % 2 else 1

_eps = {}
def eps(n, h):
    if (n, h) not in _eps:
        E = np.zeros((n,) * h, dtype=np.int64)
        for pm in itertools.permutations(range(h)):
            E[pm] = perm_sign(pm) % P
        _eps[(n, h)] = E
    return _eps[(n, h)]

def points_R(rng, nL, m, mp, k, N):
    pairs = list(itertools.combinations(range(nL), 2))
    out = np.zeros((N, nL, nL, m, mp), dtype=np.int64)
    for z in range(N):
        U = rng.integers(0, P, (nL * m, k)); V = rng.integers(0, P, (k, nL * mp))
        Nm = (U @ V % P).reshape(nL, m, nL, mp)
        A = (np.transpose(Nm, (0, 2, 1, 3)) - np.transpose(Nm, (2, 0, 1, 3))) % P   # A[i,j,al,be] = N_ij - N_ji
        out[z] = A
    return out

def points_gen(rng, nL, m, mp, N):
    X = rng.integers(0, P, (N, nL, nL, m, mp))
    return (X - np.transpose(X, (0, 2, 1, 3, 4))) % P

def rand_filling(rng, shapes, d):
    a, b, c = shapes
    colsL = canonical_columns(a); colsM = canonical_columns(b); colsN = canonical_columns(c)
    sL = list(rng.permutation(2 * d)); sM = list(rng.permutation(d)); sN = list(rng.permutation(d))
    return ([[sL[x] for x in col] for col in colsL], [[sM[x] for x in col] for col in colsM], [[sN[x] for x in col] for col in colsN])

def network(fill, d, dims, Npts):
    nL, m, mp = dims
    S = oe.get_symbol
    z = S(0)
    l = [S(1 + j) for j in range(2 * d)]; mu = [S(1 + 2 * d + t) for t in range(d)]; nu = [S(1 + 3 * d + t) for t in range(d)]
    idx = [z + l[2 * t] + l[2 * t + 1] + mu[t] + nu[t] for t in range(d)]
    shapes = [(Npts, nL, nL, m, mp)] * d
    eops = []
    for cols, sym, n in ((fill[0], l, nL), (fill[1], mu, m), (fill[2], nu, mp)):
        for col in cols:
            idx.append(''.join(sym[b] for b in col)); shapes.append((n,) * len(col)); eops.append(eps(n, len(col)))
    return idx, shapes, eops, z

_paths = {}
def evaluate(fill, d, dims, pts):
    Npts = pts.shape[0]
    idx, shapes, eops, z = network(fill, d, dims, Npts)
    key = (repr(fill), Npts)
    if key not in _paths:
        _paths[key] = find_path(idx, shapes, z)
    ops = [(idx[t], pts) for t in range(d)] + list(zip(idx[d:], eops))
    return contract(ops, z, _paths[key]) % P

def types_for(d, dims, full=True):
    nL, m, mp = dims
    out = []
    for a in partitions(2 * d):
        if len(a) > nL or a[0] > d or (full and len(a) < nL): continue
        for b in partitions(d):
            if len(b) > m or (full and len(b) < m): continue
            for c in partitions(d):
                if len(c) > mp or (full and len(c) < mp): continue
                if b > c and m == mp: continue      # M <-> M' symmetry (transpose blocks): keep b <= c
                out.append((tuple(a), tuple(b), tuple(c)))
    return out

if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('fmt'); ap.add_argument('d', type=int)
    ap.add_argument('--types', nargs='*'); ap.add_argument('--fill', type=int, default=40)
    ap.add_argument('--seed', type=int, default=1); ap.add_argument('--notfull', action='store_true')
    ap.add_argument('--stall', type=int, default=8)
    a = ap.parse_args()
    nL, m, mp, k = map(int, a.fmt.split(','))
    dims = (nL, m, mp); d = a.d
    rng = np.random.default_rng(a.seed)
    if a.types:
        T = [tuple(tuple(int(x) for x in s.split(',')) for s in t.split('|')) for t in a.types]
    else:
        T = types_for(d, dims, full=not a.notfull)
    print('# R_%d in Lambda^2 C^%d (x) C^%d (x) C^%d, degree %d, %d types' % (k, nL, m, mp, d, len(T))); sys.stdout.flush()
    NP = a.fill + 8
    PR = points_R(rng, nL, m, mp, k, NP); PG = points_gen(rng, nL, m, mp, NP)
    tot = 0
    for ty in T:
        t0 = time.time()
        colsG, colsR = [], []
        rg = 0; stall = 0; nf = 0
        while nf < a.fill and stall < a.stall:
            f = rand_filling(rng, ty, d); nf += 1
            vg = evaluate(f, d, dims, PG)
            if not vg.any():
                stall += 1; continue
            new = modrank(np.ascontiguousarray(np.array(colsG + [vg]) % P))
            if new > rg:
                colsG.append(vg); colsR.append(evaluate(f, d, dims, PR)); rg = new; stall = 0
            else:
                stall += 1
        rr = modrank(np.ascontiguousarray(np.array(colsR) % P)) if colsR else 0
        ne = rg - rr; tot += ne
        print('%s|%s|%s  mult>=%d  rank on R_%d = %d  equations %d%s  (%d fillings, %.1fs)' % (
            ','.join(map(str, ty[0])), ','.join(map(str, ty[1])), ','.join(map(str, ty[2])), rg, k, rr, ne,
            '   *** EQUATIONS' if ne else '', nf, time.time() - t0))
        sys.stdout.flush()
    print('# done: %d equations (hwv) in degree %d' % (tot, d))
