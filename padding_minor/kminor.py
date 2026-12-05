"""k-minor flattening Phi^C_{M,k}(T) : Lambda^k A^* (x) Lambda^k B^* -> S^k C  (Dolezalek-Michalek, arXiv 2602.12762, Sec. 3):
its rank = dim of the linear span of the k x k minors of T viewed as an a x b matrix of linear forms on C^*.
Evaluation as in the paper: rank of (det(U_j^T T(p_i) V_j))_{ij} for N general points p_i in C^* and M general pairs
(U_j, V_j), U_j: C^k -> A, V_j: C^k -> B (N, M = upper bound + EXTRA).  Exact mod P = 524287."""
import numpy as np, sys, os
from math import comb
sys.path.insert(0, os.environ.get('ISODIR', '/home/user/repo/isotypic_flattenings'))
import isoflat
P = 524287
isoflat.p = P
EXTRA = 6

def batch_det(M):
    """determinants mod P of a batch of k x k integer matrices (shape (..., k, k)), exact (int64 elimination)."""
    A = np.array(M, dtype=np.int64) % P
    sh = A.shape[:-2]; k = A.shape[-1]
    A = A.reshape(-1, k, k).copy(); n = A.shape[0]
    det = np.ones(n, dtype=np.int64)
    for c in range(k):
        # pivot: first row >= c with nonzero entry in column c
        nz = A[:, c:, c] != 0
        has = nz.any(axis=1)
        piv = np.argmax(nz, axis=1) + c
        det[~has] = 0
        idx = np.nonzero(has)[0]
        swap = idx[piv[idx] != c]
        if swap.size:
            rows_c = A[swap, c, :].copy(); A[swap, c, :] = A[swap, piv[swap], :]; A[swap, piv[swap], :] = rows_c
            det[swap] = (-det[swap]) % P
        pv = A[idx, c, c]
        det[idx] = det[idx] * pv % P
        inv = np.array([pow(int(x), P - 2, P) for x in pv], dtype=np.int64) if idx.size else pv
        for rr in range(c + 1, k):
            f = A[idx, rr, c] * inv % P
            A[idx, rr, :] = (A[idx, rr, :] - f[:, None] * A[idx, c, :]) % P
    return det.reshape(sh)

def kminor_rank(T, k, rng, cap=None):
    """T: a x b x c integer array (mod P); minors of the a x b matrix with entries in C."""
    a, b, c = T.shape
    if k > min(a, b): return 0
    ub = min(comb(c + k - 1, k), comb(a, k) * comb(b, k))
    N = ub + EXTRA; M = ub + EXTRA
    if cap: N = min(N, cap); M = min(M, cap)
    pts = rng.integers(0, P, (N, c))
    Tp = np.einsum('abc,nc->nab', T % P, pts) % P            # N x a x b   (entries < P*c*P: use object-safe mod)
    U = rng.integers(0, P, (M, a, k)); V = rng.integers(0, P, (M, b, k))
    # W[n, m] = det(U_m^T Tp_n V_m)
    TV = np.einsum('nab,mbk->nmak', Tp, V) % P               # N x M x a x k
    UTV = np.einsum('mai,nmak->nmik', U, TV) % P             # N x M x k x k
    D = batch_det(UTV)
    return int(isoflat.modrank(D.astype(np.float64)))

def tensor_from_factors(F):
    T = 0
    for u, v, w in zip(*F):
        T = (T + np.einsum('a,b,c->abc', u, v, w) % P) % P
    return np.asarray(T, dtype=np.int64)
