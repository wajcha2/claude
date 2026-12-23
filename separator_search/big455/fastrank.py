"""Fast exact rank mod p of large dense matrices (agent big455).
frank(M): M (a x b) integer-valued float64 (any values; reduced mod p).  If unbalanced, random compression
R M (R random b x a, generated in chunks) to a square matrix (rank preserved w.h.p.; R random => generic rows, so
pivoting is almost never needed).  Then recursive in-place LU (Toledo-style, column splitting) with column skipping
(rank deficiency) and partial pivoting by first nonzero (full-row swaps), all matmuls in float64 with <= 2^14-term
sums of products < p^2 (p < 2^19.5 => exact < 2^53), reductions with np.fmod.  Peak extra memory ~ one row chunk."""
import numpy as np, os
P = int(os.environ.get('PRIME', '524287'))
assert P < (1 << 20)
KCH = 1 << 12                                    # max inner dim of one exact matmul (operands |x| < 2P)
BASE = 16
RCH = 2048                                       # row chunk for trailing updates

INVP = 1.0 / P
def _modp(x):
    """x <- x mod P in place, x integer-valued float64 with |x| < 2^52 (floor trick, corrected into [0,P))."""
    q = np.multiply(x, INVP); np.floor(q, out=q); q *= P; x -= q
    np.add(x, P, out=x, where=x < 0); np.subtract(x, P, out=x, where=x >= P)

def _modp_loose(x):
    """x <- x - P*floor(x/P) in place: result in (-P, 2P) (no correction).  Operands of later matmuls may then be
    up to 2P in absolute value: products < 4P^2 <= 2^40, sums of <= KCH = 2^12 terms < 2^52: still exact."""
    q = np.multiply(x, INVP); np.floor(q, out=q); q *= P; x -= q

def _mm_sub(C, Lm, U):
    """C <- (C - Lm @ U) mod P, C/Lm/U float64 views; row-chunked, inner-dim chunked."""
    n, k = Lm.shape
    rch = max(64, min(RCH, (1 << 21) // max(1, C.shape[1])))
    for r in range(0, n, rch):
        acc = C[r:r + rch]
        for k0 in range(0, k, KCH):
            T = Lm[r:r + rch, k0:k0 + KCH] @ U[k0:k0 + KCH]
            acc -= T
            _modp_loose(acc)

def _trsm(L, X):
    """X <- L^{-1} X mod P, L unit lower triangular (k x k, entries below diag used)."""
    k = L.shape[0]
    if k <= BASE:
        for i in range(1, k):
            row = X[i]
            row -= L[i, :i] @ X[:i]
            _modp(row)
        return
    h = k // 2
    _trsm(L[:h, :h], X[:h])
    _mm_sub(X[h:], L[h:, :h], X[:h])
    _trsm(L[h:, h:], X[h:])

def _swap(A, i, j):
    tmp = A[i].copy(); A[i] = A[j]; A[j] = tmp

def _factor(A, r0, c0, c1, piv):
    """factor columns c0:c1 of A using rows r0:, columns already updated by earlier pivots. Appends pivot cols to
    piv; returns number of pivots found."""
    n = A.shape[0]
    if r0 >= n: return 0
    if c1 - c0 <= BASE:
        _modp(A[r0:, c0:c1])          # canonical residues for the zero tests
        rr = r0
        for j in range(c0, c1):
            if rr >= n: break
            col = A[rr:, j]
            if col[0] == 0:
                nz = np.flatnonzero(col)
                if nz.size == 0: continue
                _swap(A, rr, rr + nz[0])
            inv = pow(int(A[rr, j]), P - 2, P)
            m = A[rr + 1:, j]
            m *= inv; np.fmod(m, P, out=m)
            if j + 1 < c1 and rr + 1 < n:
                B = A[rr + 1:, j + 1:c1]
                B -= np.outer(m, A[rr, j + 1:c1]); _modp(B)
            piv.append(j); rr += 1
        return rr - r0
    cm = (c0 + c1) // 2
    p1 = []
    k1 = _factor(A, r0, c0, cm, p1)
    piv.extend(p1)
    if k1:
        pc = np.array(p1)
        L11 = A[r0:r0 + k1][:, pc]
        X = A[r0:r0 + k1, cm:c1]
        _trsm(L11, X)
        if r0 + k1 < n:
            L21 = np.ascontiguousarray(A[r0 + k1:][:, pc])
            _mm_sub(A[r0 + k1:, cm:c1], L21, X)
    k2 = _factor(A, r0 + k1, cm, c1, piv)
    return k1 + k2

def lu_rank(A):
    """rank of A (float64, entries in [0,P)); A is destroyed."""
    if A.size == 0: return 0
    if A.shape[0] < A.shape[1]: A = np.ascontiguousarray(A.T)
    piv = []
    return _factor(A, 0, 0, A.shape[1], piv)

def compress(M, rng=None, extra=0):
    """tall-or-wide M -> square random compression (min side + extra) with the same rank w.h.p."""
    rng = rng or np.random.default_rng()
    a, b = M.shape
    if a < b: M = M.T; a, b = b, a
    m = b + extra
    if a <= m: return np.ascontiguousarray(M, dtype=np.float64) % P
    out = np.zeros((m, b))
    for s in range(0, a, KCH):
        R = rng.integers(0, P, (m, min(KCH, a - s))).astype(np.float64)
        blk = np.asarray(M[s:s + KCH], dtype=np.float64)
        if blk.min() < 0 or blk.max() >= P: blk = blk % P
        out += R @ blk; np.fmod(out, P, out=out)
    return out

def frank(M, rng=None):
    a, b = M.shape
    if max(a, b) <= 1.3 * min(a, b):
        A = np.array(M, dtype=np.float64) % P
    else:
        A = compress(M, rng)
    return lu_rank(A)
