"""Two-level blocked exact rank mod p (big555, 2026-12-23).
Outer panels of width B (default 512) are factored with the isoflat.modrank inner scheme (inner block 32, row pivoting,
rank deficiency handled by skipping pivot-free columns); the trailing matrix is then updated with one triangular solve
(explicit inverse of the unit lower K x K block, recursive) and one GEMM with inner dimension K <= B.  float64 exact:
every matmul has <= B terms of size < p^2 (B p^2 < 2^53 for p < 2^21, B <= 2048)."""
import numpy as np

def _mm(X, Y, p, out=None):
    Z = X @ Y
    np.mod(Z, p, out=Z)
    return Z

def unit_lower_inv(L, p):
    K = L.shape[0]
    if K <= 64:
        X = np.eye(K)
        for j in range(K - 1):
            X[j + 1:] -= np.outer(L[j + 1:, j], X[j]); np.mod(X[j + 1:], p, out=X[j + 1:])
        return X
    h = K // 2
    A = unit_lower_inv(L[:h, :h], p); C = unit_lower_inv(L[h:, h:], p)
    X = np.zeros((K, K)); X[:h, :h] = A; X[h:, h:] = C
    X[h:, :h] = (-_mm(C, _mm(L[h:, :h], A, p), p)) % p
    return X

def _inner_panel(A, r, c0, c1, p, block=32):
    """factor columns c0..c1 of rows r.. in place (multipliers stored, full-row swaps); returns pivot columns."""
    n = A.shape[0]; piv_all = []; r0 = r
    for b0 in range(c0, c1, block):
        if r == n: break
        b1 = min(c1, b0 + block); piv = []; k = 0
        for c in range(b0, b1):
            nz = np.flatnonzero(A[r + k:, c])
            if nz.size == 0: continue
            i = r + k + nz[0]
            if i != r + k: A[[r + k, i]] = A[[i, r + k]]
            inv = float(pow(int(A[r + k, c]), p - 2, p))
            below = A[r + k + 1:, c]
            if below.size:
                np.mod(below * inv, p, out=below)
                rest = A[r + k + 1:, c + 1:b1]
                if rest.size:
                    rest -= np.outer(below, A[r + k, c + 1:b1]); np.mod(rest, p, out=rest)
            piv.append(c); k += 1
            if r + k == n: break
        if k == 0: continue
        if b1 < c1:
            L = A[r:, piv]
            U12 = A[r:r + k, b1:c1]
            for j in range(k - 1):
                U12[j + 1:] -= np.outer(L[j + 1:k, j], U12[j]); np.mod(U12[j + 1:], p, out=U12[j + 1:])
            T = A[r + k:, b1:c1]
            T -= L[k:] @ U12; np.mod(T, p, out=T)
        r += k; piv_all += piv
    return piv_all

def rank2(A, p, B=512, overwrite=False, tstep_elems=1 << 24):
    A = np.asarray(A)
    if A.ndim != 2 or A.size == 0: return 0
    if A.shape[0] > A.shape[1]: A = np.ascontiguousarray(A.T, dtype=np.float64)
    elif not (overwrite and A.dtype == np.float64 and A.flags.c_contiguous): A = np.array(A, dtype=np.float64)
    np.mod(A, p, out=A)
    n, m = A.shape; r = 0
    for c0 in range(0, m, B):
        if r == n: break
        c1 = min(m, c0 + B)
        piv = _inner_panel(A, r, c0, c1, p)
        k = len(piv)
        if k == 0: continue
        if c1 < m and r + k < n:
            L11 = np.tril(A[r:r + k, piv], -1) + np.eye(k)
            Li = unit_lower_inv(L11, p)
            U12 = _mm(Li, A[r:r + k, c1:], p)
            A[r:r + k, c1:] = U12
            L21 = np.ascontiguousarray(A[r + k:, piv])
            ts = max(1, tstep_elems // max(1, m - c1))
            for i0 in range(r + k, n, ts):
                T = A[i0:i0 + ts, c1:]
                T -= L21[i0 - r - k:i0 - r - k + ts] @ U12; np.mod(T, p, out=T)
        r += k
    return r
