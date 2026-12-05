"""Padding configurations for rank labels.
Label L >= 100000 encodes  m = (L // 1000) % 100 points in the small subspace, k = (L // 10) % 100 extra points,
kind = L % 10 (0: extra points generic in the big space, 1: extra points with factor PAD_SEMI generic and the other
two factors inside the small space, 2: extra points inside the small space).
Small space = first PAD_SMALL[t] coordinates of factor t (original factor order).  Plain labels < 100000 = r generic
points of the big space (as usual)."""
import os, numpy as np
P = 524287

def decode(L):
    if L < 100000:
        return 0, L, 0
    return (L // 1000) % 100, (L // 10) % 100, L % 10

def label(m, k, kind=0):
    return 100000 + 1000 * m + 10 * k + kind

def config(L, ns, small, seed, semi=0):
    m, k, kind = decode(L)
    rng = np.random.default_rng([seed, 991, L])
    out = []
    for t in range(3):
        A = rng.integers(0, P, (m + k, ns[t]))
        A[:m, small[t]:] = 0
        if kind == 2 or (kind == 1 and t != semi):
            A[m:, small[t]:] = 0
        out.append(A)
    return tuple(out)

def small_from_env():
    s = os.environ.get('PAD_SMALL')
    return None if not s else tuple(int(x) for x in s.split(','))

def describe(L):
    m, k, kind = decode(L)
    if L < 100000:
        return 'G(%d)' % L
    return 'S(%d;%d%s)' % (m, k, ['', 'semi', 'in'][kind])
