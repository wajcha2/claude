"""Padding experiments: T in small format (a,b,c) embedded in (N,N,N) + k rank-one terms.
Tensors are given by factor matrices (r x n_t) mod p."""
import numpy as np, itertools, sys
sys.path.insert(0, '/home/user/repo/isotypic_flattenings')
import isoflat
from isoflat import modrank
p = isoflat.p

def rand_factors(rng, r, dims):
    return [rng.integers(0, p, (r, n)) for n in dims]

def embed(F, big):
    # zero-pad factor columns: small coordinates are the first ones
    return [np.hstack([f, np.zeros((f.shape[0], N - f.shape[1]), dtype=np.int64)]) for f, N in zip(F, big)]

def pad_terms(rng, k, small, big, mode):
    """k rank-one terms in the big format. mode: 'in' = inside small space, 'out' = only new coordinates
    in every factor (block-diagonal / direct sum), 'gen' = generic in big space."""
    out = []
    for t in range(3):
        f = np.zeros((k, big[t]), dtype=np.int64)
        if mode == 'in':
            f[:, :small[t]] = rng.integers(0, p, (k, small[t]))
        elif mode == 'out':
            if big[t] == small[t]:
                f[:] = rng.integers(0, p, (k, big[t]))   # no new directions in this factor
            else:
                f[:, small[t]:] = rng.integers(0, p, (k, big[t] - small[t]))
        else:
            f[:] = rng.integers(0, p, (k, big[t]))
        out.append(f)
    return out

def stack(F, G):
    return [np.vstack([f, g]) for f, g in zip(F, G)]

def dense(F):
    A, B, C = [np.asarray(f, dtype=object) for f in F]
    T = np.zeros((A.shape[1], B.shape[1], C.shape[1]), dtype=object)
    for i in range(A.shape[0]):
        T = (T + np.einsum('a,b,c->abc', A[i], B[i], C[i])) % p
    return np.array(T, dtype=np.int64)

def koszul(T, pp, m, rng, dirn=0):
    """Koszul flattening T_A^{wedge pp}: Lambda^pp A' (x) B^* -> Lambda^{pp+1} A' (x) C after a random
    projection A -> A' = C^m.  Returns rank mod p."""
    T = np.moveaxis(T, dirn, 0)
    n = T.shape[0]
    P = rng.integers(0, p, (m, n))
    Tm = np.einsum('ia,abc->ibc', P.astype(object), T.astype(object)) % p
    Tm = np.array(Tm, dtype=np.int64)
    nb, nc = T.shape[1], T.shape[2]
    S1 = list(itertools.combinations(range(m), pp)); S2 = list(itertools.combinations(range(m), pp + 1))
    i2 = {s: i for i, s in enumerate(S2)}
    M = np.zeros((len(S2) * nc, len(S1) * nb), dtype=np.int64)
    for j, S in enumerate(S1):
        for a in range(m):
            if a in S: continue
            U = tuple(sorted(S + (a,)))
            sign = (-1) ** sum(1 for x in S if x < a)
            i = i2[U]
            # block (i, j): C x B matrix = sign * Tm[a].T
            M[i*nc:(i+1)*nc, j*nb:(j+1)*nb] = (sign * Tm[a].T) % p
    return modrank(M % p)
