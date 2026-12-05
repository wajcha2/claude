"""Minor flattenings and rank-one padding (thread "Test padding with minor flattenings", 2026-12-05).

Linear flattening (Koszul) of the big tensor T in C^N (x) C^N (x) C^N, after a fixed random quotient A -> A' = C^ap:
    Phi_T : Lambda^q A' (x) B^*  ->  Lambda^{q+1} A' (x) C        (q = 0 is the plain flattening B^* -> A' (x) C)
Minor flattening of order p: the block  pi_{U'} . Lambda^p Phi_T . iota_U  where U is an isotypic component of
Lambda^p(source) and U' one of Lambda^p(target) for GL(A') x GL(B) x GL(C) (joint Casimir eigenspaces; a Casimir
collision only merges components, which is still a valid, combined, test).  Entries are linear combinations of
p x p minors of Phi_T, so the block is an equivariant (isotypic) flattening of degree p.

Padding: T = sum_{i<m} (small rank one) + sum_{j<k} (generic rank one in the big space); compare ranks at m = r, r+1.
All arithmetic exact mod P = 524287 (float64 exact matmuls, modrank from isoflat)."""
import numpy as np, itertools, sys, os, json, time, pickle
from math import comb
sys.path.insert(0, os.environ.get('ISODIR', '/home/user/repo/isotypic_flattenings'))
import isoflat
P = 524287
isoflat.p = P
modrank = isoflat.modrank

def mm(A, B):
    """exact (A @ B) mod P for integer arrays with entries in [0, P); chunk the inner dim (n P^2 < 2^53)."""
    A = np.asarray(A, dtype=np.float64); B = np.asarray(B, dtype=np.float64)
    n = A.shape[1]; step = 30000; out = None
    for s in range(0, n, step):
        part = np.mod(A[:, s:s + step] @ B[s:s + step], P)
        out = part if out is None else np.mod(out + part, P)
    return out

# ---------------------------------------------------------------- representations
def wedge_basis(n, q):
    B = list(itertools.combinations(range(n), q)); return B, {s: i for i, s in enumerate(B)}

def gl_on_wedge(n, q):
    """matrices of E_ij (i,j < n) on Lambda^q C^n (wedge basis); returns dict (i,j) -> int array."""
    B, idx = wedge_basis(n, q); D = len(B); out = {}
    for i in range(n):
        for j in range(n):
            M = np.zeros((D, D), dtype=np.int64)
            for c, s in enumerate(B):
                if j not in s: continue
                if i != j and i in s: continue
                t = list(s); t[t.index(j)] = i
                # sign of sorting t
                sg = 1; tt = t[:]
                for x in range(len(tt)):
                    for y in range(x + 1, len(tt)):
                        if tt[x] > tt[y]: sg = -sg
                M[idx[tuple(sorted(tt))], c] += sg
            out[(i, j)] = M
    return out

def derivation_on_wedge(X, p):
    """dense matrix of the derivation induced by X (D x D) on Lambda^p C^D."""
    D = X.shape[0]; B, idx = wedge_basis(D, p); M = np.zeros((len(B), len(B)), dtype=np.int64)
    nz = [np.nonzero(X[:, v])[0] for v in range(D)]
    for c, S in enumerate(B):
        for l, v in enumerate(S):
            for w in nz[v]:
                if w != v and w in S: continue
                t = list(S); t[l] = w
                sg = 1
                for x in range(p):
                    for y in range(x + 1, p):
                        if t[x] > t[y]: sg = -sg
                M[idx[tuple(sorted(t))], c] += sg * X[w, v]
    return M

def casimir(gens, n):
    """sum_{ij} E_ij E_ji given dict of matrices."""
    C = 0
    for i in range(n):
        for j in range(n):
            C = C + gens[(i, j)] @ gens[(j, i)]
    return C

def lagrange_projectors(C):
    """exact idempotents onto the eigenspaces of an integer diagonalisable matrix C (mod P); eigenvalues via eigh."""
    ev = np.linalg.eigvalsh(C.astype(np.float64))
    vals = sorted(set(int(round(x)) for x in ev))
    assert max(abs(ev - np.round(ev))) < 1e-6, 'non-integer Casimir eigenvalue'
    Cm = np.mod(C, P).astype(np.float64); n = C.shape[0]; I = np.eye(n)
    projs = {}
    for lam in vals:
        Pr = I.copy()
        for mu in vals:
            if mu == lam: continue
            inv = pow((lam - mu) % P, P - 2, P)
            Pr = mm(Pr, np.mod(Cm - mu * I, P)); Pr = np.mod(Pr * inv, P)
        projs[lam] = Pr
    return projs

def components(ap, q, N, p, side):
    """isotypic idempotents of Lambda^p(V) (side='src', V = Lambda^q A' (x) B^*) or Lambda^p(W) (side='tgt',
    W = Lambda^{q+1} A' (x) C).  Returns list of (label, dim, projector)."""
    qq = q if side == 'src' else q + 1
    gA = gl_on_wedge(ap, qq); dA = comb(ap, qq)
    IA = np.eye(dA, dtype=np.int64); IN = np.eye(N, dtype=np.int64)
    gens_A = {}; gens_B = {}
    for i in range(ap):
        for j in range(ap):
            gens_A[(i, j)] = derivation_on_wedge(np.kron(gA[(i, j)], IN), p)
    for i in range(N):
        for j in range(N):
            E = np.zeros((N, N), dtype=np.int64); E[i, j] = 1
            X = -E.T if side == 'src' else E          # B^* in the source, C in the target
            gens_B[(i, j)] = derivation_on_wedge(np.kron(IA, X), p)
    CA = casimir(gens_A, ap); CB = casimir(gens_B, N)
    PA = lagrange_projectors(CA); PB = lagrange_projectors(CB)
    out = []
    for a, Pa in PA.items():
        for b, Pb in PB.items():
            Pr = mm(Pa, Pb); d = int(round(np.trace(Pr))) % P
            if d == 0: continue
            out.append(('A%d|%s%d' % (a, 'B' if side == 'src' else 'C', b), d, Pr))
    return out

# ---------------------------------------------------------------- flattening and compounds
def koszul_matrix(Tq, q):
    """Tq: ap x N x N.  rows W = (t, c), cols V = (s, b)."""
    ap, N, _ = Tq.shape
    S, _ = wedge_basis(ap, q); S1, i1 = wedge_basis(ap, q + 1)
    M = np.zeros((len(S1) * N, len(S) * N), dtype=np.int64)
    for si, s in enumerate(S):
        for a in range(ap):
            if a in s: continue
            t = tuple(sorted(s + (a,))); sg = (-1) ** sum(1 for x in s if x < a)
            M[i1[t] * N:(i1[t] + 1) * N, si * N:(si + 1) * N] += sg * Tq[a].T
    return M % P

_cidx = {}
def compound(M, p):
    """Lambda^p M (rows: p-subsets of rows, cols: p-subsets of cols, lexicographic) mod P, by Laplace on the first row."""
    if p == 1: return np.mod(M, P)
    nr, nc = M.shape
    key = (nr, nc, p)
    if key not in _cidx:
        R, _ = wedge_basis(nr, p); Cc, _ = wedge_basis(nc, p)
        _, ridx = wedge_basis(nr, p - 1); _, cidx = wedge_basis(nc, p - 1)
        i1 = np.array([I[0] for I in R]); rI = np.array([ridx[I[1:]] for I in R])
        jt = np.array([[J[t] for t in range(p)] for J in Cc]); rJ = np.array([[cidx[J[:t] + J[t + 1:]] for t in range(p)] for J in Cc])
        _cidx[key] = (i1, rI, jt, rJ)
    i1, rI, jt, rJ = _cidx[key]
    Cp = compound(M, p - 1)
    out = np.zeros((len(i1), len(jt)), dtype=np.int64)
    for t in range(p):
        term = (M[i1[:, None], jt[None, :, t]] * Cp[rI[:, None], rJ[None, :, t]]) % P
        out = (out + term) if t % 2 == 0 else (out - term)
    return np.mod(out, P)

# ---------------------------------------------------------------- test setup
class MinorFlat:
    def __init__(self, N, ap, q, p, cache='/home/user/mf/cache', seed=12345):
        self.N, self.ap, self.q, self.p = N, ap, q, p
        os.makedirs(cache, exist_ok=True)
        fn = os.path.join(cache, 'comp_N%d_a%d_q%d_p%d.pkl' % (N, ap, q, p))
        if os.path.exists(fn):
            self.src, self.tgt = pickle.load(open(fn, 'rb'))
        else:
            rng = np.random.default_rng(seed)
            self.src = []; self.tgt = []
            for lab, d, Pr in components(ap, q, N, p, 'src'):
                R = rng.integers(0, P, (Pr.shape[1], d)); self.src.append((lab, d, mm(Pr, R)))   # K: nV x d
            for lab, d, Pr in components(ap, q, N, p, 'tgt'):
                R = rng.integers(0, P, (d, Pr.shape[0])); self.tgt.append((lab, d, mm(R, Pr)))   # L: d x nW
            pickle.dump((self.src, self.tgt), open(fn, 'wb'))
        rq = np.random.default_rng(seed + 7)
        self.Pq = rq.integers(0, P, (ap, N))       # quotient A -> A'

    def blocks(self):
        return [(i, j, ls + '->' + lt, ds, dt) for i, (ls, ds, _) in enumerate(self.src) for j, (lt, dt, _) in enumerate(self.tgt)]

    def ranks(self, T, which=None):
        """ranks of all (or selected) blocks at the big tensor T (N x N x N ints mod P)."""
        Tq = np.mod(np.einsum('xa,abc->xbc', self.Pq, T) % P, P)
        Phi = koszul_matrix(Tq, self.q)
        Cp = compound(Phi, self.p)
        out = {}
        CK = {i: mm(Cp, K) for i, (_, _, K) in enumerate(self.src)}
        for (i, j, lab, ds, dt) in self.blocks():
            if which is not None and lab not in which: continue
            out[lab] = int(modrank(mm(self.tgt[j][2], CK[i])))
        out['_lin'] = int(modrank(Phi))
        return out

def padded_tensor(N, dims, m, k, rng, perm=(0, 1, 2)):
    """m rank-ones in C^dims[0] (x) C^dims[1] (x) C^dims[2] (first coordinates) + k generic rank-ones, axes permuted."""
    F = []
    for u in range(3):
        a = rng.integers(0, P, (m + k, N)); a[:m, dims[u]:] = 0; F.append(a)
    T = np.zeros((N, N, N), dtype=np.int64)
    for i in range(m + k):
        T = (T + np.einsum('a,b,c->abc', F[0][i], F[1][i], F[2][i]) % P) % P
    return np.transpose(T, perm)

if __name__ == '__main__':
    # quick generic profile
    N, ap, q, p = map(int, sys.argv[1:5])
    t0 = time.time(); mf = MinorFlat(N, ap, q, p); print('components', time.time() - t0, 's', [(l, d) for l, d, _ in mf.src], [(l, d) for l, d, _ in mf.tgt], flush=True)
    rng = np.random.default_rng(1)
    for r in range(int(sys.argv[5]), int(sys.argv[6]) + 1):
        T = padded_tensor(N, (N, N, N), r, 0, rng)
        print(r, json.dumps(mf.ranks(T)), flush=True)
