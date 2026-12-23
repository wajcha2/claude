"""Graded modules over the exterior algebra Lambda(L), L = C^n, exact mod P, and the
'module flattenings' of the level-1 commutator covariant C in Lambda^2 L (x) End(M):

    Phi_{Q,p}(C) = sum_{i<j} E_i E_j (x) C_ij :  Q_p (x) M  ->  Q_{p+2} (x) M .

If C in R_k (C_ij = U_j V_i - U_i V_j, inner dim k) and E_i E_j = -E_j E_i, Phi factors through
(L.Q_p) (x) C^k, so rank <= k * dim(L.Q_p).  For C = C(T) = ([X_i,X_j]), Phi = K_Q(X)^2 with
K_Q(X) = sum E_i (x) X_i (a Young-type flattening of T).
A module: dict deg -> dim, and E[i][t] = matrix (dim[t+1] x dim[t]).  All arithmetic mod P."""
import itertools, os
import numpy as np
import flint

P = int(os.environ.get('PRIME', '524287'))

def nm(A):
    A = np.asarray(A, dtype=np.int64) % P
    return flint.nmod_mat(A.shape[0], A.shape[1], [int(x) for x in A.ravel()], P)

def to_np(Mf):
    return np.array([[int(x) for x in row] for row in Mf.tolist()], dtype=np.int64).reshape(Mf.nrows(), Mf.ncols())

def rank(A):
    A = np.asarray(A)
    if A.size == 0: return 0
    return nm(A).rank()

def nullspace(A):
    """basis of {x : A x = 0} as columns (np array ncols x k)."""
    A = np.asarray(A, dtype=np.int64)
    if A.shape[0] == 0: return np.eye(A.shape[1], dtype=np.int64)
    X, nul = nm(A).nullspace()
    X = to_np(X)
    return X[:, :nul]

def colbasis(A):
    """independent columns spanning the column space"""
    A = np.asarray(A, dtype=np.int64) % P
    if A.shape[1] == 0: return A
    R = to_np(nm(A.T).rref()[0])
    rows = [r for r in R if np.any(r)]
    return np.array(rows, dtype=np.int64).T.reshape(A.shape[0], len(rows))

def solve(B, Y):
    """X with B X = Y (B full column rank)."""
    if Y.shape[1] == 0: return np.zeros((B.shape[1], 0), dtype=np.int64)
    # least: use normal-free approach: pick independent rows
    Bt = nm(B.T)
    R, piv = None, None
    # rref of [B | Y]
    aug = np.concatenate([B, Y], axis=1) % P
    Rr = to_np(nm(aug).rref()[0])
    k = B.shape[1]
    # pivot columns of the first k: since B full col rank, rref top k rows = [I | X]
    assert np.array_equal(Rr[:k, :k], np.eye(k, dtype=np.int64)), 'B not full column rank'
    assert not np.any(Rr[k:, k:]), 'Y not in span(B)'
    return Rr[:k, k:]

class Module:
    def __init__(self, n, dims, E):
        self.n = n; self.dims = dict(dims); self.E = E   # E[i][t] : dims[t] -> dims[t+1]
    def d(self, t): return self.dims.get(t, 0)
    def act(self, i, t):
        if self.d(t) == 0 or self.d(t + 1) == 0: return np.zeros((self.d(t + 1), self.d(t)), dtype=np.int64)
        return self.E[i][t]
    def degs(self): return sorted(t for t in self.dims if self.dims[t] > 0)
    def check(self):
        for t in self.degs():
            for i in range(self.n):
                for j in range(i, self.n):
                    A = (self.act(i, t + 1) @ self.act(j, t) + self.act(j, t + 1) @ self.act(i, t)) % P
                    assert not np.any(A), ('not anticommuting', i, j, t)
        return True
    def hilb(self): return [self.d(t) for t in range(min(self.degs()), max(self.degs()) + 1)]
    def LQ(self, t):
        """dim of L.Q_t inside Q_{t+1}"""
        if self.d(t) == 0 or self.d(t + 1) == 0: return 0
        return rank(np.concatenate([self.act(i, t) for i in range(self.n)], axis=1))

def subsets(n, k): return list(itertools.combinations(range(n), k))

def wedge_left(n, i, S):
    """e_i ^ e_S = sign * e_{S+i}"""
    if i in S: return 0, None
    sign = (-1) ** sum(1 for s in S if s < i)
    return sign, tuple(sorted(S + (i,)))

def free(n, gens):
    """free module Lambda(L) (x) E, gens = {deg: mult}; basis (subset, generator)"""
    basis = {}
    for g, m in gens.items():
        for k in range(n + 1):
            for S in subsets(n, k):
                for a in range(m):
                    basis.setdefault(g + k, []).append((S, g, a))
    idx = {t: {b: j for j, b in enumerate(B)} for t, B in basis.items()}
    E = [{} for _ in range(n)]
    for t, B in basis.items():
        if t + 1 not in basis: continue
        for i in range(n):
            A = np.zeros((len(basis[t + 1]), len(B)), dtype=np.int64)
            for j, (S, g, a) in enumerate(B):
                s, S2 = wedge_left(n, i, S)
                if s: A[idx[t + 1][(S2, g, a)], j] = s % P
            E[i][t] = A
    Mo = Module(n, {t: len(B) for t, B in basis.items()}, E)
    Mo.basis = basis
    return Mo

def submodule(Q, gens):
    """gens: dict deg -> matrix (dim Q_t x m) of generators.  Returns (Sub, incl) with incl[t]: Sub_t -> Q_t"""
    incl = {}
    for t in range(min(Q.degs()), max(Q.degs()) + 2):
        cols = []
        if t in gens and gens[t].shape[1]: cols.append(gens[t] % P)
        if t - 1 in incl and incl[t - 1].shape[1]:
            for i in range(Q.n): cols.append((Q.act(i, t - 1) @ incl[t - 1]) % P)
        if cols and Q.d(t):
            B = colbasis(np.concatenate(cols, axis=1))
            if B.shape[1]: incl[t] = B
    return restrict(Q, incl), incl

def restrict(Q, incl):
    E = [{} for _ in range(Q.n)]
    for t in incl:
        if t + 1 in incl:
            for i in range(Q.n):
                E[i][t] = solve(incl[t + 1], (Q.act(i, t) @ incl[t]) % P)
    return Module(Q.n, {t: B.shape[1] for t, B in incl.items()}, E)

def quotient(Q, incl):
    """Q / Sub where incl[t] gives the submodule basis; returns module with projections"""
    proj = {}; dims = {}
    for t in Q.degs():
        S = incl.get(t, np.zeros((Q.d(t), 0), dtype=np.int64))
        # complement: rows of a matrix whose kernel is span(S): left nullspace
        if S.shape[1] == 0: Pm = np.eye(Q.d(t), dtype=np.int64)
        else:
            Pm = nullspace(S.T).T     # rows: functionals vanishing on S
        if Pm.shape[0]: proj[t] = Pm; dims[t] = Pm.shape[0]
    E = [{} for _ in range(Q.n)]
    for t in proj:
        if t + 1 in proj:
            # induced map: proj[t+1] E_i = A proj[t]   -> A = proj[t+1] E_i * section(t)
            sec = section(proj[t])
            for i in range(Q.n):
                E[i][t] = (proj[t + 1] @ Q.act(i, t) @ sec) % P
    return Module(Q.n, dims, E), proj

def section(Pm):
    """right inverse of a full-row-rank matrix Pm (r x d): S with Pm S = I"""
    r, d = Pm.shape
    Rr = to_np(nm(np.concatenate([Pm, np.eye(r, dtype=np.int64)], axis=1)).rref()[0])
    # find pivot columns among first d
    piv = []
    row = 0
    for c in range(d):
        if row < r and Rr[row, c] == 1 and not np.any(Rr[row, :c]):
            piv.append(c); row += 1
    S = np.zeros((d, r), dtype=np.int64)
    for k, c in enumerate(piv):
        S[c] = Rr[k, d:]
    assert np.array_equal((Pm @ S) % P, np.eye(r, dtype=np.int64))
    return S

def dual(Q):
    """Q^*: (Q^*)_{-t} = (Q_t)^*, e_i acts by -(-1)^t transpose (sign makes it a module)"""
    dims = {-t: Q.d(t) for t in Q.degs()}
    E = [{} for _ in range(Q.n)]
    for t in Q.degs():
        # e_i : (Q^*)_{-t-1} -> (Q^*)_{-t}   is transpose of E_i : Q_t -> Q_{t+1}
        if Q.d(t + 1):
            for i in range(Q.n):
                E[i][-t - 1] = ((1 if t % 2 == 0 else -1) * Q.act(i, t).T) % P
    return Module(Q.n, dims, E)

def tensor(Q1, Q2):
    """Hopf tensor product: e_i acts as e_i (x) 1 + (-1)^{deg} 1 (x) e_i"""
    dims = {}; comp = {}
    for t1 in Q1.degs():
        for t2 in Q2.degs():
            t = t1 + t2; comp.setdefault(t, []).append((t1, t2))
    off = {}
    for t, L in comp.items():
        o = 0
        for (t1, t2) in L: off[(t1, t2)] = o; o += Q1.d(t1) * Q2.d(t2)
        dims[t] = o
    E = [{} for _ in range(Q1.n)]
    for t, L in comp.items():
        if t + 1 not in dims: continue
        for i in range(Q1.n):
            A = np.zeros((dims[t + 1], dims[t]), dtype=np.int64)
            for (t1, t2) in L:
                c0 = off[(t1, t2)]; w = Q1.d(t1) * Q2.d(t2)
                if (t1 + 1, t2) in off:
                    r0 = off[(t1 + 1, t2)]
                    A[r0:r0 + Q1.d(t1 + 1) * Q2.d(t2), c0:c0 + w] += np.kron(Q1.act(i, t1), np.eye(Q2.d(t2), dtype=np.int64))
                if (t1, t2 + 1) in off:
                    r0 = off[(t1, t2 + 1)]
                    A[r0:r0 + Q1.d(t1) * Q2.d(t2 + 1), c0:c0 + w] += (1 if t1 % 2 == 0 else -1) * np.kron(np.eye(Q1.d(t1), dtype=np.int64), Q2.act(i, t2))
            E[i][t] = A % P
    return Module(Q1.n, dims, E)

def generators(Q):
    """minimal generators: for each t, a complement of L.Q_{t-1} in Q_t (columns)"""
    gens = {}
    for t in Q.degs():
        if Q.d(t - 1):
            Im = np.concatenate([Q.act(i, t - 1) for i in range(Q.n)], axis=1) % P
            B = colbasis(Im)
        else:
            B = np.zeros((Q.d(t), 0), dtype=np.int64)
        # extend B to a basis
        cur = B
        for j in range(Q.d(t)):
            e = np.zeros((Q.d(t), 1), dtype=np.int64); e[j] = 1
            C2 = np.concatenate([cur, e], axis=1)
            if rank(C2) > cur.shape[1]:
                gens.setdefault(t, []).append(j); cur = C2
    return {t: np.eye(Q.d(t), dtype=np.int64)[:, js] for t, js in gens.items()}

def syzygy(Q):
    """Omega(Q) = kernel of the projective cover Lambda (x) gens -> Q"""
    G = generators(Q)
    F = free(Q.n, {t: g.shape[1] for t, g in G.items()})
    # map pi_t : F_t -> Q_t ; basis element (S, g, a) -> e_S * gen
    pi = {}
    for t, B in F.basis.items():
        A = np.zeros((Q.d(t), len(B)), dtype=np.int64)
        for j, (S, g, a) in enumerate(B):
            v = G[g][:, a].copy()
            tt = g
            for s in reversed(S):    # e_S = e_{s1} ^ ... ^ e_{sk}: apply last first
                v = Q.act(s, tt) @ v % P; tt += 1
            if Q.d(t): A[:, j] = v
        pi[t] = A
    incl = {}
    for t in F.basis:
        K = nullspace(pi[t]) if Q.d(t) else np.eye(F.d(t), dtype=np.int64)
        if K.shape[1]: incl[t] = K
    return restrict(F, incl)

def cosyzygy(Q): return dual(syzygy(dual(Q)))

def trivial(n): return Module(n, {0: 1}, [{} for _ in range(n)])

def shift(Q, s):
    return Module(Q.n, {t + s: d for t, d in Q.dims.items()}, [{t + s: A for t, A in Ei.items()} for Ei in Q.E])

# ---------------------------------------------------------------- points
def Rk(rng, k, n=4, m=5):
    U = rng.integers(0, P, (k, n, m)); V = rng.integers(0, P, (k, n, m))
    N = np.einsum('sia,sjb->ijab', U, V) % P
    return (N - np.transpose(N, (1, 0, 2, 3))) % P

def inv_mod(A):
    return to_np(nm(A).inv())

def commut(rng, r, n=4, m=5):
    U, V, W = rng.integers(0, P, (r, n + 1)), rng.integers(0, P, (r, m)), rng.integers(0, P, (r, m))
    T = np.einsum('li,lj,lk->ijk', U, V, W) % P
    Ti = inv_mod(T[0]); X = [(T[i] @ Ti) % P for i in range(1, n + 1)]
    C4 = np.zeros((n, n, m, m), dtype=np.int64)
    for i in range(n):
        for j in range(n):
            C4[i, j] = (X[i] @ X[j] - X[j] @ X[i]) % P
    return C4, X

def phi(Q, p, C4):
    """Phi_{Q,p}(C) : Q_p (x) M -> Q_{p+2} (x) M"""
    n = Q.n; m = C4.shape[2]
    A = np.zeros((Q.d(p + 2) * m, Q.d(p) * m), dtype=np.int64)
    for i in range(n):
        for j in range(i + 1, n):
            EE = (Q.act(i, p + 1) @ Q.act(j, p)) % P
            if np.any(EE): A = (A + np.kron(EE, C4[i, j])) % P
    return A

def omega_rank(Q, p, rng):
    w = rng.integers(0, P, (Q.n, Q.n)); w = (w - w.T) % P
    A = np.zeros((Q.d(p + 2), Q.d(p)), dtype=np.int64)
    for i in range(Q.n):
        for j in range(i + 1, Q.n):
            A = (A + w[i, j] * (Q.act(i, p + 1) @ Q.act(j, p))) % P
    return rank(A)
