"""Ungraded anticommuting families E_i (i=1..4) on a space Q, Phi(C) = sum_{i<j} E_i E_j (x) C_ij on Q (x) M.
R_k bound: k * dim(sum_i Im E_i).  Test: E_i = e_i ^ + iota_{phi_i} on Lambda^. W."""
import sys, itertools
import numpy as np
from lammod import *
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
n, m = 4, 5
pts = [('R%d' % k, Rk(rng, k)) for k in range(1, 6)] + [('T%d' % r, commut(rng, r)[0]) for r in (8, 9, 10)]
def ext_ops(w):
    basis = [S for k in range(w + 1) for S in itertools.combinations(range(w), k)]
    idx = {S: a for a, S in enumerate(basis)}
    N = len(basis)
    wedge = []; iota = []
    for i in range(w):
        A = np.zeros((N, N), dtype=np.int64); B = np.zeros((N, N), dtype=np.int64)
        for S in basis:
            if i not in S:
                s = (-1) ** sum(1 for x in S if x < i); A[idx[tuple(sorted(S + (i,)))], idx[S]] = s
            else:
                s = (-1) ** sum(1 for x in S if x < i); S2 = tuple(x for x in S if x != i); B[idx[S2], idx[S]] = s
        wedge.append(A % P); iota.append(B % P)
    return wedge, iota, N
def test(name, E):
    for i in range(n):
        for j in range(n):
            assert not np.any((E[i] @ E[j] + E[j] @ E[i]) % P), (i, j)
    G = rank(np.concatenate(E, axis=1))
    Fd = E[0].shape[1]
    prof = []
    for _, C in pts:
        A = np.zeros((Fd * m, Fd * m), dtype=np.int64)
        for i in range(n):
            for j in range(i + 1, n):
                A = (A + np.kron((E[i] @ E[j]) % P, C[i, j])) % P
        prof.append(rank(A))
    print('%-40s dimQ=%d G=%d  4G=%d  ranks %s %s' % (name, Fd, G, 4 * G, prof, '  *** R4<R5' if prof[3] < prof[4] else ''))
    sys.stdout.flush()
if False:
 for w in (4, 5, 6):
     wedge, iota, N = ext_ops(w)
     # vectors e_i = random images of L in W ; phi_i random in W^* with phi_i(e_j) antisymmetric
     for trial in range(3):
         emb = rng.integers(0, P, (n, w))            # e_i = sum emb[i,a] w_a
         # wedge by e_i
         Ew = [sum(int(emb[i, a]) * wedge[a] for a in range(w)) % P for i in range(n)]
         # choose phi_i (rows of Phi: n x w) with Phi emb^T antisymmetric: solve linear system
         # unknowns Phi (n*w); constraints (Phi emb^T)_{ij} + (Phi emb^T)_{ji} = 0
         rows = []
         for i in range(n):
             for j in range(i, n):
                 r = np.zeros(n * w, dtype=np.int64)
                 r[i * w:(i + 1) * w] += emb[j]; r[j * w:(j + 1) * w] += emb[i]
                 rows.append(r % P)
         K = nullspace(np.array(rows))
         Phi = (K @ rng.integers(0, P, K.shape[1])) % P
         Phi = Phi.reshape(n, w)
         Ei = [sum(int(Phi[i, a]) * iota[a] for a in range(w)) % P for i in range(n)]
         E = [(Ew[i] + Ei[i]) % P for i in range(n)]
         test('wedge+iota W=C^%d trial %d' % (w, trial), E)
         if trial == 0:
             test('wedge only W=C^%d' % w, Ew)

# ---- odd-element modules: E_i = theta_i ^ on Lambda(C^w), theta_i random odd elements with prescribed linear part rank
def mult_op(w, coeffs):
    """left multiplication by sum_S coeffs[S] e_S on Lambda(C^w)"""
    basis = [S for k in range(w + 1) for S in itertools.combinations(range(w), k)]
    idx = {S: a for a, S in enumerate(basis)}; N = len(basis)
    A = np.zeros((N, N), dtype=np.int64)
    for S, c in coeffs.items():
        for T in basis:
            if set(S) & set(T): continue
            seq = list(S) + list(T)
            sgn = 1
            for x in range(len(seq)):
                for y in range(x + 1, len(seq)):
                    if seq[x] > seq[y]: sgn = -sgn
            A[idx[tuple(sorted(seq))], idx[T]] += sgn * c
    return A % P
if __name__ == '__main__':
    for w in (3, 4, 5):
        odd = [S for k in range(1, w + 1, 2) for S in itertools.combinations(range(w), k)]
        for linrank in range(0, min(w, 4) + 1):
            for trial in range(2):
                E = []
                lin = rng.integers(0, P, (linrank, w)) if linrank else None
                for i in range(n):
                    co = {}
                    if linrank:
                        lc = rng.integers(0, P, linrank) @ lin % P
                        for a_ in range(w): co[(a_,)] = int(lc[a_])
                    for S in odd:
                        if len(S) >= 3: co[S] = int(rng.integers(0, P))
                    E.append(mult_op(w, co))
                test('odd theta, W=C^%d, linear rank %d (%d)' % (w, linrank, trial), E)
