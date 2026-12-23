"""Random 3-step Lambda(C^4)-modules F -Q-> G -P-> H (P_i Q_j + P_j Q_i = 0, H maximal = (G (x) C^4)/R) with
low-rank Q_j; profile of Phi(C) = sum_{i<j} P_i Q_j (x) C_ij on R_1..R_5, C(T) r=9,10.  Only cases with
5 min(F,H) > 4 dim G (necessary for a 9|10 drop) are evaluated."""
import sys
import numpy as np
from lammod import *
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 5)
NT = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
n, m = 4, 5
pts = [('R%d' % k, Rk(rng, k)) for k in range(1, 6)] + [('T%d' % r, commut(rng, r)[0]) for r in (9, 10)]
best = 0; ev = 0
for t in range(NT):
    g = int(rng.integers(2, 9)); f = int(rng.integers(1, 3 * g + 1))
    mode = rng.integers(0, 3)
    Q = []
    for j in range(n):
        rj = int(rng.integers(1, g + 1))
        if mode == 0:      # random rank rj
            A = rng.integers(0, P, (g, rj)) @ rng.integers(0, P, (rj, f)) % P
        elif mode == 1:    # image in a fixed-dim coordinate subspace depending on j
            A = np.zeros((g, f), dtype=np.int64); rows = rng.choice(g, rj, replace=False); A[rows] = rng.integers(0, P, (rj, f))
        else:              # shared kernel structure: Q_j = S_j K with K : F -> C^s common
            s = min(f, g); K = getattr(sys.modules[__name__], '_K', None)
            if j == 0: globals()['_K'] = rng.integers(0, P, (s, f))
            A = rng.integers(0, P, (g, rj)) @ rng.integers(0, P, (rj, s)) @ globals()['_K'] % P
        Q.append(A)
    # R spanned by vectors in G (x) C^4 : for each basis q of F and i <= j: Q_j q (x) e_i + Q_i q (x) e_j
    vecs = []
    for q in range(f):
        for i in range(n):
            for j in range(i, n):
                v = np.zeros((g, n), dtype=np.int64)
                v[:, i] += Q[j][:, q]; v[:, j] += Q[i][:, q]
                vecs.append(v.ravel() % P)
    Rm = np.array(vecs).T
    Pt = nullspace(Rm.T)            # columns: functionals on G (x) C^4 vanishing on R  -> H^* basis
    h = Pt.shape[1]
    G_eff = rank(np.concatenate(Q, axis=1))
    if h == 0 or 5 * min(f, h) <= 4 * G_eff: continue
    Pm = Pt.T.reshape(h, g, n)       # P_i = Pm[:, :, i] : G -> H
    Pi = [Pm[:, :, i] % P for i in range(n)]
    ev += 1
    prof = []
    for _, C in pts:
        A = np.zeros((h * m, f * m), dtype=np.int64)
        for i in range(n):
            for j in range(i + 1, n):
                A = (A + np.kron((Pi[i] @ Q[j]) % P, C[i, j])) % P
        prof.append(rank(A))
    ratio = prof[-1] / G_eff
    if ratio > best or prof[3] < prof[4] or prof[5] < prof[6]:
        best = max(best, ratio)
        print('trial %d mode %d F=%d G=%d H=%d ranks %s gen/G=%.3f%s' % (t, mode, f, G_eff, h, prof, ratio,
              '  *** R4<R5' if prof[3] < prof[4] else '') + ('  *** T9<T10' if prof[5] < prof[6] else '')); sys.stdout.flush()
print('# %d trials, %d evaluated, best generic/G = %.3f' % (NT, ev, best))
