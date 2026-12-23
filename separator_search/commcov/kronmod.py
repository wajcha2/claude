"""Projected Kronecker products of module flattenings of C:
   (Phi_{Q,p} (x) Phi_{Q',p'})(C) restricted to  (Q_p (x) Q'_p') (x) S  ->  (Q_{p+2} (x) Q'_{p'+2}) (x) S,
   S = Lambda^2 M or S^2 M (subspaces of M (x) M preserved by g (x) g) and, for Q = Q', p = p', also the
   S^2 / Lambda^2 parts of Q_p (x) Q_p.   Also the 'mixed' Kronecker Phi_Q(C) (x) K_{Q'}(X)  (C with X).
Profiles on R_1..R_5 (pure-C maps) and C(T) at r = 8, 9, 10."""
import sys, itertools
import numpy as np
from lammod import *
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
n, m = 4, 5
pts = [('R%d' % k, Rk(rng, k)) for k in range(1, 6)] + [('T%d' % r, commut(rng, r)[0]) for r in (8, 9, 10)]

def sym_basis(d, kind):
    """columns: basis of S^2 or Lambda^2 inside C^d (x) C^d"""
    cols = []
    for a in range(d):
        for b in range(a if kind == 'S' else a + 1, d):
            v = np.zeros(d * d, dtype=np.int64)
            v[a * d + b] += 1; v[b * d + a] += (1 if kind == 'S' else -1)
            cols.append(v % P)
    return np.array(cols).T

def perm_23(dq, dq2, mm):
    """permutation matrix (Q (x) M) (x) (Q' (x) M) -> (Q (x) Q') (x) (M (x) M)"""
    N = dq * mm * dq2 * mm
    Pm = np.zeros((N, N), dtype=np.int64)
    for q in range(dq):
        for a in range(mm):
            for q2 in range(dq2):
                for b in range(mm):
                    src = ((q * mm + a) * dq2 + q2) * mm + b
                    dst = ((q * dq2 + q2) * mm + a) * mm + b
                    Pm[dst, src] = 1
    return Pm

def proj_restrict(Big, dqin, dq2in, dqout, dq2out, Ssub, Qsub_in=None, Qsub_out=None):
    """Big acts on (Q_in (x) M) (x) (Q2_in (x) M) -> out.  Reorder to (Q Q')(M M), restrict input to Qsub_in (x) Ssub,
    project output onto the same-type subspace (via left-inverse = transpose-based projection: use the subspace basis
    and solve)."""
    Pin = perm_23(dqin, dq2in, m); Pout = perm_23(dqout, dq2out, m)
    B2 = (Pout @ Big @ Pin.T) % P
    Qi = Qsub_in if Qsub_in is not None else np.eye(dqin * dq2in, dtype=np.int64)
    Qo = Qsub_out if Qsub_out is not None else np.eye(dqout * dq2out, dtype=np.int64)
    In = np.kron(Qi, Ssub) % P
    Out = np.kron(Qo, Ssub) % P
    # output projection: coordinates w.r.t. Out of the component; use a complement-free projector built from
    # the g-invariant decomposition: for S/Lambda subspaces the projector is (1 +- swap)/2, so use Out^T-like dual basis
    # simplest: map M (x) M -> S via symmetrisation (rows = Out^T up to scaling, valid since S, Lambda are orthogonal
    # complements for the standard pairing and g (x) g-stable)
    return (Out.T @ B2 @ In) % P

mods = {'Lam': free(n, {0: 1})}
S1 = syzygy(trivial(n)); mods['Om1'] = S1; mods['Om2'] = syzygy(S1)
cases = [('Lam', 1, 'Lam', 1), ('Lam', 1, 'Lam', 0), ('Lam', 0, 'Lam', 0), ('Lam', 0, 'Lam', 2), ('Lam', 1, 'Lam', 2),
         ('Lam', 1, 'Om2', 2), ('Om2', 2, 'Om2', 2), ('Lam', 1, 'Om1', 1), ('Om1', 2, 'Lam', 1)]
for (q1, p1, q2, p2) in cases:
    Q1, Q2 = mods[q1], mods[q2]
    if Q1.d(p1 + 2) == 0 or Q2.d(p2 + 2) == 0: continue
    for kind in ('S', 'A'):
        Ssub = sym_basis(m, kind)
        variants = [('all', None, None)]
        if q1 == q2 and p1 == p2:
            variants += [('Qsym', sym_basis(Q1.d(p1), 'S'), sym_basis(Q1.d(p1 + 2), 'S')),
                         ('Qalt', sym_basis(Q1.d(p1), 'A'), sym_basis(Q1.d(p1 + 2), 'A'))]
        for vn, Qi, Qo in variants:
            prof = []
            for _, C in pts:
                B = np.kron(phi(Q1, p1, C), phi(Q2, p2, C)) % P
                prof.append(rank(proj_restrict(B, Q1.d(p1), Q2.d(p2), Q1.d(p1 + 2), Q2.d(p2 + 2), Ssub, Qi, Qo)))
            tag = ('  *** R4<R5' if prof[3] < prof[4] else '') + ('  *** T9<T10' if prof[-2] < prof[-1] else '')
            print('%s_%d (x) %s_%d  M-part %s  Q-part %s  ranks %s%s' % (q1, p1, q2, p2, 'S2M' if kind == 'S' else 'L2M', vn, prof, tag))
            sys.stdout.flush()
