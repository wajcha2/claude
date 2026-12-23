"""Quadratic covariant Psi(C) = S^2M (x) S^2M^* part of C ^ C  (Lambda^4 L = det): the only quadrics vanishing on R_1 (555).
Profiles of several flattenings of Psi on R_1..R_5 and C(T), r=8,9,10."""
import sys, itertools
import numpy as np
from lammod import *
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
n, m = 4, 5
def perm_sign(p):
    s = 1
    for i in range(len(p)):
        for j in range(i + 1, len(p)):
            if p[i] > p[j]: s = -s
    return s
def Y_of(C):
    Y = np.zeros((m, m, m, m), dtype=np.int64)
    for p in itertools.permutations(range(4)):
        i, j, k, l = p
        if i < j and k < l:
            Y = (Y + perm_sign(p) * np.einsum('ab,cd->abcd', C[i, j], C[k, l])) % P
    return Y            # Y[a,b,a',b']
def Psi(C):
    Y = Y_of(C)
    return (Y + np.transpose(Y, (2, 1, 0, 3))) % P      # symmetrise a<->a' (then also b<->b')
def Lam(C):
    Y = Y_of(C)
    return (Y - np.transpose(Y, (2, 1, 0, 3))) % P
if __name__ == "__main__":
  pts = [('R%d' % k, Rk(rng, k)) for k in range(1, 6)] + [('T%d' % r, commut(rng, r)[0]) for r in (8, 9, 10)]
  fl = {
   'aa|bb (25x25 M(x)M vs M*M*)': lambda Y: Y.transpose(0, 2, 1, 3).reshape(25, 25),
   'ab|ab (M(x)M* vs M(x)M*)': lambda Y: Y.reshape(25, 25),
   'a|ba\'b\'': lambda Y: Y.reshape(5, 125),
  }
  for nm_, F in (('Psi', Psi), ('Lam2part', Lam)):
      Ys = {k: F(C) for k, C in pts}
      for fn, f in fl.items():
          print(nm_, fn, [rank(f(Ys[k])) for k, _ in pts])
      # Koszul on M (first slot a) with M (x) M^* (x) M^* rest: Lambda^p M (x) (rest1)^* -> Lambda^{p+1} M (x) rest2
