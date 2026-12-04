"""single isotypic component of T^{(x)d} (rankscan.Direction) on padded tensors.
usage: padiso.py n 'lam' g t small r k mode    (lam as python tuple; t = source factor)
prints H/V profiles at: generic r+k (2 tensors), generic r+k+1, padded T_r + X_k, padded T_{r+1} + X_k"""
import sys, os, json, time
sys.path.insert(0, '/home/user/rs/isotypic_flattenings'); sys.path.insert(0, '/home/user/pad')
os.chdir('/home/user/rs/isotypic_flattenings')
import numpy as np
import rankscan as R
from padlib import rand_factors, embed, pad_terms, stack
n = int(sys.argv[1]); lam = eval(sys.argv[2]); g = int(sys.argv[3]); t = int(sys.argv[4])
small = tuple(int(x) for x in sys.argv[5].split(',')); r, k, mode = int(sys.argv[6]), int(sys.argv[7]), sys.argv[8]
big = (n, n, n); d = sum(lam[0])
rng = np.random.default_rng([41, n, d, r, k] + list(small) + [['gen', 'in', 'out'].index(mode)])
vecs, info = {}, {}
def put(key, F, i):
    vecs[key] = tuple(np.asarray(f, dtype=np.int64) % R.p for f in F); info[key] = i
put(1, rand_factors(rng, r + k, big), 'gen%d' % (r + k)); put(2, rand_factors(rng, r + k, big), 'gen%d' % (r + k))
put(3, rand_factors(rng, r + k + 1, big), 'gen%d' % (r + k + 1))
for j, rr in enumerate((r, r + 1)):
    put(10 + j, stack(embed(rand_factors(rng, rr, small), big), pad_terms(rng, k, small, big, mode)), 'pad r=%d' % rr)
crng = np.random.default_rng([5, n, d, 1])
D = R.Direction(n, lam, g, t, crng, vecs, 3)
res = {}
for key in (1, 2, 3, 10, 11):
    P = D.profile(key); res[info[key] + ('' if key != 2 else 'b')] = P
ref = [max(res['gen%d' % (r + k)]['H'][i], res['gen%d' % (r + k) + 'b']['H'][i]) for i in range(g)]
refV = [max(res['gen%d' % (r + k)]['V'][i], res['gen%d' % (r + k) + 'b']['V'][i]) for i in range(g)]
P1 = res['pad r=%d' % (r + 1)]
sep = any(h > x for h, x in zip(P1['H'], ref)) or any(v > x for v, x in zip(P1['V'], refV))
print(json.dumps(dict(n=n, lam=lam, g=g, t=t, small=small, r=r, k=k, mode=mode, prof=res, separates=sep)), flush=True)
