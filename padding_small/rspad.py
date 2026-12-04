"""666 d=8 isotypic flattening ((5,3),(3,2,1^3),(2,2,1^4)) g=2 dir 0 (H-stack; 2775 on sigma_10, 2835 generic)
on padded tensors.  usage: python3 rspad.py a,b,c r k mode   (r+k = 10)  or  python3 rspad.py ref s"""
import sys, os, json, time
sys.path.insert(0, '/home/user/rs/isotypic_flattenings'); os.chdir('/home/user/rs/isotypic_flattenings')
import numpy as np
import rankscan as R
from padlib import rand_factors, embed, pad_terms, stack
sys.path.insert(0, '/home/user/pad')
n, d = 6, 8
lam = ((5, 3), (3, 2, 1, 1, 1), (2, 2, 1, 1, 1, 1)); g = 2
SEED = 5
vecs = {r: tuple(np.random.default_rng([SEED, n, r, t]).integers(0, R.p, (r, n)) for t in range(3)) for r in range(1, 13)}
args = sys.argv[1:]
rng = np.random.default_rng([77] + [hash(a) % 100000 for a in []])
if args[0] == 'ref':
    keys = [int(args[1])]; info = {keys[0]: 'generic %s' % args[1]}
else:
    small = tuple(int(x) for x in args[0].split(',')); r, k, mode = int(args[1]), int(args[2]), args[3]
    rng = np.random.default_rng([31, r, k] + list(small) + [['gen', 'in', 'out'].index(mode)])
    keys, info = [], {}
    for j, rr in enumerate((r, r + 1)):
        X = pad_terms(rng, k, small, (n, n, n), mode)
        F = stack(embed(rand_factors(rng, rr, small), (n, n, n)), X)
        key = 100 + j; vecs[key] = tuple(np.asarray(f, dtype=np.int64) % R.p for f in F); keys.append(key)
        info[key] = dict(small=small, r=rr, k=k, mode=mode)
crng = np.random.default_rng([SEED, n, d, 0])
D = R.Direction(n, lam, g, 0, crng, vecs, 10)
for key in keys:
    t0 = time.time()
    P = D.profile(key)
    print(json.dumps(dict(info=info[key], H=P['H'], V=P['V'], secs=round(time.time() - t0))), flush=True)
