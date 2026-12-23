"""one flattening, rank profile.  python3 one.py ns 'lam' place 'cfg' 'm0,m1,m2' maskstr rlist [seed] [Nmax]"""
import sys, ast, time
from big import *
ns = tuple(int(x) for x in sys.argv[1].split(',')); lam = ast.literal_eval(sys.argv[2]); pl = sys.argv[3]
cfg = ast.literal_eval(sys.argv[4]); mss = [tuple(int(x) for x in m.split(',')) for m in sys.argv[5].split(';')]
mask = int(sys.argv[6][::-1], 2); rl = [int(x) for x in sys.argv[7].split(',')]
seed = int(sys.argv[8]) if len(sys.argv) > 8 else 3
Nmax = int(sys.argv[9]) if len(sys.argv) > 9 else 60
t0 = time.time()
Z, info = build_Z(ns, lam, pl, rl, seed, Nmax)
print('# P=%d %s %s g=%d dims=%s N=%s concise=%s flatranks=%s (%.0fs)' % (P, lam, pl, info['g'], info['dims'], info['N'], info['fr'], info['frs'], time.time() - t0), flush=True)
for ms in mss:
    t0 = time.time()
    rk, _ = flat_ranks(Z, cfg, ms, mask, rl + ['gen'], info['rng'])
    dm, cd = sides(cfg, ms, mask)
    print('%s %s %s m=%s mask %s %dx%d ranks %s (%.0fs)' % (lam, pl, desc(cfg), ms, sys.argv[6], dm, cd, [rk[r] for r in rl + ['gen']], time.time() - t0), flush=True)
