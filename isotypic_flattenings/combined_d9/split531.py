# Split the remaining 5x5x5 family-E components of source 531 in two halves by size (alternating),
# writing resume files: split531_skipA.log (the half job d does; job a skips it) and
# split531_skipD.log (the half job a does; job d skips it).  Run from isotypic_flattenings/combined.
import sys, re, glob
sys.path.insert(0, '.')
from combflat import Context
J = '../combined_d9/logs/jobs/'
R = '../combined_d9/logs/resume/'
P = lambda s: tuple(int(c) for c in s)
ctx = Context((5,5,5), 9, [9,10], seed=5, dirn=0, cache=None, only_sources=[P('531')])
W = lambda t: ctx.g[t]*ctx.N1[t[0]]*ctx.K[t[1:]]
D = set()
for f in sorted(glob.glob(J+'d9_555_E_emax1e8*_part*.log')) + [R+'complete_555.log']:
    for l in open(f):
        if l.startswith('famE '): D.add(l[5:].split(' g=')[0])
rem = sorted([t for t in ctx.g if ctx.g[t] >= 2 and str(t) not in D], key=W)
toA, toD = rem[0::2], rem[1::2]
if '--write' in sys.argv:
    open(R+'split531_skipA.log','w').write(''.join('famE %s g=split531 (assigned to d9_555_E_emax1e8_d)\n' % (t,) for t in toD))
    open(R+'split531_skipD.log','w').write(''.join('famE %s g=split531 (assigned to d9_555_E_emax1e8)\n' % (t,) for t in toA))
print('531 remaining', len(rem), 'to a', len(toA), 'to d', len(toD), 'work a %.3g d %.3g' % (sum(map(W,toA)), sum(map(W,toD))))
