# Split the remaining 5x5x5 family-E components of some sources in two halves of about equal work (sorted by size W,
# dealt alternately), for when a core idles.  Writes two resume files (skip lists, 'famE <key> g=...' lines):
#   logs/resume/<tag>_skipKeep.log = the half the NEW job does (the running job skips it after its relaunch),
#   logs/resume/<tag>_skipNew.log  = the half the running job keeps (the new job skips it).
# usage (from isotypic_flattenings/combined): python3 ../combined_d9/split_job.py <sources e.g. 621;5211;432> <tag> [--keep '<key>'] [--exclude <resume file>] [--write]
# (split531.py, 2026-12-31 06:00, was the first such split; same rule.)
import sys, glob
sys.path.insert(0, '.')
from combflat import Context
J = '../combined_d9/logs/jobs/'
R = '../combined_d9/logs/resume/'
P = lambda s: tuple(int(c) for c in s)
srcs, tag = sys.argv[1].split(';'), sys.argv[2]
ctx = Context((5,5,5), 9, [9,10], seed=5, dirn=0, cache=None, only_sources=[P(s) for s in srcs])
W = lambda t: ctx.g[t]*ctx.N1[t[0]]*ctx.K[t[1:]]
D = set()
for f in sorted(glob.glob(J+'d9_555_E_emax1e8*_part*.log')) + [R+'complete_555.log']:
    for l in open(f):
        if l.startswith('famE '): D.add(l[5:].split(' g=')[0])
# --exclude <file in logs/resume/>: components another job does (e.g. split531_skipA.log, the 531 half of _d), not split here
for i, arg in enumerate(sys.argv):
    if arg == '--exclude':
        D |= set(l[5:].split(' g=')[0] for l in open(R+sys.argv[i+1]) if l.startswith('famE '))
rem = sorted([t for t in ctx.g if ctx.g[t] >= 2 and str(t) not in D], key=W)
toNew, toKeep = rem[0::2], rem[1::2]
# --keep '<key>': the component the running job is on goes to its half (else both jobs would do it); it is swapped with
# the component of the running job's half nearest in size, so the halves stay about equal
for i, arg in enumerate(sys.argv):
    if arg == '--keep':
        k = [t for t in toNew if str(t) == sys.argv[i+1]]
        if k:
            k = k[0]; o = min(toKeep, key=lambda t: abs(W(t) - W(k)))
            toNew[toNew.index(k)] = o; toKeep[toKeep.index(o)] = k
            print('kept', k, 'swapped with', o)
if '--write' in sys.argv:
    open(R+tag+'_skipKeep.log','w').write(''.join('famE %s g=%s (assigned to the new job)\n' % (t, tag) for t in toNew))
    open(R+tag+'_skipNew.log','w').write(''.join('famE %s g=%s (kept by the running job)\n' % (t, tag) for t in toKeep))
print(sys.argv[1], 'remaining', len(rem), 'new', len(toNew), 'keep', len(toKeep),
      'work new %.3g keep %.3g' % (sum(map(W,toNew)), sum(map(W,toKeep))))
