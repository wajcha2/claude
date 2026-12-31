import sys, re, glob, collections, os
sys.path.insert(0, '.')
from combflat import Context
J='../combined_d9/logs/jobs/'
def P(s): return tuple(int(c) for c in s)
allsrc='81;531;522;4311;54;441;72;6111;51111;621;5211;432;63;4221;711;42111'
ctx=Context((5,5,5),9,[9,10],seed=5,dirn=0,cache=None,only_sources=[P(s) for s in allsrc.split(';')])
W=lambda t: ctx.g[t]*ctx.N1[t[0]]*ctx.K[t[1:]]
key2t={str(t):t for t in ctx.g}
T={}
for f in sorted(glob.glob(J+'d9_555_E_emax1e8*_part*.log')):
    for l in open(f):
        if l.startswith('famE '):
            k=l[5:].split(' g=')[0]; m=re.search(r'\(([\d.]+)s\)\s*$',l)
            if m: T[k]=float(m.group(1))
D=set(T)
for l in open('../combined_d9/logs/resume/complete_555.log'):
    if l.startswith('famE '): D.add(l[5:].split(' g=')[0])
rem=[t for t in ctx.g if ctx.g[t]>=2 and str(t) not in D]
by=collections.defaultdict(list)
for k,v in T.items(): by[''.join(map(str,key2t[k][0]))].append((W(key2t[k]),v))
tot={}
for s in sorted(by):
    L=sorted(by[s]); last=L[-15:]  # the 15 largest done of this source (closest to what remains)
    avg=sum(v for _,v in last)/len(last)
    r=[t for t in rem if ''.join(map(str,t[0]))==s]
    tot[s]=avg*len(r)/3600
    print('%-6s done %3d  mean of 15 largest done %6.0fs  remaining %3d  est %6.1f h'%(s,len(L),avg,len(r),tot[s]))
# per job since 12-31 06:00: a = 441;72;4221 + its half of 531 (split531_skipD.log lists a's half), b = 621;5211;432,
# c = 4311;522;54;63;711, d = the other half of 531 (split531_skipA.log)
R='../combined_d9/logs/resume/'
half=lambda f: set(l[5:].split(' g=')[0] for l in open(R+f) if l.startswith('famE '))
hA, hD = half('split531_skipD.log'), half('split531_skipA.log')
def est(s, keys=None):
    L=sorted(by[s]); last=L[-15:]; avg=sum(v for _,v in last)/len(last)
    r=[t for t in rem if ''.join(map(str,t[0]))==s and (keys is None or str(t) in keys)]
    return len(r), avg*len(r)/3600
bB, bE = half('splitb_skipNew.log'), half('splitb_skipKeep.log')   # since 13:08: _b and _e split 621, 5211, 432
jobs={'a':[('531',hA),('441',None),('72',None),('4221',None)],'b':[(s,bB) for s in ('621','5211','432')],
      'c':[('4311',None),('522',None),('54',None),('63',None),('711',None)],'d':[('531',hD)],'e':[(s,bE) for s in ('621','5211','432')]}
for j,L in jobs.items():
    n=sum(est(s,k)[0] for s,k in L if s in by); h=sum(est(s,k)[1] for s,k in L if s in by)
    print('job %s: %3d left, est %5.1f h'%(j,n,h))
