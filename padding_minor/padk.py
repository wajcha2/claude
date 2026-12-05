"""padded k-minor test: python3 padk.py N abc r svals [seeds]
prints for each (placement of small dims, C factor = minor factor, k): ranks at S(r;s) and S(r+1;s)"""
import numpy as np, sys, itertools, json
from kminor import *
N=int(sys.argv[1]); dims=tuple(int(c) for c in sys.argv[2]); r=int(sys.argv[3])
svals=[int(x) for x in sys.argv[4].split(',')]; seeds=[int(x) for x in (sys.argv[5] if len(sys.argv)>5 else '1').split(',')]
out=open('/home/user/mf/padk_results.jsonl','a')
def padded(dims,m,s,rng):
    F=[]
    for u in range(3):
        A=rng.integers(0,P,(m+s,N)); A[:m,dims[u]:]=0; F.append(A)
    return tensor_from_factors(F)
places=sorted(set(itertools.permutations(dims)))
for pl in places:
  for s in svals:
    for sd in seeds:
      rng=np.random.default_rng([sd,N,r,s]+list(pl))
      Ts={m:padded(pl,m,s,rng) for m in (r,r+1)}
      line=[]
      for cf in range(3):          # which factor plays C (the S^k side)
        perm=[u for u in range(3) if u!=cf]+[cf]
        for k in range(2,N+1):
          a=kminor_rank(np.transpose(Ts[r],perm),k,rng); b=kminor_rank(np.transpose(Ts[r+1],perm),k,rng)
          out.write(json.dumps(dict(N=N,small=sys.argv[2],place=''.join(map(str,pl)),r=r,s=s,seed=sd,Cfactor=cf,k=k,lo=a,hi=b))+'\n')
          line.append('C%d k%d %d/%d%s'%(cf,k,a,b,' ***' if b>a else ''))
      print('place %s s=%d seed=%d | '%(''.join(map(str,pl)),s,sd)+'  '.join(line),flush=True)
