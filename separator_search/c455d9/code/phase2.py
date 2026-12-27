import json,collections
L=json.load(open('/home/user/work/lines.json'))
L=[r for r in L if sum(r['lam'][0])==9]
def s(l): return ''.join(map(str,l))
T=collections.defaultdict(dict)
for r in L:
    lam=[tuple(x) for x in r['lam']]; k=r['k']; g=r['g']; dims=r['dims']
    if k==0: d,src,tgt,nsrc,ntg=0,lam[0],(lam[1],lam[2]),dims[0],dims[1]*dims[2]
    elif k==1: d,src,tgt,nsrc,ntg=1,lam[1],(lam[0],lam[2]),dims[1],dims[0]*dims[2]
    else: d,src,tgt,nsrc,ntg=1,lam[2],(lam[0],lam[1]),dims[2],dims[0]*dims[1]
    e=T[(d,tgt)].setdefault(src,dict(g=g,n=nsrc,ntg=ntg,V=None,gN=None))
    if r['t']=='V': e['V']=r['r9']
    if r['t']=='g': e['gN']=r['r9']
rows=[]
for (d,tgt),v in T.items():
    ntg=list(v.values())[0]['ntg']
    tot=sum(e['g']*e['n'] for e in v.values())
    full=sum((e['V'] if e['V'] is not None else (e['gN'] if e['g']==1 else e['g']*e['n'])) for e in v.values())
    rows.append((d,s(tgt[0])+'|'+s(tgt[1]),ntg,len(v),tot,full,min(ntg,tot)))
json.dump(rows,open('/home/user/work/targets.json','w'))
sel=[x for x in rows if x[6]<=6000 and x[3]>=3]
print(len(rows),'targets;', len(sel),'with min(ntg,rows)<=6000 and >=3 sources')
sel.sort(key=lambda x:x[6]*x[3])
print(sum(1 for x in sel if x[5]>=x[2]),'with summed ranks >= ntg')
for x in sel[:20]: print(x)
