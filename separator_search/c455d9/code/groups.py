import json,collections
L=json.load(open('/home/user/work/lines.json'))
L=[r for r in L if sum(r['lam'][0])==9]
def s(l): return ''.join(map(str,l)) if max(l)<10 else '.'.join(map(str,l))
B=collections.defaultdict(dict); A=collections.defaultdict(dict)
info={}
for r in L:
    lam=[tuple(x) for x in r['lam']]; k=r['k']; g=r['g']; dims=r['dims']
    if k==0: d,src,tgt,nsrc,ntg=0,lam[0],(lam[1],lam[2]),dims[0],dims[1]*dims[2]
    elif k==1: d,src,tgt,nsrc,ntg=1,lam[1],(lam[0],lam[2]),dims[1],dims[0]*dims[2]
    else: d,src,tgt,nsrc,ntg=1,lam[2],(lam[0],lam[1]),dims[2],dims[0]*dims[1]
    defi = r['r9']<min(r['rows'],r['cols'])
    key=(d,tgt)
    if r['t'] in 'gV' and defi:
        B[key].setdefault(src,[]).append((r['t'],r['r8'],r['rows'],r['cols'],g,nsrc,ntg))
    if r['t'] in 'gH' and defi:
        A[(d,src)].setdefault(tgt,[]).append((r['t'],r['r8'],r['rows'],r['cols'],g,nsrc,ntg))
Bg={k:v for k,v in B.items() if len(v)>=2}
Ag={k:v for k,v in A.items() if len(v)>=2}
print('B groups',len(Bg),'A groups',len(Ag))
out=[]
for (d,tgt),v in Bg.items():
    ntg=list(v.values())[0][0][6]
    rows=sum(max(x[4] for x in e)*e[0][5] for e in v.values())
    sumrk=sum(max(x[1] for x in e) for e in v.values())
    out.append(dict(fam='B',dir=d,tgt=s(tgt[0])+'|'+s(tgt[1]),srcs=[s(x) for x in v],ntg=ntg,rows=rows,sumrk=sumrk,detail={s(x):e for x,e in v.items()}))
for (d,src),v in Ag.items():
    nsrc=list(v.values())[0][0][5]
    sumrk=sum(max(x[1] for x in e) for e in v.values())
    out.append(dict(fam='A',dir=d,src=s(src),tgts=[s(t[0])+'|'+s(t[1]) for t in v],nsrc=nsrc,sumrk=sumrk,detail={s(t[0])+'|'+s(t[1]):e for t,e in v.items()}))
json.dump(out,open('/home/user/work/groups.json','w'),indent=0)
for o in sorted([o for o in out if o['fam']=='B'],key=lambda o:o['rows']):
    print('B dir',o['dir'],o['tgt'],'ntg',o['ntg'],'rows',o['rows'],'sumrk',o['sumrk'],o['detail'])
for o in sorted([o for o in out if o['fam']=='A'],key=lambda o:o['nsrc']):
    print('A dir',o['dir'],o['src'],'nsrc',o['nsrc'],'ntgts',len(o['tgts']),'sumrk',o['sumrk'],o['detail'])
