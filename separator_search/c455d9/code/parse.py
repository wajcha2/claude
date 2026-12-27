import re,glob,ast,sys,collections,json
files=glob.glob('/home/user/repo/isotypic_flattenings/hwv455_d9_*.log')+glob.glob('/home/user/repo/separator_search/v455*/logs/*.log')
rec={}
pat=re.compile(r'([HgV])(\d):(\d+)/(\d+)')
for f in files:
    for L in open(f):
        if not L.startswith('lam='): continue
        m=re.match(r'lam=(\(\(.*?\)\)) g=(\d+) dims=(\([^)]*\))',L)
        lam=ast.literal_eval(m.group(1)); g=int(m.group(2)); dims=ast.literal_eval(m.group(3))
        sp=re.search(r'span=([\d,]+)',L)
        spans=[int(x) for x in sp.group(1).split(',')] if sp else None
        for t,k,a,b in pat.findall(L):
            k=int(k)-1;a=int(a);b=int(b)
            oth=1
            for j in range(3):
                if j!=k: oth*=dims[j]
            nk=dims[k]
            if t=='g': rows,cols=nk,oth
            elif t=='H': rows,cols=nk,g*oth
            else: rows,cols=g*nk,oth
            if t!='g' and spans and spans[k]<g: continue
            rec[(lam,t,k)]=dict(lam=lam,g=g,dims=dims,t=t,k=k,r8=a,r9=b,rows=rows,cols=cols)
out=list(rec.values())
json.dump([dict(r,lam=[list(x) for x in r['lam']],dims=list(r['dims'])) for r in out],open('/home/user/work/lines.json','w'))
comps=set(r['lam'] for r in out)
print(len(out),'lines',len(comps),'components')
unequal=[r for r in out if r['r8']!=r['r9']]
print('unequal',len(unequal),unequal[:5])
defi=[r for r in out if r['r9']<min(r['rows'],r['cols'])]
print('deficient (both)',len(defi))
srcdef=[r for r in out if r['r9']<r['rows']]; tgtdef=[r for r in out if r['r9']<r['cols']]
print('source-side deficient',len(srcdef),'target-side (rank<cols)',len(tgtdef))
c=collections.Counter((r['t'],r['k']) for r in defi); print(c)
for r in sorted(defi,key=lambda r:-(min(r['rows'],r['cols'])-r['r9']))[:40]:
    print(r['lam'],r['g'],r['dims'],r['t'],r['k']+1,r['r8'],r['r9'],r['rows'],r['cols'])
