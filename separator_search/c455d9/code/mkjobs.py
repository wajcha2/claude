import json
G=json.load(open('/home/user/work/groups.json'))
newB=json.load(open('/home/user/work/newB.json'))
jobs=[]
for o in newB:
    size=min(o['ntg'],o['rows'])
    name='B%d_%s'%(o['dir'],o['tgt'].replace('|','-'))
    args='4,5,5 9 8,9 --dir %d --fam B --aux 1 --exhaust 14 --sources "%s" --only-mn "%s" --bmax 1000000'%(o['dir'],';'.join(o['srcs']),o['tgt'])
    jobs.append((size*len(o['srcs']),name,args))
for o in G:
    if o['fam']!='A': continue
    name='A%d_%s'%(o['dir'],o['src'])
    args='4,5,5 9 8,9 --dir %d --fam A --aux 1 --exhaust 14 --nrand 500 --greedy 4 --sources "%s" --only-lam "%s" --only-mn "%s" --restrict-targets 1'%(o['dir'],o['src'],o['src'],';'.join(o['tgts']))
    jobs.append((o['nsrc']*len(o['tgts'])*3,name,args))
jobs.sort()
with open('/home/user/work/jobs1.txt','w') as f:
    for c,n,a in jobs: f.write('%s|%s\n'%(n,a))
print(len(jobs))
