import json
cov=json.load(open('/home/user/work/covered.json'))
G=json.load(open('/home/user/work/groups.json'))
new=[];old=[]
for o in G:
    if o['fam']!='B': continue
    key='%d %s'%(o['dir'],o['tgt'])
    s=set(o['srcs'])
    done=any(a==1 and s<=set(m) for a,m,f in cov.get(key,[]))
    (old if done else new).append(o)
print('B groups covered',len(old),'new',len(new))
json.dump(new,open('/home/user/work/newB.json','w'))
for o in sorted(new,key=lambda o:o['rows']): print(o['dir'],o['tgt'],o['ntg'],o['rows'],o['srcs'])
