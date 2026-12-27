import json
rows=json.load(open('/home/user/work/targets.json'))
sel=[x for x in rows if x[6]<=6000 and x[3]>=3]
sel.sort(key=lambda x:x[6]*x[3])
with open('/home/user/work/jobs2.txt','w') as f:
    for d,t,ntg,ns,tot,full,sz in sel:
        f.write('F%d_%s|4,5,5 9 8,9 --dir %d --fam B --aux 1 --exhaust 14 --nrand 300 --greedy 3 --only-mn "%s" --restrict-targets 1 --bmax 1000000\n'%(d,t.replace('|','-'),d,t))
print(len(sel))
