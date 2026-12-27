import glob,re,json,collections
cov=collections.defaultdict(list)
for f in sorted(glob.glob('/mnt/project-files/deg9_combined/jobs/*455*_part*.log')):
    d=None
    for L in open(f):
        m=re.search(r'dir=(\d)',L) if L.startswith('# comb_search') else None
        if m: d=int(m.group(1))
        if L.startswith('famB') and 'SKIPPED' not in L and 'members=' in L:
            mn=re.search(r'mn=(\S+)',L).group(1)
            aux=re.search(r'aux=(\d)',L.split('members=')[0]); aux=int(aux.group(1)) if aux else 1
            sing=L.split('singles:')[1].split('named:')[0].split()
            mem=set(s.split(':')[0] for s in sing)
            cov['%d %s'%(d,mn)].append((aux,sorted(mem),f.split('/')[-1]))
json.dump(cov,open('/home/user/work/covered.json','w'))
print(len(cov))
