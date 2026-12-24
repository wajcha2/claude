import json,re,glob,sys
for f in sorted(glob.glob('/home/user/kzrun/w*.log')+glob.glob('/home/user/kzrun/p1_*.log')+glob.glob('/home/user/kzrun/p2_*.log')):
    L=open(f).read().splitlines(); n=0; nf=[]; var=[]
    for l in L:
        m=re.search(r' (\d+)x(\d+) ranks (\{.*?\})',l)
        if not m: continue
        n+=1; full=min(int(m.group(1)),int(m.group(2))); r=json.loads(m.group(3))
        if r.get('9',full)<full: nf.append(l)
        if len(set(v for k,v in r.items()))>1: var.append(l)
    print(f.split('/')[-1], 'END', sum(l.startswith('#END') for l in L), 'flats', n, 'nonfull9', len(nf), 'last:', [l[:90] for l in L if l.startswith('#COMP')][-1:])
    for l in nf:
        if 'sep' in l or 'SEPAR' in l or '***' in l: print('   HIT?', l)
    for l in var: print('   VAR', l[l.index('|')+1:])
    if '-v' in sys.argv:
        for l in nf: print('   ', l[l.index('|')+1:])
