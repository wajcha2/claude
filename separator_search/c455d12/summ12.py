"""summary of c455d12 logs: per lattice, max single dim vs dim of the full sum at r=8/9; any unequal pair."""
import re, glob, sys
n = 0
for f in sorted(glob.glob('/home/user/c12/logs/[AB]_*.log')):
    for l in open(f):
        if 'SEPARATES' in l: print('HIT', l.strip())
        if not l.startswith('fam'): continue
        n += 1
        head = l.split(' members')[0]; sing = l.split('singles: ')[1].split('  named')[0]; named = l.split('named: ')[1]
        sv = [tuple(map(int, x.split(':')[-1].split('/'))) for x in sing.split()]
        nv = re.findall(r'(all(?::1)?):(\d+)/(\d+)', named)
        mx = max(v[1] for v in sv)
        allv = max([int(b) for _, a, b in nv] or [0])
        unequal = [x for x in sv if x[0] != x[1]] + [x for x in nv if x[1] != x[2]]
        print('%-45s max single %6d  all %6s  maxdrop %s %s' % (head, mx, allv or '-', re.search(r'maxdrop=(\d+)', l).group(1), 'UNEQUAL' if unequal else ''))
print(n, 'lattices')
