"""python3 summ.py [logdir]  -- summary of the w455d11a logs: per tier and mode the number of complete components, of
directions known only from '#partial' checkpoints (component later stopped by MAXFLOPS in another direction), any
rank difference between r=8 and r=9 (separations), and the deficient flattenings (rank below the bound at r=9)."""
import sys, glob, re, ast, os
from math import prod
ld = sys.argv[1] if len(sys.argv) > 1 else '/home/user/run/logs'
tab = {}
for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'w455_common', 'prom455_d11_table.txt')):
    m = re.match(r'(t\d)\s+(\d+) cost=(\S+) g=(\d+) dims=(\(.*?\)) dirs=(\S+) (.*)', l)
    tab[str(ast.literal_eval(m.group(7)))] = (m.group(1), int(m.group(2)), int(m.group(4)), ast.literal_eval(m.group(5)), [int(x) for x in m.group(6).split(',')])
full, part, seps, defi = {}, {}, [], []
for f in sorted(glob.glob(ld + '/*.log')):
    mode = 'V' if '_V_' in f else 'noV'
    for l in open(f):
        if l.startswith('lam=') and 'NOT CHECKED' not in l:
            lam = l[4:].split(' g=')[0]
            res = {m.group(1): (int(m.group(2)), int(m.group(3))) for m in re.finditer(r'\b([gHV][123]):(\d+)/(\d+)', l)}
            full.setdefault((mode, lam), {}).update(res)
        elif l.startswith('#partial '):
            lam = l[9:].split(' next=')[0]
            rs = ast.literal_eval(l.split(' res=')[1].split(' spans=')[0])
            res = {'%s%d' % (k[1][0], k[0] + 1): v for k, v in rs.items() if k[1][0] in 'gHV'}
            part.setdefault((mode, lam), {}).update(res)
for key in list(part):
    if key in full: del part[key]
def bound(k, g, dims):
    t = int(k[1]) - 1; n1 = dims[t]; n23 = prod(dims) // n1
    return {'g': min(n1, n23), 'H': min(n1, g * n23), 'V': min(g * n1, n23)}[k[0]]
for src, name in ((full, 'complete'), (part, 'partial')):
    cnt = {}
    for (mode, lam), res in src.items():
        tier, pos, g, dims, dirs = tab[lam]
        good = sum(1 for d in dirs if any(int(k[1]) == d for k in res))
        c = cnt.setdefault((tier, mode), [0, 0]); c[0] += 1; c[1] += (good == len(dirs))
        for k, (a, b) in res.items():
            if a != b: seps.append((lam, mode, k, a, b))
            bd = bound(k, g, dims)
            if int(k[1]) in dirs and b < bd: defi.append((b / bd, lam, mode, k, a, b, bd))
    for k in sorted(cnt): print('%-8s %s %-3s components %4d   (promising direction(s) covered: %d)' % (name, k[0], k[1], *cnt[k]))
print('rank differences r=8 vs r=9:', seps if seps else 'NONE')
defi.sort(reverse=True)
print('deficient flattenings in a promising direction (rank at r=9 below the bound): %d; closest to full:' % len(defi))
for x in defi[:12]: print('  %.4f %s %s %s %d/%d bound %d' % x)
