"""Collect deficient flattenings from the w455d11a/b sweep logs (455 d=11). Output TSV: dir mode lam g dims r8 r9 bound cost"""
import glob, re, ast, sys
from math import prod
tab = {}
for l in open('w455_common/prom455_d11_table.txt'):
    m = re.match(r'(t\d)\s+(\d+) cost=(\S+) g=(\d+) dims=(\(.*?\)) dirs=(\S+) (.*)', l)
    tab[ast.literal_eval(m.group(7))] = float(m.group(3))
res = {}
for f in sorted(glob.glob('w455d11a/logs/*.log') + glob.glob('w455d11b/logs/*.log')):
    for l in open(f):
        if l.startswith('lam=') and 'NOT CHECKED' not in l:
            lam = ast.literal_eval(l[4:].split(' g=')[0]); g = int(l.split(' g=')[1].split()[0])
            dims = ast.literal_eval(re.search(r'dims=(\([^)]*\))', l).group(1)); t = re.search(r'\(([\d.]+)s\)', l)
            for m in re.finditer(r'\b([gHV])([123]):(\d+)/(\d+)', l):
                res[(lam, m.group(1), int(m.group(2)))] = (g, dims, int(m.group(3)), int(m.group(4)), float(t.group(1)) if t else -1)
        elif l.startswith('#partial '):
            lam = ast.literal_eval(l[9:].split(' next=')[0])
            rs = ast.literal_eval(l.split(' res=')[1].split(' spans=')[0])
            for k, v in rs.items():
                kk = (lam, {'gen': 'g', 'Hstack': 'H'}.get(k[1], k[1][0]), k[0] + 1)
                if kk not in res: res[kk] = (None, None, v[0], v[1], -1)
n = 0
for (lam, m, k), (g, dims, a, b, t) in sorted(res.items()):
    if dims is None: continue
    n1 = dims[k - 1]; n23 = prod(dims) // n1
    bd = {'g': min(n1, n23), 'H': min(n1, g * n23), 'V': min(g * n1, n23)}[m]
    if b < bd:
        n += 1
        print('%d\t%s\t%s\t%d\t%s\t%d\t%d\t%d\t%s\t%.0f' % (k - 1, m, '|'.join(''.join(map(str, x)) if max(x) < 10 else '.'.join(map(str, x)) for x in lam), g, dims, a, b, bd, tab.get(lam, -1), t))
print('#', n, 'deficient of', len(res), file=sys.stderr)
