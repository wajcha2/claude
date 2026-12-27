# writes the Progress section of STATUS.md from the logs
import glob, re, time, os
os.chdir(os.environ.get('V10DIR', '/home/user/run/v455d10b'))
lines = {}
for f in sorted(glob.glob('logs/*.log')):
    for l in open(f):
        if l.startswith('lam='): lines[l.split(' g=')[0]] = l
hits = [l for l in lines.values() if 'SEPARATES' in l]; low = []; nons = []; secs = 0.0; nd = 0; nsat = 0
st = {400: 0, 1000: 0, 3000: 0}
for l in lines.values():
    g = int(re.search(r' g=(\d+) ', l).group(1)); sp = re.search(r'span=([\d,]+)', l)
    if sp and any(int(x) < g for x in sp.group(1).split(',')): low.append(l)
    m = re.search(r'\(([\d.]+)s\)', l); secs += float(m.group(1)) if m else 0
    dims = eval(re.search(r'dims=(\(.*?\))  ', l).group(1))
    st[400 if max(dims) <= 400 else 1000 if max(dims) <= 1000 else 3000] += 1
    for t in range(3):
        v = re.search(r'V%d:(\d+)/(\d+)' % (t + 1), l)
        if not v: continue
        nd += 1; b = min(g * dims[t], dims[(t + 1) % 3] * dims[(t + 2) % 3])
        if int(v.group(1)) < b: nons.append((l.split(' g=')[0][4:], g, dims, t + 1, int(v.group(1)), int(v.group(2)), b))
        else: nsat += 1
s = open('STATUS.md').read().split('## Progress')[0]
s += '## Progress\n%s: %d components done (max dim <= 400: %d, <= 1000: %d, <= 3000: %d), %d directions (%d saturated, %d rank-deficient), ' \
     'sum of component times %.1f h.\nHits: %d. Lines with span < g: %d.\n' % (time.strftime('%Y-%m-%dT%H:%MZ', time.gmtime()), len(lines), st[400], st[1000], st[3000], nd, nsat, len(nons), secs / 3600, len(hits), len(low))
for l in hits + low: s += '    ' + l
s += '\nDirections NOT closed by saturation (rank-8 rank below the bound min(g n1, n23); both ranks computed):\n    lam, g, dims, direction, rank r=8 / rank r=9, bound\n'
for x in sorted(nons, key=lambda x: (x[5] - x[4], x[6] - x[4]), reverse=True):
    s += '    %s g=%d dims=%s V%d %d/%d bound %d\n' % x
open('STATUS.md', 'w').write(s)
print(s.split('## Progress')[1][:400])
