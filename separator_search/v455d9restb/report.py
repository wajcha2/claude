"""report.py : summary of the v455d9restb logs (live dir /home/user/run/logs if present, else logs/)."""
import glob, os, re
d = '/home/user/run/logs' if os.path.isdir('/home/user/run/logs') else os.path.join(os.path.dirname(os.path.abspath(__file__)), 'logs')
rows = {}
for f in sorted(glob.glob(d + '/rest_w*.log')):
    for l in open(f):
        if l.startswith('lam=') and 'NOT CHECKED' not in l:
            rows[l.split(' g=')[0]] = l.strip()
hits = [l for l in rows.values() if 'SEPARATES' in l]
low, unsat, secs = [], [], 0.0
for l in rows.values():
    g = int(re.search(r' g=(\d+)', l).group(1)); sp = [int(x) for x in re.search(r'span=([\d,]+)', l).group(1).split(',')]
    secs += float(re.search(r'\(([\d.]+)s\)', l).group(1))
    if min(sp) < g: low.append(l)
    for k, a, b in re.findall(r'V(\d):(\d+)/(\d+)', l):
        if not re.search(r'x%s:' % k, l): unsat.append((int(b) - int(a), 'V%s:%s/%s' % (k, a, b), l.split('  ')[0]))
print('components done %d, core-h %.1f, HITS %d' % (len(rows), secs / 3600, len(hits)))
print(len(low))
for h in hits: print('HIT', h)
print('unsaturated directions (equal ranks unless listed as HIT): %d' % len(unsat))
for u in sorted(unsat, reverse=True)[:60]: print('  ', u[1], u[2])
