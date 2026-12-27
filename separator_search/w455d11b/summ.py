"""python3 summ.py  (in the run dir, or any dir with logs/): per pass: checked, above cap, cpu hours, unequal rank pairs"""
import glob, re
for tag in ('t1_noV', 't1_V', 't2_noV', 't2_V'):
    done, nc = {}, {}
    for f in sorted(glob.glob('logs/%s_*.log' % tag)):
        for l in open(f):
            if l.startswith('lam='):
                (nc if 'NOT CHECKED' in l else done)[l.split(' g=')[0]] = l
    for k in done:
        nc.pop(k, None)
    if not done and not nc:
        continue
    tot = sum(float(re.search(r'\(([0-9.]+)s\)', l).group(1)) for l in done.values())
    neq = [l for l in done.values() if any(m.group(1) != m.group(2) for m in re.finditer(r'[gHV]\d:(\d+)/(\d+)', l))]
    print(tag, 'checked', len(done), 'above cap', len(nc), 'cpu-h %.1f' % (tot / 3600), 'unequal', len(neq))
    for l in neq:
        print('   ', l.strip())
