#!/bin/bash
# refresh the Progress section of STATUS.md from the logs, commit only this directory, pull --rebase, push
cd /home/user/claude/separator_search/v455b
python3 - <<'P'
import glob, re, time
lines = {}
for f in sorted(glob.glob('logs/*.log')):
    for l in open(f):
        if l.startswith('lam='):
            lines[l.split(' g=')[0]] = l
tot = len(lines); hits = [l for l in lines.values() if 'SEPARATES' in l]
low = []; nons = []; secs = 0.0
for l in lines.values():
    g = int(re.search(r' g=(\d+) ', l).group(1)); sp = re.search(r'span=([\d,]+)', l)
    if sp and any(int(x) < g for x in sp.group(1).split(',')): low.append(l)
    m = re.search(r'\(([\d.]+)s\)', l); secs += float(m.group(1)) if m else 0
    dims = eval(re.search(r'dims=(\(.*?\))  ', l).group(1))
    for t in range(3):
        v = re.search(r'V%d:(\d+)/(\d+)' % (t + 1), l)
        if v and int(v.group(1)) < min(g * dims[t], dims[(t + 1) % 3] * dims[(t + 2) % 3]):
            nons.append((l.split(' g=')[0][4:], g, dims, t + 1, int(v.group(1)), int(v.group(2)),
                         min(g * dims[t], dims[(t + 1) % 3] * dims[(t + 2) % 3])))
s = open('STATUS.md').read().split('## Progress')[0]
s += '## Progress\n%s: %d of 765 components done (slices 1,4,7,10; stage sizes: MAXDIM 400: 113, 1000: 371, 3000 = all: 765), ' \
     'sum of component times %.1f h.\nHits: %d. Lines with span < g: %d.\n' % (time.strftime('%Y-%m-%dT%H:%MZ', time.gmtime()), tot, secs / 3600, len(hits), len(low))
for l in hits: s += '    ' + l
s += '\nDirections NOT closed by saturation (rank on the rank-8 tensor below the bound min(g n1, n23); both ranks computed):\n'
s += '    lam, g, dims, direction, rank r=8 / rank r=9, bound\n'
for x in sorted(nons, key=lambda x: (x[5] - x[4], x[6] - x[4]), reverse=True):
    s += '    %s g=%d dims=%s V%d %d/%d bound %d\n' % x
open('STATUS.md', 'w').write(s)
P
cd /home/user/claude && git add separator_search/v455b && git commit -q -m "v455b: logs + status $(date -u +%FT%TZ)

Co-Authored-By: Claude <noreply@anthropic.com>"
for i in 1 2 3 4; do git pull -q --rebase origin claude/project-thread-f3jfns && git push -q origin claude/project-thread-f3jfns && break; sleep 8; done
git log --oneline -1; git status -sb | head -2
