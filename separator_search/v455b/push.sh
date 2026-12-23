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
# git runs in a separate worktree: a pull --rebase in the working copy replaces the log files while the workers have
# them open (their output then goes to deleted inodes -- it happened at 10:58Z, recovered from /proc/<pid>/fd)
W=/home/user/pushwt
cd $W && git fetch -q origin claude/project-thread-f3jfns && git reset -q --hard FETCH_HEAD
mkdir -p $W/separator_search/v455b/logs
cp -p /home/user/claude/separator_search/v455b/{STATUS.md,run.sh,st.sh,push.sh,spanlow.py,runner.log} $W/separator_search/v455b/ 2>/dev/null
cp -p /home/user/claude/separator_search/v455b/logs/* $W/separator_search/v455b/logs/
git add separator_search/v455b && git commit -q -m "v455b: logs + status $(date -u +%FT%TZ)

Co-Authored-By: Claude <noreply@anthropic.com>"
for i in 1 2 3 4; do git push -q origin HEAD:claude/project-thread-f3jfns && break; sleep 8; git pull -q --rebase origin claude/project-thread-f3jfns; done
git log --oneline -1
