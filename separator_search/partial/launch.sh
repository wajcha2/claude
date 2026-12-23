#!/bin/bash
# (re)launch: drop claims of components without a result line, start 2 workers
cd /home/user/partial/separator_search/partial
python3 - <<'PY'
import glob, os, re
for cd in glob.glob('claims/*'):
    st = os.path.basename(cd)
    done = set()
    for lf in glob.glob('logs/%s_w*.log' % st):
        for l in open(lf):
            if l.startswith('lam='): done.add(l.split(' g=')[0][4:])
    claimed = {}
    for lf in glob.glob('logs/%s_w*.log' % st):
        for l in open(lf):
            if l.startswith('#claim '):
                _, li, lam = l.rstrip('\n').split(' ', 2); claimed[li] = lam
    for f in os.listdir(cd):
        if f.startswith('.'): continue
        if claimed.get(f) not in done:
            os.remove(os.path.join(cd, f)); print('unclaimed', st, f, claimed.get(f))
PY
for w in 0 1; do setsid nohup bash run.sh $w > /dev/null 2>&1 & done
