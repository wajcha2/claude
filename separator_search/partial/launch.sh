#!/bin/bash
# (re)launch: drop claims of components without a result line, start 2 workers (live logs in $RUN, see run.sh)
RUN=${RUN:-/home/user/partial_run}
cd /home/user/partial/separator_search/partial
RUN=$RUN python3 - <<'PY'
import glob, os
RUN = os.environ['RUN']
for cd in glob.glob(RUN + '/claims/*'):
    st = os.path.basename(cd)
    done, claimed = set(), {}
    for lf in glob.glob(RUN + '/logs/%s_w*.log' % st):
        for l in open(lf):
            if l.startswith('lam='): done.add(l.split(' g=')[0][4:])
            elif l.startswith('#claim '):
                _, li, lam = l.rstrip('\n').split(' ', 2); claimed[li] = lam
    for f in os.listdir(cd):
        if f.startswith('.'): continue
        if claimed.get(f) not in done:
            os.remove(os.path.join(cd, f)); print('unclaimed', st, f, claimed.get(f))
PY
for w in 0 1; do RUN=$RUN setsid nohup bash run.sh $w > /dev/null 2>&1 & done
