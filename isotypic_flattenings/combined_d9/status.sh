#!/bin/bash
# status.sh -- one-shot status of the degree-9 jobs (used at each check-in; 2026-12-03).
# Usage: ./status.sh [job ...]   (default job list below; famB counts per job, running jobs' last log lines,
# recent checkpoints with progress).
cd "$(dirname "$0")" || exit 1
JOBS=${*:-"d9_455_dir0_B_p5_mid3_all d9_455_dir1_B_p5_mid3 d9_455_dir0_B_p5_mid4_all d9_555_B_p5_mid2_all d9_455_dir1_B_p5_mid2_all"}
uptime
pgrep -f '^python3 -u d9_jobs.py' >/dev/null && echo runner-ok || echo RUNNER-NOT-RUNNING
pgrep -f memlog.sh >/dev/null && echo memlog-ok || echo MEMLOG-NOT-RUNNING
grep used_MB logs/jobs/mem.log | tail -n 1
echo "peak used_MB (last 50 samples): $(grep used_MB logs/jobs/mem.log | tail -n 50 | sed 's/.*used_MB=\([0-9]*\).*/\1/' | sort -n | tail -1)"
echo "OOM kills (dmesg): $(dmesg 2>/dev/null | grep -c 'Killed process')"
echo "SEPARATES in: $(grep -l SEPARATES logs/jobs/*.log 2>/dev/null | tr '\n' ' ')"
echo "disk avail: $(df -BG --output=avail / | tail -1)"
for j in $JOBS; do echo "famB $j $(cat logs/jobs/${j}_part*.log 2>/dev/null | grep '^famB' | grep -c 'members=')"; done
sed 's/done: .*; memory/... memory/' logs/jobs/runner.status | cut -c1-300
ps -eo pid,etime,time,pcpu,rss,args --sort=-pcpu | grep comb_search | grep -v grep | while read -r pid et t c rss rest; do
  echo "$pid $et $t $c% rss=$((rss/1024))MB $(echo "$rest" | grep -o -- '--dir [01]\|^.*comb_search.py [0-9,]*' | sed 's/.*comb_search.py //' | tr '\n' ' ') $(echo "$rest" | grep -o -- '--maxsub [0-9]\|--bmin [0-9]*' | tr '\n' ' ')"
done
for j in $JOBS; do
  f=$(ls -t logs/jobs/${j}_part*.log 2>/dev/null | head -1); [ -n "$f" ] || continue
  echo "== $(basename "$f") ($(stat -c %y "$f" | cut -c6-16))"; tail -n 2 "$f" | cut -c1-170
done
python3 - <<'PY'
import pickle, glob, os, time
now = time.time()
for f in sorted(glob.glob('live/cache/*/ckpt_lattice/enum_B_*.pkl') + glob.glob('live/cache/*/ckpt_lattice/dims_B_*.pkl'), key=os.path.getmtime):
    m = os.path.getmtime(f)
    if now - m > 3 * 3600: continue
    try:
        d = pickle.load(open(f, 'rb'))
        info = ('tested %s done %d' % (d['tested'], len(d['done']))) if os.path.basename(f).startswith('enum') else ('dims %d' % len(d))
    except Exception as e:
        info = 'unreadable (%s)' % e
    print('%s %s/%s %s' % (time.strftime('%H:%M', time.gmtime(m)), f.split('/')[2][:28], os.path.basename(f), info))
PY
