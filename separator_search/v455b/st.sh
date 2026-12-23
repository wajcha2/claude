#!/bin/bash
# status of the v455b run: workers, finished components per slice/stage, hits, span<g lines, memory
cd /home/user/claude/separator_search/v455b
echo "$(date -u +%FT%TZ) workers=$(pgrep -fc 'sweep_fast.py 4,5,5 9 8,9 5') mem_used=$(free -m | awk 'NR==2{print $3}')MB oom=$(dmesg 2>/dev/null | grep -ic 'killed process')"
for k in 1 4 7 10; do
  echo "s$k: $(cat logs/V455_d9_s${k}_*.log | grep '^lam=' | sort -u | wc -l) done, stage $(ls -t logs/V455_d9_s${k}_*.log | head -1 | sed 's/.*_m\(.*\)_p.*/\1/'), last: $(cat $(ls -t logs/V455_d9_s${k}_*.log | head -1) | grep '^lam=' | tail -1 | sed 's/  V1.*cost/ cost/' | cut -c1-120)"
done
echo "hits: $(cat logs/*.log | grep -c SEPARATES)   spanlow: $(python3 spanlow.py | wc -l)"
tail -2 runner.log
