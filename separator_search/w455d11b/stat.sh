#!/bin/bash
# stat.sh: one-screen status of the run directory
RUN=${RUN:-/home/user/run}; cd $RUN
for tag in t1_noV t1_V t2_noV t2_V; do
  ls logs/${tag}_*.log >/dev/null 2>&1 || continue
  echo "$tag: checked $(cat logs/${tag}_*.log | grep '^lam=' | grep -v 'NOT CHECKED' | sed 's/ g=.*//' | sort -u | wc -l), over cap $(cat logs/${tag}_*.log | grep 'NOT CHECKED (MAXFLOPS' | sed 's/ g=.*//' | sort -u | wc -l), hits $(cat logs/${tag}_*.log | grep -c 'SEPARATES')"
done
grep -h 'SEPARATES' logs/*.log | head
echo "workers alive: $(pgrep -f sweep_fast.py | wc -l); mem: $(free -g | awk 'NR==2{print $3"/"$2" GB"}'); finished logs: $(grep -l 'FOUND:' logs/*.log 2>/dev/null | wc -l)/$(ls logs/*.log | wc -l)"
