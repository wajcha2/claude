#!/bin/bash
cd ${V10DIR:-/home/user/run/v455d10b}
echo "$(date -u +%FT%TZ) workers=$(pgrep -fc 'sweep_v10.py 4,5,5 10') mem_used=$(free -m | awk 'NR==2{print $3}')MB oom=$(dmesg 2>/dev/null | grep -ic 'killed process')"
for k in 1 4 7 10; do
  L=$(ls -t logs/V455_d10_s${k}_*.log 2>/dev/null | head -1)
  echo "s$k: $(cat logs/V455_d10_s${k}_*.log 2>/dev/null | grep '^lam=' | sort -u | wc -l) done, $(basename $L) $(head -3 $L | grep -o '[0-9]* components'), last: $(grep '^lam=' $L | tail -1 | sed 's/  V1.*cost/ cost/' | cut -c1-110)"
done
echo "hits: $(cat logs/*.log | grep -c SEPARATES)  nonsat-unequal: $(cat logs/*.log | grep '^lam=' | grep -c SEPARATES)"
tail -2 runner.log
