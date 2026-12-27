#!/bin/bash
# tick.sh : foreground keep-alive: wait, relaunch dead workers, short status
D=$(cd "$(dirname "$0")" && pwd)
sleep ${TICK:-570}; bash $D/launch.sh
cd /home/user/run; date -u +%H:%MZ; free -g | sed -n 2p | awk '{print "mem used/avail GB", $3, $7}'
echo "done: $(cat logs/rest_w*.log | grep -c '^lam=')  hits: $(cat logs/rest_w*.log | grep -c SEPARATES)  spanlow: $(python3 $D/report.py | sed -n 2p)"
tail -qn 1 logs/rest_w*_p*.log | cut -c1-230 | tail -n 8; dmesg 2>/dev/null | grep -ci "killed process"
