#!/bin/bash
# tick.sh [push] : wait ~9.5 min, relaunch missing workers, print a short status (foreground keep-alive of the session)
D=$(cd "$(dirname "$0")" && pwd); cd $D
sleep ${TICK:-570}; ./launch.sh
[ "$1" = push ] && ./checkin.sh > /dev/null 2>&1
cp -u /home/user/v455d10c_run/logs/* logs/ 2>/dev/null
date -u +%H:%M; uptime | sed 's/.*up/up/'; pgrep -f sweep_fast_stream | wc -l; free -g | sed -n 2p | awk '{print "mem used/avail GB", $3, $7}'
ls /home/user/v455d10c_run/logs/*.log | sed 's/.*_s//' | tr '\n' ' '; echo
python3 report.py 2>/dev/null | head -3 | cut -c1-300
