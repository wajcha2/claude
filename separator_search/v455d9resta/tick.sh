#!/bin/bash
# foreground wait (keeps the session turn open), then a one-screen summary.  usage: tick.sh [seconds]
sleep ${1:-540}; L=${V455R_LIVE:-/home/user/run/logs}
echo "$(date -u +%FT%TZ) workers=$(pgrep -fc sweep_fast_v2.py) done=$(cat $L/d9V_w*.log | grep -c '^lam=') hits=$(cat $L/d9V_w*.log | grep -c SEPARATES) $(free -g | awk 'NR==2{print "memfree="$7"G"}')"
cat $L/d9V_w*.log | grep '^lam=' | awk '{n++} END{}'; for w in 0 1 2 3; do grep '^lam=' $L/d9V_w${w}_*.log | tail -1 | sed 's/^[^:]*://' | cut -c1-200; done
tail -q -n 2 $L/d9V_w*.err 2>/dev/null | grep -v "^# blocks" | cut -c1-200
dmesg 2>/dev/null | grep -i "killed process" | tail -2
