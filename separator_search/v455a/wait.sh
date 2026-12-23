#!/bin/bash
# foreground wait used by the session (keeps the container alive): sleeps $1 seconds, relaunches dead runners, prints a summary
HERE=$(cd "$(dirname "$0")" && pwd)
sleep ${1:-570}
if ! pgrep -f "sweep_fast.py 4,5,5 9 8,9 5" > /dev/null && [ $(grep -ls "FOUND" "$HERE"/logs/d9V_s*_maxinf_*.log 2>/dev/null | wc -l) -lt 4 ]; then echo RELAUNCH; echo "$(date -u) relaunch" >> "$HERE/logs/watch.log"; bash "$HERE/launch.sh"; fi
echo "$(date -u +%H:%M) workers=$(pgrep -fc 'sweep_fast.py 4,5,5 9 8,9 5') done=$(cat "$HERE"/logs/d9V_s*_max*.log | grep -c '^lam') mem=$(free -g | awk 'NR==2{print $3}')G"
for k in 0 3 6 9; do echo "s$k $(ls "$HERE"/logs/d9V_s${k}_max*.log | tail -1 | sed 's/.*_max//') $(cat "$HERE"/logs/d9V_s${k}_max*.log | grep -c '^lam')"; done | tr '\n' ';'; echo
grep -h "SEPARATES" "$HERE"/logs/*.log | cut -c1-300
cat "$HERE"/logs/*.err | grep -v "^# blocks\|^# memory" | tail -3
dmesg 2>/dev/null | grep -i "killed process" | tail -2
