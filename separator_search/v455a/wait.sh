#!/bin/bash
# foreground wait used by the session (keeps the container alive): sleeps $1 seconds, relaunches dead runners, prints a summary
HERE=$(cd "$(dirname "$0")" && pwd); L=${V455A_LIVE:-/home/user/v455a_live}
sleep ${1:-570}
if ! pgrep -f "sweep_fast.py 4,5,5 9 8,9 5" > /dev/null && [ $(grep -ls "FOUND" "$L"/d9V_s*_maxinf_*.log 2>/dev/null | wc -l) -lt 4 ]; then echo RELAUNCH; echo "$(date -u) relaunch" >> "$L/watch.log"; bash "$HERE/launch.sh"; fi
echo "$(date -u +%H:%M) workers=$(pgrep -fc 'sweep_fast.py 4,5,5 9 8,9 5') done=$(cat "$L"/d9V_s*_max*.log | grep -c '^lam') mem=$(free -g | awk 'NR==2{print $3}')G"
for k in 0 3 6 9; do echo "s$k $(ls "$L"/d9V_s${k}_max*.log | tail -1 | sed 's/.*_max//') $(cat "$L"/d9V_s${k}_max*.log | grep -c '^lam')"; done | tr '\n' ';'; echo
grep -h "SEPARATES" "$L"/*.log | cut -c1-300
cat "$L"/*.err | grep -v "^# blocks\|^# memory" | tail -3
dmesg 2>/dev/null | grep -i "killed process" | tail -2
