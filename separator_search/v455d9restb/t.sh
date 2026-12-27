#!/bin/bash
# t.sh [push] : one-line keep-alive tick
D=$(cd "$(dirname "$0")" && pwd)
sleep ${TICK:-575}; bash $D/launch.sh
[ "$1" = push ] && bash $D/sync.sh progress | tail -1
cd /home/user/run
echo "$(date -u +%H:%MZ) done $(cat logs/rest_w*.log | grep -c '^lam=') hits $(cat logs/rest_w*.log | grep -c SEPARATES) workers $(pgrep -f sweep_rest.py | wc -l) availGB $(free -g | awk 'NR==2{print $7}') oom $(dmesg 2>/dev/null | grep -ci 'killed process') err $(cat logs/*.err | grep -ci 'error\|Traceback')"
