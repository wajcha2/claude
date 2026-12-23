#!/bin/bash
# keep-alive: every 5 min relaunch the slice runners if none is alive and work remains; ends after ~110 min
HERE=$(cd "$(dirname "$0")" && pwd)
for i in $(seq 22); do
  sleep 300
  if ! pgrep -f "sweep_fast.py 4,5,5 9 8,9 5" > /dev/null; then
    if [ $(grep -ls "FOUND" "$HERE"/logs/d9V_s*_maxinf_*.log 2>/dev/null | wc -l) -lt 4 ]; then echo "$(date -u) relaunch" >> "$HERE/logs/watch.log"; bash "$HERE/launch.sh"; fi
  fi
done
