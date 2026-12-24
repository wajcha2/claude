#!/bin/bash
# waitrun.sh [secs=540]: wait until all sweep workers have exited or secs passed, then print the status
T=${1:-540}; t0=$(date +%s)
while [ $(pgrep -f 'sweep_fast.py 4,5,5' | wc -l) -gt 0 ] && [ $(( $(date +%s) - t0 )) -lt $T ]; do sleep 10; done
$(dirname $0)/stat.sh
