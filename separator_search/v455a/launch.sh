#!/bin/bash
# (re)start the four slice runners of v455a (k = 0, 3, 6, 9).  Running ones (process groups in /tmp/v455a.pids) are
# killed first; in-flight components resume from their '#partial' direction checkpoints in logs/.
HERE=$(cd "$(dirname "$0")" && pwd)
if [ -f /tmp/v455a.pids ]; then for g in $(cat /tmp/v455a.pids); do kill -- -$g 2>/dev/null; done; sleep 2; fi
rm -rf /tmp/claims_v455a; : > /tmp/v455a.pids
for k in 0 3 6 9; do setsid nohup bash "$HERE/run_slice.sh" $k > /dev/null 2>&1 & echo $! >> /tmp/v455a.pids; done
