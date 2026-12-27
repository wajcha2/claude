#!/bin/bash
# (re)start the 4 workers of v455d9resta: 455 d=9 V-stacks, even positions of v455d9rest_common/remaining.txt
# (ONLY file remaining_even.txt), cheapest first, shared claims.  Resumes from the live logs and from the '#partial'
# direction checkpoints of v455a/b/c.  Live logs are outside the git tree ($L); sync.sh copies them to logs/.
HERE=$(cd "$(dirname "$0")" && pwd)
L=${V455R_LIVE:-/home/user/run/logs}; mkdir -p "$L"
for f in "$HERE"/logs/d9V_w*; do [ -e "$f" ] && [ ! -e "$L/$(basename "$f")" ] && cp -p "$f" "$L/"; done
if [ -f /tmp/v455r.pids ]; then for g in $(cat /tmp/v455r.pids); do kill -- -$g 2>/dev/null; done; sleep 2; fi
rm -rf /tmp/claims_v455r; : > /tmp/v455r.pids
export OPENBLAS_NUM_THREADS=1 ONLYV=1 MAXTRYMULT=20 VSAT=1 POOLMULT=5 VLOCK_GB=${VLOCK_GB:-1} CLAIMDIR=/tmp/claims_v455r
export ONLY=$HERE/../v455d9rest_common/remaining_even.txt
RES=$(ls "$HERE"/../v455[abc]/logs/*d9*.log "$L"/d9V_w*.log 2>/dev/null | tr '\n' ':')
n=$(ls "$L"/d9V_w0_*.log 2>/dev/null | wc -l)
for w in 0 1 2 3; do
  RESUME=$RES setsid nohup python3 "$HERE/sweep_fast_v2.py" 4,5,5 9 8,9 5 $w 4 > "$L/d9V_w${w}_$((n+1)).log" 2>> "$L/d9V_w${w}.err" &
  echo $! >> /tmp/v455r.pids
  sleep 20      # stagger: the first worker claims the first component before the next one scans the list
done
