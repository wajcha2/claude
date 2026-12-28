#!/bin/bash
# (re)start the 4 workers of v455d9resta: 455 d=9 V-stacks, even positions of v455d9rest_common/remaining.txt,
# tiers by multiplicity (tier_g*.txt), shared claims.  Resumes from the live logs and from the '#partial' direction
# checkpoints (also those of v455a/b/c).  Live logs are outside the git tree ($L); sync.sh copies them to logs/.
HERE=$(cd "$(dirname "$0")" && pwd)
L=${V455R_LIVE:-/home/user/run/logs}; mkdir -p "$L"
for f in "$HERE"/logs/d9V_w*; do [ -e "$f" ] && [ ! -e "$L/$(basename "$f")" ] && cp -p "$f" "$L/"; done
if [ -f /tmp/v455r.pids ]; then for g in $(cat /tmp/v455r.pids); do kill -- -$g 2>/dev/null; done; sleep 2; fi
rm -rf /tmp/claims_v455r; : > /tmp/v455r.pids
n=$(( $(ls "$L"/d9V_w0_*.log 2>/dev/null | wc -l) + 1 ))
for w in 0 1 2 3; do
  setsid nohup bash "$HERE/worker.sh" $w $n > /dev/null 2>&1 &
  echo $! >> /tmp/v455r.pids
  sleep 20      # stagger so that claims are taken before the next worker scans the list
done
