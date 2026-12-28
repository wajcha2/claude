#!/bin/bash
# one worker: tiers by multiplicity g <= 3, 6, 9, all (the cost proxy underrates large g: g <= 3 ~100 s, g >= 12 ~1 h
# per component).  usage: worker.sh <w> <part>   (started by launch.sh)
w=$1; n=$2; HERE=$(cd "$(dirname "$0")" && pwd); L=${V455R_LIVE:-/home/user/run/logs}
export OPENBLAS_NUM_THREADS=1 ONLYV=1 MAXTRYMULT=20 VSAT=1 POOLMULT=5 VLOCK_GB=${VLOCK_GB:-1}
for G in 3 6 9 99; do
  RES=$(ls "$HERE"/../v455[abc]/logs/*d9*.log "$L"/d9V_w*.log 2>/dev/null | tr '\n' ':')
  ONLY=$HERE/tier_g$G.txt CLAIMDIR=/tmp/claims_v455r/g$G RESUME=$RES \
    python3 "$HERE/sweep_fast_v2.py" 4,5,5 9 8,9 5 $w 4 >> "$L/d9V_w${w}_$n.log" 2>> "$L/d9V_w${w}.err"
done
