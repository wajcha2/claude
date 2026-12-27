#!/bin/bash
# v455d10a runner: 455 d=10 V-stack pass, slices 0,3,6,9 of 12.  Usage: setsid nohup bash run.sh >> /home/user/run/runner.log 2>&1 &
# Logs live OUTSIDE the git tree (/home/user/run/logs); copy separator_search/v455d10a/logs/* there before a restart.
D=$(cd $(dirname $0); pwd); L=/home/user/run/logs; C=/tmp/v455d10a_claims
mkdir -p $L; rm -rf $C; mkdir -p $C
export PYTHONPATH=$D/../../isotypic_flattenings OPENBLAS_NUM_THREADS=1 ONLYV=1 VSAT=1 POOLMULT=5 MAXTRYMULT=20 VLOCK_GB=2 PREPROBE=1 CLAIMDIR=$C
echo $$ > /home/user/run/runner.pgid
for k in 0 3 6 9; do
 (
  for M in 400 1000 3000; do
    if grep -qs "FOUND:" $L/V455_d10_s${k}_m${M}_*.log; then continue; fi
    part=$(ls $L/V455_d10_s${k}_m${M}_*.log 2>/dev/null | wc -l)
    RES=$(ls $L/V455_d10_s${k}_*.log 2>/dev/null | tr '\n' ':')
    rm -f $C/* 2>/dev/null
    SLICE=$k/12 MAXDIM=$M RESUME=$RES python3 $D/sweep_v.py 4,5,5 10 8,9 5 > $L/V455_d10_s${k}_m${M}_p${part}.log 2> $L/V455_d10_s${k}_m${M}_p${part}.err
  done
  echo "slice $k finished $(date -u +%FT%TZ)"
 ) &
done
wait
echo "ALL DONE $(date -u +%FT%TZ)"
