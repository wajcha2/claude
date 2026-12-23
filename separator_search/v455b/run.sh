#!/bin/bash
# v455b runner: 455 d=9 V-stack pass, slices 1,4,7,10 of 12.  Usage: setsid nohup bash run.sh >> runner.log 2>&1 &
# Kills earlier workers of this runner, clears claims, then one worker per slice goes through the MAXDIM stages.
# Each launch resumes from all earlier logs of its slice (finished components and '#partial' direction checkpoints).
D=/home/user/claude/separator_search/v455b; S=/home/user/claude/isotypic_flattenings/sweep_fast.py
cd $D; mkdir -p logs
[ -f runner.pid ] && pkill -P $(cat runner.pid) 2>/dev/null; [ -f runner.pid ] && kill $(cat runner.pid) 2>/dev/null; echo $$ > runner.pid   # older runner and its stage loops
pkill -f "sweep_fast.py 4,5,5 9 8,9 5" ; sleep 1
rm -rf /tmp/v455b_claims; mkdir -p /tmp/v455b_claims
export OPENBLAS_NUM_THREADS=1 ONLYV=1 VSAT=1 POOLMULT=5 MAXTRYMULT=20 VLOCK_GB=1 CLAIMDIR=/tmp/v455b_claims
for k in 1 4 7 10; do
 (
  for M in 400 1000 3000 inf; do
    if grep -qs "FOUND:" logs/V455_d9_s${k}_m${M}_*.log; then continue; fi
    part=$(ls logs/V455_d9_s${k}_m${M}_*.log 2>/dev/null | wc -l)
    RES=$(ls logs/V455_d9_s${k}_*.log 2>/dev/null | tr '\n' ':')
    rm -f /tmp/v455b_claims/*  2>/dev/null   # stale claims of this stage would block the next one (slices are disjoint)
    SLICE=$k/12 MAXDIM=$M RESUME=$RES python3 $S 4,5,5 9 8,9 5 > logs/V455_d9_s${k}_m${M}_p${part}.log 2> logs/V455_d9_s${k}_m${M}_p${part}.err
  done
  echo "slice $k finished $(date -u +%FT%TZ)"
 ) &
done
wait
echo "ALL DONE $(date -u +%FT%TZ)"
