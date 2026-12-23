#!/bin/bash
# one slice k (of 12) of the 455 d=9 V-stack pass, stages MAXDIM=400,1000,3000,inf; resumable from logs/
# usage: run_slice.sh <k>     (started by launch.sh, one per core)
k=$1
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$HERE/../../isotypic_flattenings"
export OPENBLAS_NUM_THREADS=1 ONLYV=1 SLICE=$k/12 VLOCK_GB=1 MAXTRYMULT=20 VSAT=1 CLAIMDIR=/tmp/claims_v455a
for M in 400 1000 3000 inf; do
  if grep -qs "^n=4,5,5 d=9 .* FOUND" "$HERE"/logs/d9V_s${k}_max${M}_*.log; then continue; fi   # stage finished
  RES=$(ls "$HERE"/logs/d9V_s${k}_*.log 2>/dev/null | tr '\n' ':')
  n=$(ls "$HERE"/logs/d9V_s${k}_max${M}_*.log 2>/dev/null | wc -l)
  MAXDIM=$M RESUME=$RES python3 sweep_fast.py 4,5,5 9 8,9 5 > "$HERE/logs/d9V_s${k}_max${M}_$((n+1)).log" 2>> "$HERE/logs/d9V_s${k}.err"
done
