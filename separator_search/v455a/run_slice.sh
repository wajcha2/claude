#!/bin/bash
# one slice k (of 12) of the 455 d=9 V-stack pass, stages MAXDIM=400,1000,3000,inf; resumable from logs/
# usage: run_slice.sh <k>     (started by launch.sh, one per core)
k=$1
HERE=$(cd "$(dirname "$0")" && pwd)
# live logs are kept OUTSIDE the git tree (a `git pull --autostash` replaced the open log files once, 2026-12-23 10:37Z);
# sync.sh copies them to logs/ before a commit.  After a container rebuild: cp logs/* $L/ first (launch.sh does it).
L=${V455A_LIVE:-/home/user/v455a_live}; mkdir -p "$L"
cd "$HERE/../../isotypic_flattenings"
export OPENBLAS_NUM_THREADS=1 ONLYV=1 SLICE=$k/12 VLOCK_GB=1 MAXTRYMULT=20 VSAT=1 POOLMULT=5 CLAIMDIR=/tmp/claims_v455a
for M in 400 1000 3000 inf; do
  if grep -qs "^n=4,5,5 d=9 .* FOUND" "$L"/d9V_s${k}_max${M}_*.log; then continue; fi   # stage finished
  RES=$(ls "$L"/d9V_s${k}_*.log 2>/dev/null | tr '\n' ':')
  n=$(ls "$L"/d9V_s${k}_max${M}_*.log 2>/dev/null | wc -l)
  MAXDIM=$M RESUME=$RES python3 sweep_fast.py 4,5,5 9 8,9 5 > "$L/d9V_s${k}_max${M}_$((n+1)).log" 2>> "$L/d9V_s${k}.err"
done
