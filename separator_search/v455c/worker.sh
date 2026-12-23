#!/bin/bash
# worker.sh k : slice k/12 of the 455 d=9 V-stack pass, stages MAXDIM 400, 1000, 3000, inf; resumable (RESUME from own logs)
k=$1
D=$(cd "$(dirname "$0")" && pwd); IF=$D/../../isotypic_flattenings
export OPENBLAS_NUM_THREADS=1 MAXTRYMULT=20 VSAT=1 POOLMULT=5 ONLYV=1 SLICE=$k/12 PYTHONPATH=$IF
R=/home/user/v455c_run; mkdir -p $R/logs; cd $R
for M in 400 1000 3000 inf; do
  L=logs/v455_d9_s${k}_max$M.log
  grep -q "^n=4,5,5 d=9 .* FOUND" $L 2>/dev/null && continue
  rm -rf /tmp/claims_v455c_s$k
  RES=$(ls logs/v455_d9_s${k}_max*.log 2>/dev/null | tr '\n' ':')
  RESUME=$RES CLAIMDIR=/tmp/claims_v455c_s$k MAXDIM=$M python3 $D/sweep_fast_stream.py 4,5,5 9 8,9 5 $k 12 >> $L 2>> logs/v455_d9_s${k}.err
done
