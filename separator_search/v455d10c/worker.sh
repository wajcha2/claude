#!/bin/bash
# worker.sh k : slice k/12 of the 455 d=10 V-stack pass, stages MAXDIM 400, 1000, 3000, inf; resumable (RESUME from own logs)
k=$1
D=$(cd "$(dirname "$0")" && pwd); IF=$D/../../isotypic_flattenings
export PREPROBE=1 FASTRANK=1 OPENBLAS_NUM_THREADS=1 MAXTRYMULT=20 VSAT=1 POOLMULT=5 ONLYV=1 SLICE=$k/12 PYTHONPATH=$IF
R=/home/user/v455d10c_run; mkdir -p $R/logs; cd $R
for G in 5 10 inf; do
for M in 400 1000 3000; do
  L=logs/v455_d10_s${k}_g${G}_max$M.log
  [ $G = inf ] && L=logs/v455_d10_s${k}_max$M.log
  grep -q "^n=4,5,5 d=10 .* FOUND" $L 2>/dev/null && continue
  rm -rf /tmp/claims_v455d10c_s$k
  RES=$(ls logs/v455_d10_s${k}_*max*.log 2>/dev/null | tr '\n' ':')
  GMAX=$G RESUME=$RES CLAIMDIR=/tmp/claims_v455d10c_s$k MAXDIM=$M python3 $D/sweep_fast_stream.py 4,5,5 10 8,9 5 $k 12 >> $L 2>> logs/v455_d10_s${k}.err
done
done
