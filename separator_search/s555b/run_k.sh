#!/bin/bash
# s555b worker for slice k (1,3,5,7): 555 d=9, rank 9 vs 10.  Stages: promV (V only), then new components with
# MAXDIM 400, 1000, 3000.  Resumable: each stage skips components already in logs/k<k>_*.log (and continues '#partial').
# usage: run_k.sh <k>      (from anywhere; one process per core)
k=$1
here=$(cd "$(dirname "$0")" && pwd); iso=$here/../../isotypic_flattenings; com=$here/../s555_common
export OPENBLAS_NUM_THREADS=1
cd "$iso"
cl=/home/user/work/claims_k$k; mkdir -p /home/user/work
rm -rf $cl
log=$here/logs/k${k}_promV.log
VONLY=1 ONLY=$com/only_d9_promV_k$k.txt CLAIMDIR=$cl RESUME=$log python3 sweep_fast.py 5 9 9,10 5 $k 8 >> $log 2>> $here/logs/k${k}.err
log=$here/logs/k${k}_new.log
for md in 400 1000 3000; do
  rm -rf $cl
  ONLY=$com/only_d9_new_k$k.txt CLAIMDIR=$cl MAXDIM=$md RESUME=$log python3 sweep_fast.py 5 9 9,10 5 $k 8 >> $log 2>> $here/logs/k${k}.err
done
echo "ALL STAGES DONE k=$k $(date -u +%FT%TZ)" >> $log
