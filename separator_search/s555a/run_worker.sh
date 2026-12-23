#!/bin/bash
# run_worker.sh <k>   -- slice k of the 555 d=9 sweep (gN+HN+VN), stages MAXDIM 400, 1000, 3000; resumable (RESUME over own logs)
# then the promV slice (VN only).  Start one per core:  for k in 0 2 4 6; do setsid nohup ./run_worker.sh $k & done
k=$1
D=$(cd "$(dirname "$0")" && pwd); ISO=$D/../../isotypic_flattenings; COMMON=$D/../s555_common
export OPENBLAS_NUM_THREADS=1 VLOCK_GB=${VLOCK_GB:-1} SAT=${SAT:-1} PYTHONPATH=$ISO
cd $ISO
run() {  # run <tag> <only file> <maxdim> [env...]
  tag=$1; only=$2; md=$3
  for try in 1 2 3; do
    resume=$(ls $D/logs/${tag}_k${k}_part*.log 2>/dev/null | tr '\n' ':')
    n=$(ls $D/logs/${tag}_k${k}_part*.log 2>/dev/null | wc -l)
    log=$D/logs/${tag}_k${k}_part$((n+1)).log
    ONLY=$only MAXDIM=$md RESUME=$resume CLAIMDIR=/home/user/work/claims_${tag}_k${k}_$(date +%s) \
      python3 $D/sweep_fast_sat.py 5 9 9,10 5 $k 8 > $log 2>> $D/logs/${tag}_k${k}.err && return 0
    echo "$(date -u +%FT%TZ) $tag k=$k maxdim=$md try $try failed rc=$?" >> $D/logs/runner.log
    sleep 5
  done
  return 1
}
for md in ${STAGES:-400 1000 3000}; do
  run d9 $COMMON/only_d9_new_k$k.txt $md
  echo "$(date -u +%FT%TZ) k=$k stage $md finished" >> $D/logs/runner.log
done
VONLY=1 run d9promV $COMMON/only_d9_promV_k$k.txt 1e9
echo "$(date -u +%FT%TZ) k=$k ALL DONE" >> $D/logs/runner.log
