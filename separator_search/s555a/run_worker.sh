#!/bin/bash
# run_worker.sh <k>   -- slice k of the 555 d=9 sweep; resumable (RESUME over own logs).  Order (since 11:55Z):
#   noV (gN+HN) MAXDIM 1000 -> noV MAXDIM 3000 -> V-stacks (ONLYV VSAT) MAXDIM 1000 -> V-stacks of the promV slice -> V MAXDIM 3000
# logs: d9_k<k>_part* = full runs gN+HN+VN (before 11:55Z), d9nov_* = gN+HN, d9V_* = VN only, d9promV_* = VN of prom5_d9 comps
# Start one per core:  for k in 0 2 4 6; do setsid nohup ./run_worker.sh $k & done
k=$1
S=$(cd "$(dirname "$0")" && pwd); ISO=$S/../../isotypic_flattenings; COMMON=$S/../s555_common
# live logs outside the git tree (git pull --rebase --autostash replaces tracked files under running writers); push.sh snapshots them
D=/home/user/work/s555a_live; mkdir -p $D/logs; [ -n "$(ls $D/logs 2>/dev/null)" ] || cp -a $S/logs/. $D/logs/
export OPENBLAS_NUM_THREADS=1 VLOCK_GB=${VLOCK_GB:-1} PYTHONPATH=$ISO
cd $ISO
run() {  # run <tag> <resume tags> <only file> <maxdim> <script> [noV]
  tag=$1; rtags=$2; only=$3; md=$4; script=$5; nov=$6
  for try in 1 2 3; do
    resume=$(for t in $rtags; do ls $D/logs/${t}_k${k}_part*.log 2>/dev/null; done | tr '\n' ':')
    n=$(ls $D/logs/${tag}_k${k}_part*.log 2>/dev/null | wc -l)
    log=$D/logs/${tag}_k${k}_part$((n+1)).log
    ONLY=$only MAXDIM=$md RESUME=$resume CLAIMDIR=/home/user/work/claims_${tag}_k${k}_$(date +%s) \
      python3 $script 5 9 9,10 5 $k 8 $nov > $log 2>> $D/logs/${tag}_k${k}.err && return 0
    echo "$(date -u +%FT%TZ) $tag k=$k maxdim=$md try $try failed rc=$?" >> $D/logs/runner.log
    sleep 5
  done
  return 1
}
NEW=$COMMON/only_d9_new_k$k.txt
SAT=1 run d9nov "d9 d9nov" $NEW 1000 $S/sweep_fast_sat.py noV;  echo "$(date -u +%FT%TZ) k=$k noV 1000 finished" >> $D/logs/runner.log
MAXFLOPS=${MAXFLOPS:-5e11} SAT=1 run d9nov "d9 d9nov" $NEW 3000 $S/sweep_fast_sat.py noV;  echo "$(date -u +%FT%TZ) k=$k noV 3000 finished" >> $D/logs/runner.log
ONLYV=1 VSAT=1 run d9V "d9 d9V" $NEW 1000 $ISO/sweep_fast.py;   echo "$(date -u +%FT%TZ) k=$k V 1000 finished" >> $D/logs/runner.log
ONLYV=1 VSAT=1 run d9promV "d9promV" $COMMON/only_d9_promV_k$k.txt 1e9 $ISO/sweep_fast.py
ONLYV=1 VSAT=1 run d9V "d9 d9V" $NEW 3000 $ISO/sweep_fast.py
echo "$(date -u +%FT%TZ) k=$k ALL DONE" >> $D/logs/runner.log
