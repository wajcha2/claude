#!/bin/bash
# s555b worker for slice k (1,3,5,7): 555 d=9, rank 9 vs 10.  Resumable (skips components already in the logs).
# Logs are written to LOGDIR (default /home/user/work/s555b_logs, outside the git tree: git pull --rebase replaces tracked
# files, and a running worker would keep writing to the replaced file); push.sh copies them to logs/. After a rebuild: mkdir -p $LOGDIR; cp logs/* $LOGDIR/
# Stage order since 12:30Z (V-stacks of the larger components cost 10-60 min each, so breadth first):
#   1. promV (V only)                                  -> logs/k<k>_promV.log   (done)
#   2. new components, MAXDIM 400, gN+HN+VN            -> logs/k<k>_new.log     (done; also holds the MAXDIM 1000 ones
#                                                                                 finished with VN before 12:30Z)
#   3. new components, noV (gN+HN), MAXDIM 1000, 3000  -> logs/k<k>_noV.log
#   4. V-stacks only (g >= 2, only_V_k<k>.txt), MAXDIM 1000, 3000 -> logs/k<k>_V.log
# usage: run_k.sh <k>
k=$1
here=$(cd "$(dirname "$0")" && pwd); iso=$here/../../isotypic_flattenings; com=$here/../s555_common
export OPENBLAS_NUM_THREADS=1
cd "$iso"
cl=/home/user/work/claims_k$k; mkdir -p /home/user/work
new=${LOGDIR:-/home/user/work/s555b_logs}/k${k}_new.log; nov=${LOGDIR:-/home/user/work/s555b_logs}/k${k}_noV.log; vlog=${LOGDIR:-/home/user/work/s555b_logs}/k${k}_V.log; err=${LOGDIR:-/home/user/work/s555b_logs}/k${k}.err
grep -h '^lam=' $new > /home/user/work/newdone_k$k.txt
for md in 1000 3000; do
  rm -rf $cl
  ONLY=$com/only_d9_new_k$k.txt CLAIMDIR=$cl MAXDIM=$md RESUME=/home/user/work/newdone_k$k.txt:$nov python3 sweep_fast.py 5 9 9,10 5 $k 8 noV >> $nov 2>> $err
done
for md in 1000 3000; do
  rm -rf $cl
  VONLY=1 ONLY=$here/only_V_k$k.txt CLAIMDIR=$cl MAXDIM=$md RESUME=$new:$vlog python3 sweep_fast.py 5 9 9,10 5 $k 8 >> $vlog 2>> $err
done
echo "ALL STAGES DONE k=$k $(date -u +%FT%TZ)" >> $new
