#!/bin/bash
# usage: run.sh <listfile> <tag> <MAXFLOPS> [V]   -- launches 4 detached sweep_fast workers (resumable; logs in /home/user/run/logs)
# noV pass: gN + HN.  With 4th arg V: ONLYV=1 VSAT=1 V-stack pass (g >= 2 only).
LIST=$(readlink -f $1); TAG=$2; MF=$3; V=$4
R=/home/user/run; mkdir -p $R/logs $R/claims; TS=$(date +%m%d%H%M%S)
cd /home/user/wt/isotypic_flattenings
RES=$R/resume_${TAG}_$TS.log
cat $R/logs/${TAG}_*.log 2>/dev/null | awk -v mf=$MF '/NOT CHECKED \(MAXFLOPS/ { s=$0; sub(/.*MAXFLOPS /,"",s); sub(/\).*/,"",s); if (s+0 < mf+0) next } {print}' > $RES
export OPENBLAS_NUM_THREADS=1 MEMCAP=67108864 MAXTRYMULT=20 POOLMULT=5 CKPT_SECS=600 MAXFLOPS=$MF ONLY=$LIST RESUME=$RES CLAIMDIR=$R/claims/${TAG}_$TS
for k in ${WORKERS:-0 1 2 3}; do
  if [ "$V" = V ]; then
    ONLYV=1 VSAT=1 VLOCK_GB=1 setsid nohup python3 -u sweep_fast.py 4,5,5 12 8,9 5 $k 4 >> $R/logs/${TAG}_${MF}_w${k}_$TS.log 2>&1 < /dev/null &
  else
    setsid nohup python3 -u sweep_fast.py 4,5,5 12 8,9 5 $k 4 noV >> $R/logs/${TAG}_${MF}_w${k}_$TS.log 2>&1 < /dev/null &
  fi
  echo $! >> $R/pids_$TAG
done
