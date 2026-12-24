#!/bin/sh
# continue a big455 bigscan queue: sh runbig.sh NAME big455log d q [bigscan args]; log /home/user/kzrun/NAME.log
NAME=$1; OLD=$(readlink -f $2); shift 2
LOG=/home/user/kzrun/$NAME.log
cd "$(dirname "$(readlink -f "$0")")/../big455"
export OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
for i in $(seq 1 20); do
  timeout 7000 python3 bigscan.py 4,5,5 "$@" --resume $OLD:$LOG${SKIP:+:$SKIP} >> $LOG 2>&1
  rc=$?; [ $rc -eq 124 ] || break
done
echo "#RUNEND rc=$rc" >> $LOG
