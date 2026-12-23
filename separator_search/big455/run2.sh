#!/bin/sh
# usage: sh run2.sh NAME RESUMELOGS ns d q [bigscan args...]  (like run.sh with extra resume logs, colon-separated)
NAME=$1; shift; EXTRA=$1; shift
LOG=/home/user/big455_run/$NAME.log
cd /home/user/big455/separator_search/big455
export OPENBLAS_NUM_THREADS=1
for i in 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20; do
  timeout 7000 python3 bigscan.py "$@" --resume $LOG:$EXTRA >> $LOG 2>&1
  rc=$?
  [ $rc -eq 124 ] || break
done
echo "#RUNEND rc=$rc" >> $LOG
