#!/bin/bash
# usage: run.sh W  -- resumable worker W (0..3) over lams_wW.txt; logs in /home/user/kzrun/scan_wW.log
W=$1; HERE=$(dirname $(readlink -f $0))
cd $HERE/../big555
export OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
LOG=/home/user/kzrun/scan_w$W.log
for i in 1 2 3 4 5 6 7 8; do
timeout 6900 python3 big.py 5,5,5 8 9 --lams "$(cat $HERE/lams_w$W.txt)" --resume $LOG \
  --S 6000 --S2 12000 --E 1e8 --minside 1000 --maxwedge 2 --maxdpmulti 1 --dpmax 3 --lo 0 --climb 9 >> $LOG 2>&1
grep -q "#END" $LOG && [ $(grep -c "#END" $LOG) -ge $(tr ';' '\n' < $HERE/lams_w$W.txt | grep -c .) ] && break
done
