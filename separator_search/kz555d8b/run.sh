#!/bin/bash
# usage: run.sh W [koszul|multi] -- resumable worker W (0..3) over lams_wW.txt.
# logs in /home/user/kzrun: scan_wW.log (first pass, all cfgs, until 08:55Z), scanK_wW.log (single-factor Koszul pass),
# scanM_wW.log (two-factor wedge pass).  Each pass resumes from its own log + scan_wW.log.
W=$1; C=${2:-koszul}; HERE=$(dirname $(readlink -f $0))
cd $HERE
export OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
L0=/home/user/kzrun/scan_w$W.log; [ $C = koszul ] && LOG=/home/user/kzrun/scanK_w$W.log || LOG=/home/user/kzrun/scanM_w$W.log
touch $L0
for i in 1 2 3 4 5 6 7 8; do
timeout 40000 python3 bigf.py 5,5,5 8 9 --lams "$(cat $HERE/lams_w$W.txt)" --resume $LOG:$L0 --cfgs $C \
  --S ${S:-4000} --S2 ${S2:-8000} --E 1e8 --minside 1000 --maxwedge 2 --maxdpmulti 1 --dpmax 3 --lo 0 --climb 9 >> $LOG 2>&1
[ $(cat $LOG $L0 | grep -c "#END") -ge $(tr ';' '\n' < $HERE/lams_w$W.txt | grep -c .) ] && break
done
