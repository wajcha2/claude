#!/bin/bash
# usage: worker.sh W ; resumable d=7 q=8 climb (ranks at r=8,9,10) scan of lams_wW.txt; relaunches 7000 s chunks
W=$1
cd /home/user/kz555d7/separator_search/kz555d7
export OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
LOG=/home/user/kzrun/d7_w$W.log
N=$(tr ';' '\n' < /home/user/kzrun/lams_w$W.txt | grep -c .)
for i in $(seq 1 30); do
  E=$(grep -c '^#END' $LOG 2>/dev/null); [ "${E:-0}" -ge "$N" ] && break
  timeout 7000 python3 big.py 5,5,5 7 8 --lams "$(cat /home/user/kzrun/lams_w$W.txt)" --resume $LOG \
    --S 4000 --S2 8000 --E 1e8 --minside 1000 --maxwedge 2 --maxdpmulti 1 --dpmax 3 --lo 0 --climb 9 >> $LOG 2>&1
done
