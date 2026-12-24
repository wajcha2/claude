#!/bin/bash
# usage: run.sh NAME lamsfile [extra args]; resumable via the log (d=8, q=9, climb 9 -> ranks at 9, 10, 8)
# PH2=1: phase 2 = all configs, log p2_wN.log, resumes from p1_wN.log and the gen-only lines of wN.log (stacked lines of
#   wN.log predate the in-place Y4(q+1) bug fix and are invalid)
# PH1=1: phase 1 = single-factor Koszul with the generic functional only; also resumes from the full-scan log ${NAME#p1_}.log
NAME=$1; LF=$(readlink -f $2); shift 2
cd /home/user/repo/separator_search/kz555d8a
export OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
LOG=/home/user/kzrun/$NAME.log; RES=$LOG; EXTRA=""
[ -n "$PH2" ] && { grep "^lam " /home/user/kzrun/p1_${NAME#p2_}.log > /home/user/kzrun/p1keys_${NAME#p2_}.log; RES="$LOG:/home/user/kzrun/p1keys_${NAME#p2_}.log:/home/user/kzrun/${NAME#p2_}_gen.log"; }
[ -n "$PH1" ] && { EXTRA="--cfgs koszul --place gen"; RES="$LOG:/home/user/kzrun/${NAME#p1_}.log"; }
timeout 30000 python3 big.py 5,5,5 8 9 --lams "$(cat $LF)" --resume $RES --S 6000 --S2 12000 --E 7e7 --minside 1000 --maxwedge 2 --maxdpmulti 1 --dpmax 3 --lo 1 --climb 9 --ygrid 4e7 --NQ 2000 $EXTRA "$@" >> $LOG 2>&1
