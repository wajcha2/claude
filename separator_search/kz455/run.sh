#!/bin/bash
# usage: Q=q run.sh NAME d lamsfile [extra big.py args]; resumable via the log (/home/user/kzrun/NAME.log)
NAME=$1; D=$2; LF=$(readlink -f $3); shift 3
cd "$(dirname "$(readlink -f "$0")")/../kz555d7"   # fixed big.py (Y4(q+1) in-place corruption for stacked places)
export OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
mkdir -p /home/user/kzrun; LOG=/home/user/kzrun/$NAME.log
timeout 7000 python3 big.py 4,5,5 $D ${Q:-8} --lams "$(cat $LF)" --resume $LOG "$@" >> $LOG 2>&1
