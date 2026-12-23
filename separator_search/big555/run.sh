#!/bin/bash
# usage: run.sh NAME d lamsfile [extra args]; resumable via the log
NAME=$1; D=$2; LF=$(readlink -f $3); shift 3
cd /home/user/big555/separator_search/big555
export OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
LOG=/home/user/big555_run/$NAME.log
timeout 7000 python3 big.py 5,5,5 $D ${Q:-9} --lams "$(cat $LF)" --resume $LOG "$@" >> $LOG 2>&1
