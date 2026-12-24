#!/bin/bash
# like run.sh but relaunches after each 7000 s timeout (resumes from the log)
NAME=$1; D=$2; LF=$(readlink -f $3); shift 3
cd "$(dirname "$(readlink -f "$0")")/../kz555d7"   # fixed big.py
export OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
mkdir -p /home/user/kzrun; LOG=/home/user/kzrun/$NAME.log
for i in $(seq 1 20); do
  timeout 7000 python3 big.py 4,5,5 $D ${Q:-8} --lams "$(cat $LF)" --resume $LOG "$@" >> $LOG 2>&1
  rc=$?; [ $rc -eq 124 ] || break
done
