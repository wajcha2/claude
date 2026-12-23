#!/bin/bash
# usage: run.sh NAME ns d ranks worker nworkers  [env passed through]
NAME=$1; shift
cd /home/user/repo/isotypic_flattenings
export OPENBLAS_NUM_THREADS=1
export CLAIMDIR=${CLAIMDIR:-/home/user/ks/claims/$NAME} CKDIR=${CKDIR:-/home/user/ks/ck/$NAME}
LOG=/home/user/ks/logs/$NAME.w$4.log
export RESUME=$LOG
python3 -u kstack2.py "$@" >> $LOG 2>&1
