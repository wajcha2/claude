#!/bin/sh
# resumable driver for the 455 scan (agent kk455). Each stage = one scan.py call, relaunched with --resume after a
# timeout (exit 124) until it exits normally.  Restart: nohup setsid sh run455.sh > logs/run455.out 2>&1 &
cd /home/user/kk455/separator_search/kk455
export OPENBLAS_NUM_THREADS=1
COMMON="--cap 1000 --family tang1 --maxmasks 4"
stage() {  # name d gmin gmax
  i=0
  while [ $i -lt 12 ]; do
    i=$((i+1))
    while [ -e logs/$1_$i.log ]; do i=$((i+1)); done
    timeout 6600 python3 scan.py 4,5,5 $2 8 $COMMON --gmin $3 --gmax $4 --resume "$(ls logs/$1_*.log 2>/dev/null | tr '\n' ':')" > logs/$1_$i.log 2>&1
    rc=$?
    echo "$(date -u +%FT%TZ) stage $1 run $i rc=$rc"
    [ $rc -eq 124 ] || break
  done
}
stage s455_d5g2 5 2 99
stage s455_d6g2 6 2 99
stage s455_d7g2 7 2 99
stage s455_d5g1 5 1 1
stage s455_d6g1 6 1 1
