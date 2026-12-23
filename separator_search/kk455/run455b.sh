#!/bin/sh
# second driver (agent kk455): waits for a running scan, then k=1 multi-shift scans with larger sides.
# Restart: nohup setsid sh run455b.sh > /home/user/kk455_runs/logs/run455b.out 2>&1 &
cd /home/user/kk455/separator_search/kk455
L=/home/user/kk455_runs/logs; mkdir -p $L
export OPENBLAS_NUM_THREADS=1
while pgrep -f "python3 scan.py 4,5,5" > /dev/null; do sleep 20; done
stage() {  # name d gmin gmax places
  i=0
  while [ $i -lt 12 ]; do
    i=$((i+1))
    while [ -e $L/$1_$i.log ]; do i=$((i+1)); done
    timeout 6600 python3 scan.py 4,5,5 $2 8 $COMMON --gmin $3 --gmax $4 --place $5 --resume "$(ls $L/$1_*.log 2>/dev/null | tr '\n' ':')" > $L/$1_$i.log 2>&1
    rc=$?
    echo "$(date -u +%FT%TZ) stage $1 run $i rc=$rc"
    [ $rc -eq 124 ] || break
  done
}
COMMON="--cap 1000 --family tang1 --maxmasks 3 --concmax 3e4 --concmin 8"
stage s455_d7mid 7 1 99 gen,0,1,2
COMMON="--cap 2500 --k 1 --maxmasks 2 --concmax 3e4 --concmin 8"
stage s455_d8midK 8 1 99 gen,0,1,2
stage s455_d7midK 7 1 99 gen,0,1,2
stage s455_d6midK 6 1 99 gen,0,1,2
