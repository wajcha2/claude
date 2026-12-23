#!/bin/bash
# 555 r9|10: KK/Koszul of (stacked) isotypic tensors of components with two small factors; resumable, retries.
export OPENBLAS_NUM_THREADS=1
cd /home/user/kk555/separator_search/kk555
run() { d=$1; au=$2; shift 2
  L=live/s555small_d${d}_auto${au//,/_}.log
  for try in 1 2 3 4 5 6; do
    [ -f $L ] && tail -n 1 $L | grep -q "^# done" && return
    python3 kkscan.py 5 $d 8,9,10 --all --gmin 1 --small2 45 --mindim 4 --auto $au --merge gen,0,1,2 --ks 1,2 --dpmax 2 \
       --minside 16 --cap 3000 --maxtot 1.5e7 --family tang1 --maxmasks 4 --resume $L "$@" >> $L 2>&1
    rc=$?; [ $rc -ne 0 ] && echo "# exit $rc $(date -u +%H:%M)" >> $L
  done
}
for d in 5 6 7 8; do run $d 4,24; done
run 9 4,24
for d in 5 6 7 8; do run $d 5,16; done
