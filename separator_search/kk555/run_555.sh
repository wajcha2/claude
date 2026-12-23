#!/bin/bash
# 555 rank 9 vs 10 KK/Koszul scan of stacked isotypic tensors; resumable (rerun the same command).
export OPENBLAS_NUM_THREADS=1
cd /home/user/kk555/separator_search/kk555
while pgrep -f "run_ctrl" > /dev/null; do sleep 10; done
run() { # d ms merge extra-args...
  d=$1; ms=$2; mg=$3; shift 3
  L=logs/s555_d${d}_ms${ms//,/}_${mg//,/}.log
  python3 kkscan.py 5 $d 8,9,10 --ms $ms --merge $mg --ks 1,2 --dpmax 2 --minside 16 --cap 3000 --maxtot 1.5e7 \
     --family tang1 --maxmasks 4 --resume $L "$@" >> $L 2>&1
}
# Phase A: d=5, g=2
for ms in 5,5,5 3,8,8 8,3,8 8,8,3 4,6,6 6,4,6 6,6,4 6,6,6; do run 5 $ms 0,1,2 --all --gmin 2; done
# Phase C: d=3,4 g=1 (one functional)
for d in 3 4; do for ms in 5,5,5 6,6,6 3,8,8 8,3,8 8,8,3; do run $d $ms gen --all --gmin 1; done; done
# Phase B: d=6, g>=2
for ms in 5,5,5 3,8,8 8,3,8 8,8,3; do run 6 $ms 0,1,2 --all --gmin 2; done
