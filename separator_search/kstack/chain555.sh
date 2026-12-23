#!/bin/bash
# worker $1 of 2: 555 size-skipped components (grid <= 3e7, then <= 1e8), then 444 stacked d=5,6 control
w=$1
export EXTRA=0 BUDGET=1.5e7 MAXGRID=3e7
LAMS=/home/user/ks/skip555.txt ./run.sh k555_skip 5 7 9,10,8 $w 2
LAMS=/home/user/ks/skip555big.txt MAXGRID=1e8 ./run.sh k555_skipbig 5 7 9,10,8 $w 2
./run.sh k444_d5 4 5 6,7,5 $w 2
./run.sh k444_d6 4 6 6,7,5 $w 2
