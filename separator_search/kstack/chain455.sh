#!/bin/bash
# worker $1 of 2: 455 stacked d=5,6,7 then g=1 d=4..7
w=$1
export EXTRA=0 BUDGET=1.5e7 MAXGRID=3e7
./run.sh k455_d5 4,5,5 5 8,9,7 $w 2
./run.sh k455_d6 4,5,5 6 8,9,7 $w 2
GMIN=1 GMAX=1 ./run.sh k455g1_d4 4,5,5 4 8,9,7 $w 2
GMIN=1 GMAX=1 ./run.sh k455g1_d5 4,5,5 5 8,9,7 $w 2
./run.sh k455_d7 4,5,5 7 8,9,7 $w 2
GMIN=1 GMAX=1 ./run.sh k455g1_d6 4,5,5 6 8,9,7 $w 2
GMIN=1 GMAX=1 ./run.sh k455g1_d7 4,5,5 7 8,9,7 $w 2
