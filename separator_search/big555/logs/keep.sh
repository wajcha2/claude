#!/bin/bash
# relaunch the d6 q7 scan when the chunk ends (7000 s timeout)
for i in 1 2 3 4 5; do
  Q=7 /home/user/big555_run/run.sh s555_d6_q7 6 /home/user/big555_run/lams_d6.txt --S 4000 --S2 8000 --E 1e8 --minside 1000 --maxwedge 2 --maxdpmulti 1 --dpmax 3 --lo 0 --climb 9
done
