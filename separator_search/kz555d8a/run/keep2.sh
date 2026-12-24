#!/bin/bash
# phase 2 (all configs, all places) for worker $1, after phase 1 finished
export PH2=1
for i in $(seq 1 40); do /home/user/kzrun/run.sh p2_w$1 /home/user/kzrun/q$1.txt; [ $(grep -c "^#END" /home/user/kzrun/p2_w$1.log 2>/dev/null || echo 0) -ge $(tr ';' '\n' < /home/user/kzrun/q$1.txt | wc -l) ] && break; done
