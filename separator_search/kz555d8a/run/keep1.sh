#!/bin/bash
# phase 1 (single-factor Koszul, generic functional only) for worker $1; resumable; reuses lines of w$1.log
export PH1=1
for i in $(seq 1 30); do /home/user/kzrun/run.sh p1_w$1 /home/user/kzrun/q$1.txt; [ $(grep -c "^#END" /home/user/kzrun/p1_w$1.log) -ge $(tr ';' '\n' < /home/user/kzrun/q$1.txt | wc -l) ] && break; done
/home/user/kzrun/keep2.sh $1
