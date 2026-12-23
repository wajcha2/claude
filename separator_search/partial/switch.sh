#!/bin/bash
# for worker $1: wait until its running component finishes (a new 'lam=' line), then kill its old loop and start run2.sh
W=$1; LOG=$2; RUN=/home/user/partial_run
n0=$(grep -c '^lam=' $LOG)
while [ $(grep -c '^lam=' $LOG) -le $n0 ]; do sleep 20; done
pkill -f "bash run.sh $W"; sleep 1; pkill -f "partial_sweep.py .* 5 $W 2$"
sleep 2
cd /home/user/partial/separator_search/partial && RUN=$RUN setsid nohup bash run2.sh $W > /dev/null 2>&1 &
echo "switched $W $(date)" >> $RUN/switch.log
