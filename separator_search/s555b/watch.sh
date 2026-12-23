#!/bin/bash
# keeps the four workers alive (relaunches a dead one unless its log says ALL STAGES DONE); run as a background task
here=$(cd "$(dirname "$0")" && pwd)
L=${LOGDIR:-/home/user/work/s555b_logs}; [ -d $L ] || { mkdir -p $L; cp $here/logs/* $L/; }
end=$(( $(date +%s) + ${1:-6600} ))
while [ $(date +%s) -lt $end ]; do
  for k in 1 3 5 7; do
    if ! pgrep -f "run_k.sh $k\$" >/dev/null && ! grep -q 'ALL STAGES DONE' ${LOGDIR:-/home/user/work/s555b_logs}/k${k}_new.log 2>/dev/null; then
      echo "$(date -u +%FT%TZ) launching k=$k" >> ${LOGDIR:-/home/user/work/s555b_logs}/watch.log
      setsid nohup bash $here/run_k.sh $k >/dev/null 2>&1 &
    fi
  done
  sleep 60
done
