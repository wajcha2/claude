#!/bin/bash
# keeps the container awake; ends after ~100 min, on a hit, or when all workers have finished; relaunches dead workers
D=$(cd "$(dirname "$0")" && pwd); cd $D
end=$(( $(date +%s) + 6000 ))
while [ $(date +%s) -lt $end ]; do
  grep -l "SEPARATES" logs/*.log 2>/dev/null && { echo HIT; exit 0; }
  for k in 0 2 4 6; do
    if ! pgrep -f "run_worker.sh $k" > /dev/null && ! grep -q "k=$k ALL DONE" logs/runner.log 2>/dev/null; then
      echo "$(date -u +%FT%TZ) watcher relaunches k=$k" >> logs/runner.log
      setsid nohup ./run_worker.sh $k > /dev/null 2>&1 &
    fi
  done
  [ "$(grep -c 'ALL DONE' logs/runner.log 2>/dev/null)" = 4 ] && { echo ALLDONE; exit 0; }
  sleep 120
done
echo "watch window over: $(cat logs/d9_k*_part*.log | grep -c '^lam=') components done; $(free -g | awk 'NR==2{print $3}') GB used"
