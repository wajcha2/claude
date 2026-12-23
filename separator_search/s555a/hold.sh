#!/bin/bash
# hold.sh [secs]: foreground wait that keeps the session busy (the container is reclaimed when the session idles);
# relaunches dead workers, ends early on a hit or when all four slices are done; prints one status line
D=$(cd "$(dirname "$0")" && pwd); cd $D
end=$(( $(date +%s) + ${1:-570} ))
while [ $(date +%s) -lt $end ]; do
  grep -l "SEPARATES" logs/*.log 2>/dev/null && { echo HIT; break; }
  for k in 0 2 4 6; do
    if ! pgrep -f "run_worker.sh $k" > /dev/null && ! grep -q "k=$k ALL DONE" logs/runner.log 2>/dev/null; then
      echo "$(date -u +%FT%TZ) hold relaunches k=$k" >> logs/runner.log
      setsid nohup ./run_worker.sh $k > /dev/null 2>&1 &
    fi
  done
  [ "$(grep -c 'ALL DONE' logs/runner.log 2>/dev/null)" = 4 ] && { echo ALLDONE; break; }
  sleep 30
done
echo "$(date -u +%H:%M) done=$(grep -h '^lam=' logs/d9*_part*.log | wc -l) per-k=$(for k in 0 2 4 6; do grep -h '^lam=' logs/d9_k${k}_part*.log | wc -l; done | tr '\n' ' ') mem=$(free -m | awk 'NR==2{print $3}')MB spanlt=$(grep -h '^lam=' logs/d9*_part*.log | grep -c 'span=.*<') stages: $(tail -n 2 logs/runner.log 2>/dev/null | tr '\n' ';')"
