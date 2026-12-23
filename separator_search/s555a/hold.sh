#!/bin/bash
# hold.sh [secs]: foreground wait that keeps the session busy (the container is reclaimed when the session idles);
# relaunches dead workers, ends early on a hit or when all four slices are done; prints one status line
S=$(cd "$(dirname "$0")" && pwd); cd /home/user/work/s555a_live
end=$(( $(date +%s) + ${1:-570} ))
while [ $(date +%s) -lt $end ]; do
  grep -l "SEPARATES" logs/*.log 2>/dev/null && { echo HIT; break; }
  for k in 0 2 4 6; do
    if ! pgrep -f "run_worker.sh $k" > /dev/null && ! grep -q "k=$k ALL DONE" logs/runner.log 2>/dev/null; then
      echo "$(date -u +%FT%TZ) hold relaunches k=$k" >> logs/runner.log
      setsid nohup $S/run_worker.sh $k > /dev/null 2>&1 &
    fi
  done
  [ "$(grep -c 'ALL DONE' logs/runner.log 2>/dev/null)" = 4 ] && { echo ALLDONE; break; }
  sleep 30
done
echo "$(date -u +%H:%M) full=$(grep -h '^lam=' logs/d9_k*_part*.log | wc -l) noV=$(grep -h '^lam=' logs/d9nov_k*_part*.log 2>/dev/null | wc -l) [$(for k in 0 2 4 6; do grep -h '^lam=' logs/d9nov_k${k}_part*.log 2>/dev/null | wc -l; done | tr '\n' ' ')] V=$(grep -h '^lam=' logs/d9V_k*_part*.log 2>/dev/null | wc -l) mem=$(free -m | awk 'NR==2{print $3}')MB; $(tail -n 3 logs/runner.log 2>/dev/null | cut -c12- | tr '\n' ';')"
