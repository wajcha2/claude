#!/bin/bash
# worker.sh JOBFILE : claim jobs (mkdir lock in /home/user/run/claims), run comb12.py, log to logs/<name>.log; finished = 'FOUND (printed' line
cd /home/user/c12
export OPENBLAS_NUM_THREADS=1 PYTHONPATH=/home/user/xi/isotypic_flattenings
mkdir -p /home/user/run/claims logs
while IFS=$'\t' read -r name tm args; do
  [ -f logs/$name.log ] && grep -q "^FOUND (printed" logs/$name.log && continue
  mkdir /home/user/run/claims/$name 2>/dev/null || continue
  echo "# $(date -u +%FT%TZ) start $name" >> logs/worker.log
  eval python3 comb12.py 4,5,5 12 8,9 $args --cache /home/user/run/cache > logs/$name.log 2> logs/$name.err
  echo "# $(date -u +%FT%TZ) end $name rc=$?" >> logs/worker.log
done < "$1"
