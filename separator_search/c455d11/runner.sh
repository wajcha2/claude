#!/bin/bash
# runner.sh [nworkers] [maxgb] [jobsfile] -- run combo.py on the jobs (cheapest first), skipping jobs with a log that
# has a GROUP line; claims in $RUN/claims. Logs in $RUN/logs (outside git).  MAXFLOPS per flattening from env (1e12).
N=${1:-4}; MAXGB=${2:-2.5}; JOBS=${3:-$(dirname $0)/jobs.txt}
RUN=${RUN:-/home/user/run}; mkdir -p $RUN/logs $RUN/claims
HERE=$(cd $(dirname $0) && pwd)
export OPENBLAS_NUM_THREADS=1 MAXFLOPS=${MAXFLOPS:-1e12} MAXSUBSECS=${MAXSUBSECS:-1200}
worker() {
  while IFS=$'\t' read -r fam dir sh mem cost gb; do
    awk -v a="$gb" -v b="$MAXGB" 'BEGIN{exit !(a<=b)}' || continue
    name="c_${fam}_${dir}_${sh//|/-}_$(echo -n "$mem" | md5sum | cut -c1-6)"
    log=$RUN/logs/$name.log
    grep -q "^GROUP" $log 2>/dev/null && continue
    while [ $(pgrep -fc "^python3 $HERE/combo.py") -ge $N ]; do sleep 15; done
    sleep 0.$((RANDOM % 9))
    mkdir $RUN/claims/$name 2>/dev/null || continue
    echo "$(date -u +%H:%M:%S) w$1 start $name" >> $RUN/runner.log
    timeout ${JOBTIMEOUT:-10800} python3 $HERE/combo.py 4,5,5 11 8,9 $fam $dir "$sh" "$mem" > $log 2> $RUN/logs/$name.err
    echo "$(date -u +%H:%M:%S) w$1 end $name rc=$?" >> $RUN/runner.log
  done < $JOBS
}
for i in $(seq 1 $N); do worker $i & done
wait
echo "$(date -u +%H:%M:%S) runner done" >> $RUN/runner.log
