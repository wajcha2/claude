#!/bin/bash
# Resumable job queue for w455d11a (455 d=11, even positions of the w455_common lists).
#   setsid nohup bash separator_search/w455d11a/runner.sh > /home/user/run/runner.out 2>&1 &
# jobs.txt lines:  tag  list  mode(noV|V)  MAXFLOPS  MAXCOST
# Logs live OUTSIDE the git tree in $RUN/logs/<tag>_w<k>.log (copied into separator_search/w455d11a/logs before commits).
# A finished job is recorded in $RUN/done.txt; an interrupted one is resumed (RESUME over all logs of the same mode,
# 'NOT CHECKED' lines dropped so that a higher MAXFLOPS stage redoes them).
HERE=$(cd "$(dirname "$0")" && pwd); ISO=$HERE/../../isotypic_flattenings; COMMON=$HERE/../w455_common
RUN=${RUN:-/home/user/run}; NW=${NW:-4}
mkdir -p $RUN/logs $RUN/claims; touch $RUN/done.txt
export OPENBLAS_NUM_THREADS=1 MEMCAP=67108864 MAXTRYMULT=20 POOLMULT=5
cd $ISO
while true; do
  job=$(grep -v '^#' ${JOBS:-$HERE/jobs.txt} | awk 'NF>=5' | while read tag rest; do grep -qx "$tag" $RUN/done.txt || { echo "$tag $rest"; break; }; done)
  [ -z "$job" ] && { echo "queue empty $(date -u +%FT%TZ)"; break; }
  set -- $job; tag=$1; list=$2; mode=$3; mf=$4; mc=$5
  echo "START $tag $(date -u +%FT%TZ)"
  rm -rf $RUN/claims/$tag
  if [ $mode = noV ]; then pat='*_noV_*'; else pat='*_V_*'; fi
  cat $RUN/logs/${pat}_w*.log 2>/dev/null | grep -v 'NOT CHECKED' > $RUN/resume_$tag.log
  # this job's own NOT CHECKED lines stay (same stage): keep them so a restart does not redo the path searches
  cat $RUN/logs/${tag}_w*.log 2>/dev/null | grep '^lam=.*NOT CHECKED' >> $RUN/resume_$tag.log
  pids=""
  for k in $(seq 0 $((NW-1))); do
    if [ $mode = noV ]; then
      RESUME=$RUN/resume_$tag.log ONLY=$COMMON/$list CLAIMDIR=$RUN/claims/$tag MAXFLOPS=$mf MAXCOST=$mc \
        python3 -u sweep_fast.py 4,5,5 11 8,9 5 $k $NW noV >> $RUN/logs/${tag}_w$k.log 2>> $RUN/logs/${tag}_w$k.err &
    else
      RESUME=$RUN/resume_$tag.log ONLY=$COMMON/$list CLAIMDIR=$RUN/claims/$tag MAXFLOPS=$mf MAXCOST=$mc ONLYV=1 VSAT=1 \
        python3 -u sweep_fast.py 4,5,5 11 8,9 5 $k $NW >> $RUN/logs/${tag}_w$k.log 2>> $RUN/logs/${tag}_w$k.err &
    fi
    pids="$pids $!"
  done
  wait $pids
  echo $tag >> $RUN/done.txt
  echo "END $tag $(date -u +%FT%TZ)"
done
