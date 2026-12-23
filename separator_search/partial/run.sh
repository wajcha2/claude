#!/bin/bash
# worker loop: bash run.sh <worker> ; goes through stages.txt, claims shared via $RUN/claims/<stage>.
# Live logs are kept OUTSIDE the git work tree ($RUN/logs; git pull --autostash replaced tracked live logs and the
# running workers' output went to unlinked files, 2026-12-23 08:43); sync.sh copies them into logs/ before a commit.
W=$1
SRC=/home/user/partial/separator_search/partial
RUN=${RUN:-/home/user/partial_run}
cd $SRC
export PYTHONPATH=/home/user/partial/isotypic_flattenings OPENBLAS_NUM_THREADS=1 MAXELEM=${MAXELEM:-6e7}
while read fmt d q; do
  st=${q%.txt}
  [ -f $q ] || continue
  case $fmt in 455) n=4,5,5; rk=8,9;; 555) n=5; rk=9,10;; esac
  R=$(ls $RUN/logs/${st}_w*.log 2>/dev/null | tr '\n' ':')
  CLAIMDIR=$RUN/claims/$st ONLY=$q RESUME=$R python3 partial_sweep.py $n $d $rk 5 $W 2 >> $RUN/logs/${st}_w$W.log 2>> $RUN/logs/${st}_w$W.err
done < stages.txt
