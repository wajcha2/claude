#!/bin/bash
# worker loop over cost chunks: bash run2.sh <worker> [stagesfile]; chunk <base>.c<i>.txt shares claims and RESUME
# logs with <base> (live logs outside git: $RUN/logs, see run.sh)
W=$1; STAGES=${2:-stages2.txt}
SRC=/home/user/partial/separator_search/partial
RUN=${RUN:-/home/user/partial_run}
cd $SRC
export PYTHONPATH=/home/user/partial/isotypic_flattenings OPENBLAS_NUM_THREADS=1 MAXELEM=${MAXELEM:-6e7}
while read fmt d q; do
  [ -f $q ] || continue
  st=${q%.txt}; base=${st%.c*}
  case $fmt in 455) n=4,5,5; rk=8,9;; 555) n=5; rk=9,10;; esac
  R=$(ls $RUN/logs/${base}_w*.log $RUN/logs/${base}.c*_w*.log 2>/dev/null | tr '\n' ':')
  CLAIMDIR=$RUN/claims/$base ONLY=$q RESUME=$R python3 partial_sweep.py $n $d $rk 5 $W 2 >> $RUN/logs/${st}_w$W.log 2>> $RUN/logs/${st}_w$W.err
done < $STAGES
