#!/bin/bash
# worker loop: bash run.sh <worker> ; goes through stages.txt, claims shared via claims/<stage>
W=$1
cd /home/user/partial/separator_search/partial
export PYTHONPATH=/home/user/partial/isotypic_flattenings OPENBLAS_NUM_THREADS=1 MAXELEM=${MAXELEM:-6e7}
while read fmt d q; do
  st=${q%.txt}
  case $fmt in 455) n=4,5,5; rk=8,9;; 555) n=5; rk=9,10;; esac
  R=$(ls logs/${st}_w*.log 2>/dev/null | tr '\n' ':')
  CLAIMDIR=claims/$st ONLY=$q RESUME=$R python3 partial_sweep.py $n $d $rk 5 $W 2 >> logs/${st}_w$W.log 2>> logs/${st}_w$W.err
done < stages.txt
