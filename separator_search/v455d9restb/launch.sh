#!/bin/bash
# launch.sh : start the missing workers (default 4) of v455d9restb.  Workers share one CLAIMDIR and the ONLY list
# ../v455d9rest_common/remaining_odd.txt (cost order), resume from the v455a/b/c logs ('#partial' checkpoints) and from
# the logs here.  Live logs are in /home/user/run/logs (outside git); sync.sh copies them to logs/.
D=$(cd "$(dirname "$0")" && pwd); R=/home/user/run; mkdir -p $R/logs $R/claims; cd $R
N=${NW:-4}
export PYTHONPATH=$D/../../isotypic_flattenings OPENBLAS_NUM_THREADS=1 ONLYV=1 VSAT=1 POOLMULT=5 MAXTRYMULT=20
export BIG1_GB=${BIG1_GB:-2.4} BIG2_GB=${BIG2_GB:-4.5}
export ONLY=$D/../v455d9rest_common/remaining_odd.txt CLAIMDIR=$R/claims
[ -n "$MAXFLOPS" ] && export MAXFLOPS
for w in $(seq 0 $((N-1))); do
  if [ -f w$w.pid ] && kill -0 $(cat w$w.pid) 2>/dev/null; then continue; fi
  # claims of components that are not finished and not held by a live worker are dropped
  part=$(ls logs/rest_w${w}_p*.log 2>/dev/null | wc -l)
  for c in claims/[0-9]*; do [ -f "$c" ] && [ "$(cat $c)" = "$w" ] && rm -f $c; done
  RES=$(ls $D/../v455[abc]/logs/*d9*.log $D/logs/*.log logs/*.log 2>/dev/null | tr '\n' ':')
  RESUME=$RES setsid nohup python3 $D/sweep_rest.py 4,5,5 9 8,9 5 $w $N > logs/rest_w${w}_p${part}.log 2> logs/rest_w${w}_p${part}.err &
  echo $! > w$w.pid; echo "started worker $w part $part"
done
