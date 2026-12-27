#!/bin/bash
# launch.sh <tier: t1|t2> <MAXFLOPS stage, e.g. 1e11> [nworkers=4] [extra sweep args, default noV]
# 455 d=11 ranks 8,9, odd positions of the shared list separator_search/w455_common/prom455_d11_<tier>_odd.txt.
# Logs go to $RUN/logs (outside the git tree; sync.sh copies them into separator_search/w455d11b/logs).
# Resumable: finished components ('lam=' lines without NOT CHECKED) and '#partial' direction checkpoints of all earlier
# logs of this tier and mode are skipped / continued.  Kill the old workers (pids in $RUN/pids) before relaunching.
TIER=$1; STAGE=$2; NW=${3:-4}; MODE=${4:-noV}
HERE=$(cd "$(dirname "$0")" && pwd); ROOT=$(cd "$HERE/../.." && pwd)
RUN=${RUN:-/home/user/run}; mkdir -p $RUN/logs; cd $RUN
TS=$(date +%m%d_%H%M%S); TAG=${TIER}_${MODE}
cat logs/${TAG}_*.log 2>/dev/null | grep -v 'NOT CHECKED' | grep -E '^(lam=|#partial )' > resume_${TAG}.txt
export OPENBLAS_NUM_THREADS=1 PYTHONPATH=$ROOT/isotypic_flattenings MEMCAP=67108864 MAXTRYMULT=20 POOLMULT=5
export CKPT_SECS=${CKPT_SECS:-600}
export ONLY=$ROOT/separator_search/w455_common/prom455_d11_${TIER}_odd.txt CLAIMDIR=$RUN/claims_${TAG}_${STAGE}_$TS MAXFLOPS=$STAGE RESUME=$RUN/resume_${TAG}.txt
if [ "$MODE" = V ]; then export ONLYV=1 VSAT=1; ARG=""; else ARG=noV; fi
for k in $(seq 0 $((NW-1))); do
  setsid nohup python3 -u $ROOT/isotypic_flattenings/sweep_fast.py 4,5,5 11 8,9 5 $k $NW $ARG > logs/${TAG}_${STAGE}_w${k}_$TS.log 2> logs/${TAG}_${STAGE}_w${k}_$TS.err < /dev/null &
  echo $! >> pids
done
echo launched $TAG stage $STAGE at $TS
