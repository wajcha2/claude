#!/bin/bash
# usage: ./run.sh NS d r tag [nworkers]   -- resumable (RESUME from own logs, claims in claims_<tag>; rm -r claims_<tag> before relaunch)
NS=$1; D=$2; R=$3; TAG=$4; NW=${5:-4}; W0=${6:-0}
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1
RES=$(ls logs/${TAG}_w*.log 2>/dev/null | tr '\n' ':')
for w in $(seq $W0 $((W0+NW-1))); do
  n=0; while [ -e logs/${TAG}_w${w}_$n.log ]; do n=$((n+1)); done
  RESUME=$RES CLAIMDIR=claims_$TAG WORKER=$w NWORKERS=$NW JSONL=logs/${TAG}.jsonl nice -n 5 python3 spline.py $NS $D $R > logs/${TAG}_w${w}_$n.log 2>&1 &
done
wait
