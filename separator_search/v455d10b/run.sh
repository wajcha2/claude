#!/bin/bash
# Order since 2026-12-28 00:25Z: multiplicity caps GMAX 5, 10, inf, each through MAXDIM 400, 1000, 3000 (time grows steeply with g:
# median 12-32 s for g <= 5 against ~700 s for g >= 18).  Earlier logs (no _g in the name) ran MAXDIM 400 without a cap.
# v455d10b runner: 455 d=10 V-stack pass (g>=2), slices 1,4,7,10 of 12, stages MAXDIM 400, 1000, 3000.
# Usage: setsid nohup bash run.sh >> runner.log 2>&1 &     (resumes from all earlier logs incl. '#partial' checkpoints)
D=${V10DIR:-/home/user/run/v455d10b}; export ISODIR=${ISODIR:-/home/user/camp/isotypic_flattenings}
cd $D; mkdir -p logs
if [ -f runner.pid ]; then pkill -P $(cat runner.pid) 2>/dev/null; kill $(cat runner.pid) 2>/dev/null; fi
echo $$ > runner.pid
for f in logs/*.pid; do [ -f "$f" ] && kill $(cat $f) 2>/dev/null; done; sleep 1
export OPENBLAS_NUM_THREADS=1 ONLYV=1 VSAT=1 MAXTRYMULT=20 FASTRANK=1 PR1=2 PR2=8
# probes 2 x 8 points (>= g+8 coordinates enforced in sweep_v10.py) and a small filling pool for the cheap stages:
# at d=10 the probes of vanishing fillings dominated (133 s -> 11 s for a g=2 component)
for k in 1 4 7 10; do
 (
  for GM in 5:400 5:1000 5:3000 10:400 10:1000 10:3000 inf:400 inf:1000 inf:3000; do
    G=${GM%%:*}; M=${GM##*:}
    if grep -qs "FOUND:" logs/V455_d10_s${k}_g${G}_m${M}_*.log; then continue; fi
    part=$(ls logs/V455_d10_s${k}_g${G}_m${M}_*.log 2>/dev/null | wc -l)
    RES=$(ls logs/V455_d10_s${k}_*.log 2>/dev/null | tr '\n' ':')
    rm -rf /tmp/v455d10b_claims_$k; mkdir -p /tmp/v455d10b_claims_$k
    case $M in 400) export POOLMULT=1;; 1000) export POOLMULT=2;; *) export POOLMULT=5;; esac
    GMAX=$G CLAIMDIR=/tmp/v455d10b_claims_$k SLICE=$k/12 MAXDIM=$M RESUME=$RES python3 $D/sweep_v10.py 4,5,5 10 8,9 5 > logs/V455_d10_s${k}_g${G}_m${M}_p${part}.log 2> logs/V455_d10_s${k}_g${G}_m${M}_p${part}.err &
    echo $! > logs/s$k.pid; wait $!
  done
  echo "slice $k finished $(date -u +%FT%TZ)"
 ) &
done
wait
echo "ALL DONE $(date -u +%FT%TZ)"
