#!/bin/bash
# v455d10a runner: 455 d=10 V-stack pass, slices 0,3,6,9 of 12.  Usage: setsid nohup bash run.sh >> /home/user/run/runner.log 2>&1 &
# Logs live OUTSIDE the git tree (/home/user/run/logs); copy separator_search/v455d10a/logs/* there before a restart.
# Stages since 00:50Z: g <= 6, then g <= 12, then all g (GMAX), each through MAXDIM 400, 1000, 3000 with MAXFLOPS 1e11; then inf.
# Earlier (23:10Z): MAXFLOPS (flops of ONE flattening) 1e10 over MAXDIM 400, 1000, 3000, then 1e11, then inf, so that
# cheap components are not stuck behind heavy ones.  'NOT CHECKED' lines are dropped from the RESUME copies of later stages.
D=$(cd $(dirname $0); pwd); L=/home/user/run/logs; C=/tmp/v455d10a_claims
mkdir -p $L; rm -rf $C; mkdir -p $C
export PYTHONPATH=$D/../../isotypic_flattenings OPENBLAS_NUM_THREADS=1 ONLYV=1 VSAT=1 POOLMULT=5 MAXTRYMULT=20 VLOCK_GB=2 PREPROBE=1
echo $$ > /home/user/run/runner.pgid
for k in 0 3 6 9; do
 (
  mkdir -p $C/$k
  for FM in 1e11:400:6 1e11:1000:6 1e11:3000:6 1e11:400:12 1e11:1000:12 1e11:3000:12 1e11:400:inf 1e11:1000:inf 1e11:3000:inf inf:400:inf inf:1000:inf inf:3000:inf; do
    F=${FM%%:*}; G=${FM##*:}; M=${FM#*:}; M=${M%:*}
    T=m${M}f${F}g${G}
    if grep -qs "FOUND:" $L/V455_d10_s${k}_${T}_*.log; then continue; fi
    part=$(ls $L/V455_d10_s${k}_${T}_*.log 2>/dev/null | wc -l)
    cat $L/V455_d10_s${k}_*.log 2>/dev/null | python3 -c "
import sys,re
F=float('$F')
for l in sys.stdin:
    m=re.search(r'NOT CHECKED \(MAXFLOPS ([0-9.e+]+)\)',l)
    if m is None or float(m.group(1))>=F: sys.stdout.write(l)   # keep skips decided at this (or a higher) threshold
" > /tmp/v455d10a_res_$k.log
    rm -f $C/$k/* 2>/dev/null
    CLAIMDIR=$C/$k SLICE=$k/12 GMAX=$G MAXDIM=$M MAXFLOPS=$F RESUME=/tmp/v455d10a_res_$k.log python3 $D/sweep_v.py 4,5,5 10 8,9 5 > $L/V455_d10_s${k}_${T}_p${part}.log 2> $L/V455_d10_s${k}_${T}_p${part}.err
  done
  echo "slice $k finished $(date -u +%FT%TZ)"
 ) &
done
wait
echo "ALL DONE $(date -u +%FT%TZ)"
