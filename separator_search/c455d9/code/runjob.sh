#!/bin/bash
# usage: runjob.sh "name|args"
line="$1"; name="${line%%|*}"; args="${line#*|}"
log=/home/user/work/logs/$name.log
if [ -z "$NODEFER" ] && grep -qx "$name" /home/user/work/defer.txt; then exit 0; fi
if [ -f "$log" ] && grep -q "^FOUND (printed lines)" "$log"; then exit 0; fi
mkdir /home/user/work/locks/$name 2>/dev/null || exit 0
cd /home/user/comb/isotypic_flattenings/combined
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
start=$(date +%s)
eval python3 comb_search.py $args --cache /home/user/work/cache > "$log" 2> "/home/user/work/logs/$name.err"
echo "$name rc=$? $(( $(date +%s)-start ))s" >> /home/user/work/logs/done.txt
