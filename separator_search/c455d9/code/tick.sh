#!/bin/bash
sleep ${1:-560}
cd /home/user/work/logs
echo "done: $(grep -c rc= done.txt) jobs; $(date -u +%H:%MZ)"
grep -h "SEPARATES" [ABF]*.log 2>/dev/null | head -5
grep -l "Killed\|MemoryError\|Traceback" *.err 2>/dev/null | head
free -g | awk 'NR==2{print "mem used",$3"G"}'
ps aux | grep "comb_search" | grep -v grep | awk '{print $6/1e6"G", $NF}' | head
tail -2 done.txt
