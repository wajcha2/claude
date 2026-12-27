#!/bin/bash
# foreground wait + summary (keeps the session turn open)
sleep ${1:-560}; cd /home/user/run
date -u +%FT%TZ; pgrep -fc "sweep_v.py 4,5,5 10" ; head -2 logs/V455_d10_s0_m400_p0.log | tail -1 | cut -c1-200
for k in 0 3 6 9; do echo "s$k done=$(cat logs/V455_d10_s${k}_*.log 2>/dev/null | grep "^lam=" | grep -vc "NOT CHECKED") stage=$(ls -t logs/V455_d10_s${k}_*.log | head -1 | sed "s/.*_s[0-9]*_\(.*\)_p.*/\1/") skipped=$(grep -c "NOT CHECKED (MAXFLOPS" $(ls -t logs/V455_d10_s${k}_*.log | head -1))"; done
grep -h "SEPARATES" logs/*.log | cut -c1-300
grep -h "^lam=" logs/*.log | grep -v "NOT CHECKED" | grep -v "span=\([0-9]*\),\1,\1 " | awk '{print "SPANCHK", $0}' | cut -c1-160 | tail -3
cat logs/*.err | tail -3; tail -2 runner.log; free -g | sed -n 2p | awk '{print "memfree", $7}'; dmesg 2>/dev/null | grep -i "killed process" | tail -2
