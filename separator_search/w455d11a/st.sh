#!/bin/bash
# status summary of the running queue (logs in $RUN/logs)
RUN=${RUN:-/home/user/run}; cd $RUN/logs
date -u +%FT%TZ; tail -qn 2 $RUN/runner*.out
for t in $(ls *.log | sed 's/_w[0-9]*.log//' | sort -u); do
  echo "$t: done $(cat ${t}_w*.log | grep '^lam=' | grep -vc 'NOT CHECKED')  notchecked $(cat ${t}_w*.log | grep -c 'NOT CHECKED (MAXFLOPS')  maxsecs $(cat ${t}_w*.log | grep '^lam=' | sed 's/.*(\([0-9.]*\)s).*/\1/' | sort -n | tail -n 1)"
done
echo "HITS: $(cat *.log | grep -c SEPARATES)"; cat *.log | grep SEPARATES | head
pgrep -fc "sweep_fast.py 4,5,5 11" ; free -g | sed -n 2p; dmesg 2>/dev/null | grep -i -c "killed process"
