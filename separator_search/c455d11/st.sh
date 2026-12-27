#!/bin/bash
# st.sh -- status: finished groups, hits, running jobs
RUN=${RUN:-/home/user/run}
echo "GROUP lines: $(cat $RUN/logs/c_*.log 2>/dev/null | grep -c '^GROUP')  separations: $(cat $RUN/logs/c_*.log 2>/dev/null | grep -c SEPARATES)"
grep -h SEPARATES $RUN/logs/c_*.log 2>/dev/null | head
grep -h "dropped" $RUN/logs/c_*.log 2>/dev/null | head
tail -4 $RUN/runner.log; ps aux | grep -c "[c]ombo.py"; free -g | head -2
