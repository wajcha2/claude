#!/bin/bash
# copy live logs into the git tree and print a summary
HERE=$(cd "$(dirname "$0")" && pwd); L=${V455R_LIVE:-/home/user/run/logs}; mkdir -p "$HERE/logs"
cp -p "$L"/d9V_w*.log "$L"/d9V_w*.err "$HERE/logs/" 2>/dev/null
cat "$HERE"/logs/d9V_w*.log | grep -c "^lam=" | sed 's/^/done: /'
grep -h "SEPARATES" "$HERE"/logs/d9V_w*.log | cut -c1-300
