#!/bin/bash
# foreground wait (keeps the session busy so the container is not suspended) + one-line status
here=$(cd "$(dirname "$0")" && pwd); cd ${LOGDIR:-/home/user/work/s555b_logs}
sleep ${1:-570}
echo "$(date -u +%H:%M) procs=$(pgrep -fc 'sweep_fast.py 5 9') watch=$(pgrep -fc watch.sh) done newV=$(cat k*_new.log | grep -c "^lam=") noV=$(cat k*_noV.log | grep -c "^lam=") V=$(cat k*_V.log 2>/dev/null | grep -c "^lam=") hits=$(cat *.log | grep -c SEPARATES) freeG=$(free -g | awk 'NR==2{print $7}') oom=$(dmesg 2>/dev/null | grep -ci 'killed process')"
