#!/bin/bash
sleep ${1:-570}
cd /home/user/work/logs
echo "$(date -u +%H:%M) hits: $(grep -h 'SEPARATES' A*.log B*.log 2>/dev/null | wc -l)"; grep -h 'SEPARATES' A*.log B*.log 2>/dev/null | head -5
echo "done: $(grep -l 'FOUND (printed' A*.log B*.log 2>/dev/null | wc -l)"
for f in $(ps -eo args | grep kcs.py | grep -v grep | awk '{for(i=1;i<=NF;i++) if($i=="--key") print $(i+1)}'); do echo -n "$f "; done; echo
for f in $(ls -t A*_part*.log B*_part*.log | head -4); do echo "$f $(grep -c '#   flats' $f) flats $(grep -c '#   basis' $f) bases"; done
grep -h "^fam" A*.log B*.log | cut -c1-170 | tail -${2:-3}
