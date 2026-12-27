#!/bin/bash
# rerun failed jobs (no FOUND line, not running) from jobs1/jobs2
cd /home/user/work; > jobs_retry.txt
for n in $(grep "rc=1" logs/done.txt | awk '{print $1}' | sort -u); do
  grep -q "^FOUND" logs/$n.log 2>/dev/null && continue
  rm -rf locks/$n; grep -hF "$n|" jobs1.txt jobs2.txt >> jobs_retry.txt
done
wc -l < jobs_retry.txt
NODEFER=1 setsid nohup ./runner.sh jobs_retry.txt 1 > /dev/null 2>&1 < /dev/null &
