#!/bin/bash
# runner.sh jobsfile [P]
tr '\n' '\0' < "$1" | xargs -0 -P ${2:-4} -n 1 /home/user/work/runjob.sh
echo "RUNNER DONE $1 $(date -u)" >> /home/user/work/logs/done.txt
