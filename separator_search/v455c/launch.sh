#!/bin/bash
# launch.sh : (re)start the four slice workers that are not running
D=$(cd "$(dirname "$0")" && pwd)
for k in 2 5 8 11; do
  pgrep -f "worker.sh $k\$" > /dev/null || setsid nohup bash $D/worker.sh $k > /dev/null 2>&1 < /dev/null &
done > /dev/null 2>&1
