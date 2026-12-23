#!/bin/bash
cd "$(dirname "$0")"
while pgrep -f "spline.py 5 9 9" >/dev/null; do sleep 30; done
ONLY=only555_d10.txt NOGENHV=1 STACKGB=0 ./run.sh 5 10 9 s555_d10 1 0
