#!/bin/bash
sleep 120
while pgrep -f "chain.sh" >/dev/null || pgrep -f "runner.sh jobs" >/dev/null; do sleep 30; done
NODEFER=1 ./runner.sh jobs3.txt 2
