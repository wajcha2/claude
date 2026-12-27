#!/bin/bash
while pgrep -f "runner.sh jobs1" >/dev/null; do sleep 30; done
./runner.sh jobs2.txt 4
