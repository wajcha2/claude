#!/bin/bash
# sync.sh "<commit message>": copy logs from the run dir into the repo (result lines only + stderr tails) and push
RUN=${RUN:-/home/user/run}; HERE=$(cd "$(dirname "$0")" && pwd); cd $HERE; mkdir -p logs
for f in $RUN/logs/*.log; do grep -v '^#partial' $f > logs/$(basename $f); done
cd $(git rev-parse --show-toplevel)
git add separator_search/w455d11b && git commit -qm "$1

Co-Authored-By: Claude <noreply@anthropic.com>"
for i in 1 2 3 4; do git pull -q --rebase origin claude/project-thread-f3jfns && git push -q origin HEAD:claude/project-thread-f3jfns && echo pushed && break; sleep $((i*5)); done
