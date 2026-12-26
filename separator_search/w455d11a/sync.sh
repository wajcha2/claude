#!/bin/bash
# copy live logs into the repo dir, commit only this directory, rebase, push (never stash: logs are outside the tree)
RUN=${RUN:-/home/user/run}; HERE=$(cd "$(dirname "$0")" && pwd); cd $HERE
mkdir -p logs; cp $RUN/logs/*.log logs/ 2>/dev/null; cp $RUN/runner*.out logs/ 2>/dev/null
cd $HERE/../.. && git add -A separator_search/w455d11a && git commit -q -m "w455d11a: ${1:-logs} $(date -u +%H:%MZ)

Co-Authored-By: Claude <noreply@anthropic.com>"
for i in 1 2 3 4; do git pull -q --rebase origin claude/project-thread-f3jfns && git push -q origin HEAD:claude/project-thread-f3jfns && break; sleep $((i*5)); done
git log --oneline -1
