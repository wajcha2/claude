#!/bin/bash
# refresh the results summary and push this directory
cd "$(dirname "$0")"; mkdir -p logs; cp ${LOGDIR:-/home/user/work/s555b_logs}/* logs/; python3 summarize.py > SUMMARY.txt
cd ../.. && git add separator_search/s555b && git commit -q -m "s555b: 555 d=9 logs $(date -u +%FT%H:%MZ) ($(head -1 separator_search/s555b/SUMMARY.txt))

Co-Authored-By: Claude <noreply@anthropic.com>"
for i in 1 2 3 4; do git pull -q --rebase origin claude/project-thread-f3jfns && git push -q origin HEAD:claude/project-thread-f3jfns && break; sleep $((i*5)); done
git log --oneline -1
