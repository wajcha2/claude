#!/bin/bash
# commit + push this directory (retry on network errors)
cd "$(dirname "$0")/../.." && cp -a /home/user/work/s555a_live/logs/. separator_search/s555a/logs/ && git add separator_search/s555a && git commit -qm "s555a: logs $(date -u +%FT%H:%MZ), $(grep -h '^lam=' separator_search/s555a/logs/d9*_part*.log | wc -l) components

Co-Authored-By: Claude <noreply@anthropic.com>"
for i in 1 2 3 4; do git pull -q --rebase origin claude/project-thread-f3jfns && git push -q origin HEAD:claude/project-thread-f3jfns && { echo pushed; exit 0; }; sleep $((i*5)); done; echo PUSH FAILED
