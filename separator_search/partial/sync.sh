#!/bin/bash
# copy live logs into the repo, commit and push (only this directory)
RUN=${RUN:-/home/user/partial_run}
cd /home/user/partial/separator_search/partial
cp $RUN/logs/* logs/
python3 summarize.py > summary.txt
git add -A . && git commit -qm "partial: logs + summary $(date -u +%FT%TZ)

Co-Authored-By: Claude <noreply@anthropic.com>"
for i in 1 2 3 4; do git pull -q --rebase --autostash && git push -q origin HEAD:claude/project-thread-f3jfns && break; sleep 20; done
git log --oneline | head -1
