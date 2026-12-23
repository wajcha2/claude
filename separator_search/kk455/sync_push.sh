#!/bin/sh
# copy run logs into the repo directory, commit and push (agent kk455)
cd /home/user/kk455/separator_search/kk455
cp /home/user/kk455_runs/logs/*.log /home/user/kk455_runs/logs/run455.out logs/ 2>/dev/null
python3 summ.py logs/s4*.log > logs/SUMMARY.txt 2>&1
cd /home/user/kk455
git add separator_search/kk455
git commit -qm "kk455: KK of stacked isotypic tensors - status + logs $(date -u +%FT%TZ)

Co-Authored-By: Claude <noreply@anthropic.com>"
for i in 1 2 3 4; do git pull -q --rebase && git push -q origin claude/project-thread-f3jfns && break; sleep 10; done
git log --oneline -1
