#!/bin/bash
# copy live logs into the repo dir, refresh STATUS.md progress, commit and push (worktree /home/user/camp)
D=/home/user/camp/separator_search/v455d10a; cd $D; mkdir -p logs; cp /home/user/run/logs/* logs/ 2>/dev/null; cp /home/user/run/cal/cal8.log /home/user/run/cal/cal9.log logs/ 2>/dev/null
{ cat STATUS_head.md; echo; echo "## Progress ($(date -u +%FT%TZ))"; echo '```'; python3 report.py; echo '```'; } > STATUS.md
cd /home/user/camp && git add separator_search/v455d10a && git commit -qm "v455d10a: progress $(date -u +%FT%TZ)

Co-Authored-By: Claude <noreply@anthropic.com>"
for i in 1 2 3 4; do git pull -q --rebase origin claude/project-thread-f3jfns && git push -q origin HEAD:claude/project-thread-f3jfns && break; sleep $((i*5)); done; git log --oneline -1
