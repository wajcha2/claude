#!/bin/bash
# checkin.sh : relaunch missing workers, refresh STATUS.md, commit and push this directory
D=$(cd "$(dirname "$0")" && pwd); cd $D
mkdir -p logs; cp -u /home/user/v455d10c_run/logs/* logs/ 2>/dev/null
sed -i '/^## Progress/q' STATUS.md
{ echo; date -u +"%Y-%m-%d %H:%M UTC"; echo '```'; python3 report.py | cut -c1-240; echo '```'; } >> STATUS.md
git add -A . && git commit -q -m "v455d10c: 455 d=10 V-stack slices 2,5,8,11 status + logs $(date -u +%FT%H:%MZ)

Co-Authored-By: Claude <noreply@anthropic.com>" 
# the rebase can delete and recreate this directory: run git from the repository root
T=$(git rev-parse --show-toplevel); cd /
for i in 1 2 3 4; do git -C $T pull -q --rebase origin claude/project-thread-f3jfns && git -C $T push -q origin HEAD:claude/project-thread-f3jfns && break; sleep $((i*5)); done
git -C $T log --oneline | head -1
