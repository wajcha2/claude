#!/bin/bash
# refresh STATUS.md, copy this directory into a separate worktree, commit, pull --rebase, push
D=/home/user/run/v455d10b; W=/home/user/pushwt; B=claude/project-thread-f3jfns
cd $D && python3 report.py | head -3
[ -d $W ] || git -C /home/user/claude worktree add -f --detach $W >/dev/null 2>&1
cd $W && git fetch -q origin $B && git reset -q --hard FETCH_HEAD
mkdir -p separator_search/v455d10b/logs
cp -p $D/{STATUS.md,run.sh,st.sh,tick.sh,push.sh,report.py,sweep_v10.py,fastrank.py,runner.log} separator_search/v455d10b/
cp -p $D/logs/*.log $D/logs/*.err separator_search/v455d10b/logs/
git add separator_search/v455d10b && git commit -q -m "v455d10b: logs + status $(date -u +%FT%TZ)

Co-Authored-By: Claude <noreply@anthropic.com>"
for i in 1 2 3 4; do git push -q origin HEAD:$B && break; sleep $((4*i)); git pull -q --rebase origin $B; done
git log --oneline -1; git status -sb | head -1
