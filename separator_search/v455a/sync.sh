#!/bin/bash
# copy the live logs into the repo, refresh STATUS.md, commit, pull --rebase, push (no autostash: the tree is clean)
HERE=$(cd "$(dirname "$0")" && pwd); L=${V455A_LIVE:-/home/user/v455a_live}
cp -p "$L"/* "$HERE/logs/" && python3 "$HERE/report.py" > /dev/null
cd "$HERE/../.." && git add separator_search/v455a && git commit -qm "v455a: 455 d=9 V-stack slices 0,3,6,9 status + logs $(date -u +%Y-%m-%dT%H:%MZ)

Co-Authored-By: Claude <noreply@anthropic.com>"
for i in 1 2 3 4; do git pull -q --rebase origin claude/project-thread-f3jfns && git push -q origin claude/project-thread-f3jfns && break; sleep $((i*5)); done
git log --oneline -1; git status --short | head -3
