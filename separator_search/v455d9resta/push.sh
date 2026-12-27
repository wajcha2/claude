#!/bin/bash
# sync logs, refresh the Progress section of STATUS.md, commit this directory and push (run from anywhere)
cd /home/user/claude || exit 1
D=separator_search/v455d9resta
bash $D/sync.sh > /dev/null; python3 $D/report.py > /tmp/v455r_rep.txt
python3 - <<PY
s = open('$D/STATUS.md').read().split('## Progress')[0]
open('$D/STATUS.md', 'w').write(s + '## Progress ($(date -u +%FT%RZ))\n\n' + open('/tmp/v455r_rep.txt').read())
PY
git add $D && git commit -q -m "v455d9resta: progress $(head -1 /tmp/v455r_rep.txt)

Co-Authored-By: Claude <noreply@anthropic.com>"
for i in 1 2 3 4; do git pull -q --rebase origin claude/project-thread-f3jfns && git push -q origin f3:claude/project-thread-f3jfns && break; sleep $((i*5)); done
head -2 /tmp/v455r_rep.txt; git ls-remote origin claude/project-thread-f3jfns | cut -c1-8; git rev-parse --short HEAD
