#!/bin/bash
# sync.sh : copy the live logs here, refresh the progress block of STATUS.md, commit this directory and push
D=$(cd "$(dirname "$0")" && pwd); cd $D
cp -u /home/user/run/logs/rest_w* logs/ 2>/dev/null
python3 - <<'PY'
import subprocess, time, re
s = open('STATUS.md').read()
rep = subprocess.run(['python3', 'report.py'], capture_output=True, text=True).stdout
s = s.split('## Progress')[0] + '## Progress (report.py, %s)\n```\n%s```\n' % (time.strftime('%Y-%m-%d %H:%M UTC', time.gmtime()), rep)
open('STATUS.md', 'w').write(s)
PY
cd $D/../.. && git add separator_search/v455d9restb && git commit -qm "v455d9restb: ${1:-progress} (455 d=9 V-stack remainder, odd half)

Co-Authored-By: Claude <noreply@anthropic.com>" 
for i in 1 2 3 4; do git pull -q --rebase origin claude/project-thread-f3jfns && git push -q origin HEAD:claude/project-thread-f3jfns && echo pushed && break; sleep $((i*5)); done
