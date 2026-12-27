#!/bin/bash
# sync.sh "msg" -- copy finished/running logs into logs/ and push to claude/project-thread-f3jfns
RUN=${RUN:-/home/user/run}; HERE=$(cd $(dirname $0) && pwd); ROOT=$(cd $HERE/../.. && pwd)
mkdir -p $HERE/logs; cp $RUN/logs/c_*.log $RUN/runner.log $HERE/logs/ 2>/dev/null
cd $ROOT && git add separator_search/c455d11 && git commit -qm "c455d11: ${1:-progress}

Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_01R4BanyAw5j8Un8vbyxKanr"
for i in 1 2 3 4; do git pull -q --rebase origin claude/project-thread-f3jfns && git push -q origin HEAD:claude/project-thread-f3jfns && break; sleep $((i*10)); done
git log --oneline -1
