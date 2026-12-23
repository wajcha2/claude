#!/bin/bash
# commit everything in separator_search/specialU and push to claude/project-thread-f3jfns (retries)
cd "$(dirname "$0")"
git add -A . && git commit -qm "${1:-specialU: status + logs $(date -u +%FT%H:%MZ)}

Co-Authored-By: Claude <noreply@anthropic.com>"
cd ../..
for i in 1 2 3 4; do
  git stash -q --include-untracked -- separator_search/specialU/logs 2>/dev/null
  git pull -q --rebase origin claude/project-thread-f3jfns && git push -q origin HEAD:claude/project-thread-f3jfns && ok=1
  git stash pop -q 2>/dev/null
  [ -n "$ok" ] && break; sleep $((i*10))
done
git log --oneline -1
