#!/bin/bash
# commit separator_search/specialU (claims ignored), merge the remote branch (other agents only touch their own
# directories, so running workers' logs do not block the merge) and push (retries)
cd "$(dirname "$0")"
B=claude/project-thread-f3jfns
git add -A . && git commit -qm "${1:-specialU: status + logs $(date -u +%FT%H:%MZ)}

Co-Authored-By: Claude <noreply@anthropic.com>"
for i in 1 2 3 4; do
  git fetch -q origin $B && git merge -q --no-edit origin/$B && git push -q origin HEAD:$B && { git log --oneline -1; break; }
  sleep $((i*15))
done
