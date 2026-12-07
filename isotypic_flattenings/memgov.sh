#!/bin/bash
# Memory governor for the KWEDGE workers (added 2026-12-06 after the first OOM kill: the Bash tool's processes
# live in a memory cgroup with a 13.35 GiB limit, while `free` shows the 15 GiB machine). Reads the workers'
# own memcg usage and limit; pauses (SIGSTOP) the SMALLEST running worker (changed 2026-12-07 09:25: a worker already holding its ~3 GB flattening is at its plateau and frees it when its rank or component ends, while a light worker is the one that can still grow by 3 GB and cause the OOM kill) when usage exceeds limit-HIGAP and
# resumes (SIGCONT) the longest-paused one when it drops below limit-LOGAP. Never more than MAXP paused,
# never fewer than 2 running. Usage: nohup ./memgov.sh >> live/governor.log 2>&1 &   (pid in live/governor.pid)
HIGAP=${HIGAP:-1536}; LOGAP=${LOGAP:-3584}; MAXP=${MAXP:-4}; INT=${INT:-20}
echo $$ > live/governor.pid
declare -A since
usage() {   # MiB used by the workers' memory cgroup (falls back to `free`), and its limit
  local w cg; w=$(pgrep -f '^python3 -u koszul_fast' | head -1)
  cg=$( [ -n "$w" ] && grep ':memory:' /proc/$w/cgroup 2>/dev/null | cut -d: -f3 )
  if [ -n "$cg" ] && [ -r "/sys/fs/cgroup/memory$cg/memory.usage_in_bytes" ]; then
    echo "$(( $(cat /sys/fs/cgroup/memory$cg/memory.usage_in_bytes) / 1048576 )) $(( $(cat /sys/fs/cgroup/memory$cg/memory.limit_in_bytes) / 1048576 ))"
  else free -m | awk 'NR==2{print $3, $2}'; fi
}
echo "$(date -u +'%F %T') START pid $$ usage/limit $(usage) MiB, HIGAP $HIGAP LOGAP $LOGAP MAXP $MAXP"
while true; do
  read -r used limit < <(usage); [ "$limit" -gt 1000000 ] && limit=16087
  hi=$((limit - HIGAP)); lo=$((limit - LOGAP))
  mapfile -t ws < <(pgrep -f '^python3 -u koszul_fast')
  running=(); paused=()
  for p in "${ws[@]}"; do s=$(ps -o stat= -p "$p" 2>/dev/null); case "$s" in T*) paused+=("$p");; "") ;; *) running+=("$p");; esac; done
  if [ "$used" -ge "$hi" ] && [ ${#paused[@]} -lt "$MAXP" ] && [ ${#running[@]} -gt 2 ]; then
    big=$(for p in "${running[@]}"; do echo "$(ps -o rss= -p "$p") $p"; done | sort -n | head -1 | awk '{print $2}')
    if kill -STOP "$big"; then since[$big]=$(date +%s); echo "$(date -u +'%F %T') PAUSE pid $big rss $(ps -o rss= -p "$big" | awk '{printf "%.1fG",$1/1048576}') used ${used}/${limit}MiB running ${#running[@]} paused $((${#paused[@]}+1))"; fi
  elif [ "$used" -le "$lo" ] && [ ${#paused[@]} -gt 0 ]; then
    old=$(for p in "${paused[@]}"; do echo "${since[$p]:-0} $p"; done | sort -n | head -1 | awk '{print $2}')
    if kill -CONT "$old"; then unset "since[$old]"; echo "$(date -u +'%F %T') RESUME pid $old used ${used}/${limit}MiB paused $((${#paused[@]}-1))"; fi
  fi
  sleep "$INT"
done
