#!/bin/bash
# keeps the 4 chains alive (relaunch with setsid if dead) and syncs logs/checkpoints to the project folder; runs ~110 min
cd /home/user/ks
mkdir -p pids /mnt/project-files/kstack/
for i in $(seq 1 23); do
  for c in "chain455.sh 0" "chain455.sh 1" "chain555.sh 0" "chain555.sh 1"; do
    f=pids/$(echo $c | tr ' ' _)
    if [ ! -f $f ] || ! kill -0 $(cat $f) 2>/dev/null; then
      if ! grep -q "ALLDONE" $f.done 2>/dev/null; then
        setsid nohup bash -c "./$c; echo ALLDONE > $f.done" > /dev/null 2>&1 &
        echo $! > $f; echo "$(date -u +%FT%TZ) launched $c pid $!" >> watch.log
      fi
    fi
  done
  cp -r logs ck watch.log *.sh *.txt /mnt/project-files/kstack/ 2>/dev/null
  sleep 300
done
