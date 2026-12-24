#!/bin/bash
# keep worker $1 running in chunks
for i in $(seq 1 30); do /home/user/kzrun/run.sh w$1 /home/user/kzrun/q$1.txt; grep -q "^#END" /home/user/kzrun/w$1.log && [ $(grep -c "^#END" /home/user/kzrun/w$1.log) -ge $(tr ';' '\n' < /home/user/kzrun/q$1.txt | wc -l) ] && break; done
