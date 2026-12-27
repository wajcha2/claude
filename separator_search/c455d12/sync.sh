#!/bin/bash
# copy finished job logs and the summary into the repo dir
cd /home/user/c12 && cp logs/[AB]_*.log logs/worker.log /home/user/repo/separator_search/c455d12/logs/ 2>/dev/null
python3 summ12.py > /home/user/repo/separator_search/c455d12/summary.txt
