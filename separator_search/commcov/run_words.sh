#!/bin/sh
# chain of word scans (555), one process
cd /home/user/commcov/separator_search/commcov
export OPENBLAS_NUM_THREADS=1
for w in XX CX XC XXX CC XCX; do
  [ -f /home/user/commcov_logs/word_$w.done ] && continue
  python3 wordscan.py $w --rs 8,9,10 --dpmax 1 --dpM 1 --maxmasks 4 > /home/user/commcov_logs/word_$w.log 2>&1 && touch /home/user/commcov_logs/word_$w.done
done
