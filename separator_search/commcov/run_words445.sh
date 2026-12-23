#!/bin/sh
cd /home/user/commcov/separator_search/commcov
export OPENBLAS_NUM_THREADS=1
for w in CC XX CX XXX XCX; do
  [ -f /home/user/commcov_logs/w445_$w.done ] && continue
  python3 wordscan.py $w --n 4 --nL 4 --rs 6,7,8 --cap 3000 --dpmax 1 --dpM 1 --maxmasks 4 > /home/user/commcov_logs/w445_$w.log 2>&1 && touch /home/user/commcov_logs/w445_$w.done
done
./run_words.sh
