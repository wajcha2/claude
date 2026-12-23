# s555b: 555 (C^5, rank 9 vs 10) degree 9 full sweep, slices k = 1,3,5,7 of 8
Scope: lists in ../s555_common/ (only_d9_promV_k<k>: V only; only_d9_new_k<k>: gN + HN + VN, three directions),
stages promV, then MAXDIM 400, 1000, 3000. sweep_fast.py, seed 5, p = 524287.

- 2026-12-23 08:17Z calibration: `ONLY=cal.txt python3 sweep_fast.py 4 8 6,7 5 0 1` on ((6,2),(3,2,2,1),(3,2,2,1)):
  H1 304/309, V1 225/225, g1 225/225 (2.7 s) -- the known 444 hit reproduced.
- 08:18Z workers started (one per core). Logs: logs/k<k>_promV.log, logs/k<k>_new.log (stderr logs/k<k>.err).
- Hits: none so far.

Restart (resumes from the logs): run `bash separator_search/s555b/watch.sh 6600` (relaunches `run_k.sh <k>` for
k = 1,3,5,7 when not running). Needs `pip install numpy sympy opt_einsum`.
