# v455d9restb: 455 (C^4 x C^5 x C^5, rank 8 vs 9) degree 9 V-stack pass, remainder, odd half

Scope: VN (U = full multiplicity space on the source side, all three directions) for the g >= 2 components at d = 9
that v455a/b/c did not finish: 1187 of 2294 (list ../v455d9rest_common/remaining.txt, built by v455d9resta from the
v455a/b/c logs; my own independent build gave the same 1187).  This agent: the 593 components of
../v455d9rest_common/remaining_odd.txt (odd positions of the cost-ordered remaining list), cheapest first.
Seed 5, p = 524287, same tensors / points / fillings as sweep_fast.py with ONLYV=1 MAXTRYMULT=20 VSAT=1 POOLMULT=5.

Code: sweep_rest.py = isotypic_flattenings/sweep_fast.py with a new V-stack block (the component random stream is
untouched, so the fillings and points are those of sweep_fast.py):
* saturation of the rank-8 stack is tested after need and need + 1 fillings, then once with all g (v455b's suggestion);
* ranks with fastrank.lu_rank (copy of big455/fastrank.py);
* a g-stack much taller than wide is folded on the fly into S = sum_j R_j F_j (K x K, random R_j);
* two memory lock files (a direction with 16 K^2 bytes > 1.2 GB takes one, > 4 GB both).
Result lines have the format of sweep_fast.py (VN:a/b = rank on the rank-8 / rank-9 tensor; xN:m/m = closed by
saturation after m fillings, rank 9 not evaluated).  '#partial' checkpoints of v455a/b/c are resumed.

Calibration (2026-12-27, logs/cal*.log): 444 d=9 ((6,3),(6,1,1,1),(6,1,1,1)) V1 464/476 reproduced (ranks 6,7);
455 d=9 ((6,3),(3,3,2,1),(3,2,2,1,1)) V1 2380/2380, ((6,2,1),(3,2,2,1,1),(3,2,2,1,1)) V1 1695/1695,
((3,2,2,2),(6,1,1,1),(4,3,1,1)) V2 1210/1210 V3 1570/1570: all equal to the v455b log, 2.1x / 2.0x / 3.2x faster.

Restart (needs pip install numpy sympy opt_einsum; resumes from logs/ here and from the v455a/b/c logs):
    bash separator_search/v455d9restb/launch.sh        # 4 workers, live logs in /home/user/run/logs (outside git)
    bash separator_search/v455d9restb/sync.sh          # copy logs here, refresh this file, commit, push
Keep the session turn open with tick.sh (foreground waits): the container stops soon after a turn ends.

Started 2026-12-27 20:13 UTC.

## Progress (report.py, 2026-12-27 19:57 UTC)
```
components done 16, core-h 0.1, HITS 0
0
unsaturated directions (equal ranks unless listed as HIT): 1
   V2:175/175 lam=((3, 2, 2, 2), (5, 3, 1), (5, 1, 1, 1, 1)) g=2 dims=(4, 2430, 70)
```
