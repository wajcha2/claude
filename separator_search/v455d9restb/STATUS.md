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

Started 2026-12-27 19:57 UTC.

## Progress (report.py, 2026-12-27 21:50 UTC)
```
components done 188, core-h 7.0, HITS 0
0
unsaturated directions (equal ranks unless listed as HIT): 70
   V3:780/780 lam=((3, 2, 2, 2), (5, 3, 1), (4, 2, 1, 1, 1)) g=8 dims=(4, 2430, 105)
   V3:7595/7595 lam=((4, 3, 1, 1), (6, 1, 1, 1), (4, 3, 2)) g=7 dims=(60, 560, 1120)
   V3:570/570 lam=((3, 2, 2, 2), (5, 2, 2), (4, 2, 1, 1, 1)) g=6 dims=(4, 1200, 105)
   V3:4240/4240 lam=((3, 2, 2, 2), (5, 2, 2), (4, 3, 1, 1)) g=6 dims=(4, 1200, 720)
   V3:4000/4000 lam=((3, 2, 2, 2), (5, 2, 2), (5, 2, 2)) g=4 dims=(4, 1200, 1200)
   V3:3990/3990 lam=((5, 2, 2), (5, 1, 1, 1, 1), (4, 3, 2)) g=4 dims=(160, 70, 1120)
   V3:3920/3920 lam=((3, 2, 2, 2), (5, 2, 2), (4, 3, 2)) g=4 dims=(4, 1200, 1120)
   V3:3240/3240 lam=((4, 4, 1), (5, 1, 1, 1, 1), (4, 3, 2)) g=3 dims=(140, 70, 1120)
   V3:3220/3220 lam=((4, 3, 1, 1), (5, 1, 1, 1, 1), (4, 3, 2)) g=8 dims=(60, 70, 1120)
   V3:2775/2775 lam=((3, 3, 2, 1), (6, 1, 1, 1), (5, 2, 2)) g=3 dims=(20, 560, 1200)
   V3:2025/2025 lam=((4, 2, 2, 1), (5, 1, 1, 1, 1), (4, 3, 2)) g=8 dims=(36, 70, 1120)
   V2:875/875 lam=((3, 2, 2, 2), (7, 2), (4, 2, 2, 1)) g=2 dims=(4, 2475, 480)
   V2:875/875 lam=((3, 2, 2, 2), (7, 2), (3, 3, 2, 1)) g=2 dims=(4, 2475, 280)
   V2:840/840 lam=((4, 3, 1, 1), (7, 2), (3, 2, 2, 1, 1)) g=2 dims=(60, 2475, 45)
   V2:820/820 lam=((4, 2, 2, 1), (7, 2), (3, 3, 1, 1, 1)) g=2 dims=(36, 2475, 50)
   V2:820/820 lam=((3, 3, 2, 1), (7, 2), (4, 2, 1, 1, 1)) g=2 dims=(20, 2475, 105)
   V2:820/820 lam=((3, 3, 2, 1), (7, 1, 1), (4, 2, 1, 1, 1)) g=2 dims=(20, 1540, 105)
   V2:7700/7700 lam=((6, 2, 1), (4, 3, 2), (4, 2, 1, 1, 1)) g=7 dims=(420, 1120, 105)
   V2:750/750 lam=((4, 2, 2, 1), (7, 1, 1), (3, 2, 2, 1, 1)) g=3 dims=(36, 1540, 45)
   V2:700/700 lam=((4, 3, 1, 1), (7, 1, 1), (3, 3, 1, 1, 1)) g=2 dims=(60, 1540, 50)
   V2:6950/6950 lam=((4, 3, 1, 1), (5, 4), (4, 2, 2, 1)) g=5 dims=(60, 1470, 480)
   V2:620/620 lam=((5, 2, 1, 1), (6, 3), (3, 3, 1, 1, 1)) g=2 dims=(84, 2400, 50)
   V2:620/620 lam=((4, 3, 1, 1), (6, 3), (5, 1, 1, 1, 1)) g=2 dims=(60, 2400, 70)
   V2:600/600 lam=((3, 3, 2, 1), (7, 2), (3, 3, 1, 1, 1)) g=2 dims=(20, 2475, 50)
   V2:600/600 lam=((3, 3, 2, 1), (6, 3), (3, 3, 1, 1, 1)) g=3 dims=(20, 2400, 50)
   V2:5615/5615 lam=((5, 2, 1, 1), (4, 3, 2), (3, 2, 2, 2)) g=7 dims=(84, 1120, 70)
   V2:5480/5480 lam=((4, 2, 2, 1), (5, 4), (3, 3, 2, 1)) g=4 dims=(36, 1470, 280)
   V2:5480/5480 lam=((3, 3, 2, 1), (5, 4), (4, 3, 1, 1)) g=4 dims=(20, 1470, 720)
   V2:5480/5480 lam=((3, 3, 2, 1), (5, 4), (4, 2, 2, 1)) g=4 dims=(20, 1470, 480)
   V2:4600/4600 lam=((4, 4, 1), (5, 2, 2), (3, 3, 1, 1, 1)) g=4 dims=(140, 1200, 50)
   V2:4575/4575 lam=((4, 3, 1, 1), (7, 1, 1), (4, 3, 1, 1)) g=4 dims=(60, 1540, 720)
   V2:4315/4315 lam=((4, 2, 2, 1), (7, 1, 1), (4, 2, 2, 1)) g=4 dims=(36, 1540, 480)
   V2:4050/4050 lam=((5, 2, 2), (5, 2, 2), (5, 1, 1, 1, 1)) g=4 dims=(160, 1200, 70)
   V2:4000/4000 lam=((3, 2, 2, 2), (5, 2, 2), (5, 2, 2)) g=4 dims=(4, 1200, 1200)
   V2:4000/4000 lam=((3, 2, 2, 2), (5, 2, 2), (4, 3, 2)) g=4 dims=(4, 1200, 1120)
   V2:3975/3975 lam=((5, 2, 1, 1), (5, 2, 2), (3, 2, 2, 2)) g=4 dims=(84, 1200, 70)
   V2:3900/3900 lam=((4, 3, 1, 1), (5, 2, 2), (3, 2, 2, 2)) g=6 dims=(60, 1200, 70)
   V2:375/375 lam=((3, 2, 2, 2), (5, 2, 2), (4, 2, 1, 1, 1)) g=6 dims=(4, 1200, 105)
   V2:3485/3485 lam=((4, 2, 2, 1), (7, 1, 1), (3, 3, 2, 1)) g=4 dims=(36, 1540, 280)
   V2:3275/3275 lam=((4, 3, 1, 1), (6, 3), (6, 1, 1, 1)) g=2 dims=(60, 2400, 560)
   V2:3170/3170 lam=((3, 3, 2, 1), (5, 4), (3, 3, 2, 1)) g=3 dims=(20, 1470, 280)
   V2:3035/3035 lam=((4, 3, 1, 1), (7, 1, 1), (3, 3, 2, 1)) g=3 dims=(60, 1540, 280)
   V2:3035/3035 lam=((4, 2, 2, 1), (7, 1, 1), (5, 2, 1, 1)) g=3 dims=(36, 1540, 945)
   V2:3035/3035 lam=((3, 3, 2, 1), (7, 1, 1), (4, 3, 1, 1)) g=3 dims=(20, 1540, 720)
   V2:2775/2775 lam=((6, 1, 1, 1), (5, 2, 2), (3, 3, 2, 1)) g=3 dims=(56, 1200, 280)
   V2:2670/2670 lam=((6, 1, 1, 1), (4, 3, 2), (4, 2, 1, 1, 1)) g=4 dims=(56, 1120, 105)
   V2:2600/2600 lam=((5, 3, 1), (6, 3), (4, 2, 1, 1, 1)) g=2 dims=(360, 2400, 105)
   V2:2600/2600 lam=((5, 2, 2), (6, 3), (4, 2, 1, 1, 1)) g=2 dims=(160, 2400, 105)
   V2:2600/2600 lam=((4, 3, 2), (6, 3), (3, 3, 1, 1, 1)) g=2 dims=(140, 2400, 50)
   V2:2585/2585 lam=((6, 1, 1, 1), (7, 1, 1), (5, 2, 1, 1)) g=2 dims=(56, 1540, 945)
   V2:2585/2585 lam=((5, 2, 1, 1), (7, 1, 1), (6, 1, 1, 1)) g=2 dims=(84, 1540, 560)
   V2:2480/2480 lam=((4, 3, 1, 1), (5, 4), (4, 2, 1, 1, 1)) g=5 dims=(60, 1470, 105)
   V2:2345/2345 lam=((3, 2, 2, 2), (5, 4), (4, 3, 2)) g=2 dims=(4, 1470, 1120)
   V2:2200/2200 lam=((4, 4, 1), (5, 2, 2), (5, 1, 1, 1, 1)) g=2 dims=(140, 1200, 70)
   V2:2100/2100 lam=((4, 2, 2, 1), (5, 4), (4, 2, 1, 1, 1)) g=5 dims=(36, 1470, 105)
   V2:2000/2000 lam=((4, 3, 1, 1), (5, 4), (3, 2, 2, 1, 1)) g=4 dims=(60, 1470, 45)
   V2:1875/1875 lam=((4, 2, 2, 1), (5, 2, 2), (5, 1, 1, 1, 1)) g=5 dims=(36, 1200, 70)
   V2:175/175 lam=((3, 2, 2, 2), (5, 3, 1), (5, 1, 1, 1, 1)) g=2 dims=(4, 2430, 70)
   V2:1680/1680 lam=((6, 1, 1, 1), (4, 3, 2), (3, 2, 2, 1, 1)) g=3 dims=(56, 1120, 45)
   V2:1400/1400 lam=((6, 1, 1, 1), (5, 3, 1), (3, 3, 1, 1, 1)) g=2 dims=(56, 2430, 50)
```
