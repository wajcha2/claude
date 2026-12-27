# v455d10a: 455 (C^4 x C^5 x C^5, rank 8 vs 9) degree 10 V-stack pass, slices 0, 3, 6, 9 of 12

Scope: VN only (U = full multiplicity space on the source side) for the g >= 2 components at d = 10 (5496 components,
458 per slice; SLICE=k/12 = positions k mod 12 of the cost-sorted list; v455d10b = 1,4,7,10, v455d10c = 2,5,8,11).
Seed 5, p = 524287, stages MAXDIM 400, 1000, 3000, cheapest first. MAXTRYMULT=20; a line with span < g counts as not done.

Code: `sweep_v.py` = isotypic_flattenings/sweep_fast.py (ONLYV VSAT POOLMULT MAXTRYMULT SLICE as before) with
* the V-stack never materialised: each flattening is folded into A = sum_j R_j F_j, R_j random (K+8) x N1 from a separate
  generator (component random stream untouched), rank by `fastrank.lu_rank` (exact blocked LU mod p, from big455);
* saturation of the rank-8 stack tested only after need, need+1 and all g fillings;
* PREPROBE=1 (idea of v455d10c): a candidate filling is first evaluated at one probe point;
* best_path: for probes, a quick size-minimising RandomGreedy search before the DynamicProgramming fallback.
  Test component ((4,2,2,2),(5,2,1,1,1),(2,2,2,2,2)): 511 s -> 169 s (PREPROBE) -> 67 s, same ranks.

Calibration (2026-12-27, logs/cal*.log): 444 d=8 ((6,2),(3,2,2,1),(3,2,2,1)) H1 304/309 (sweep_fast noV); 444 d=9
((6,3),(6,1,1,1),(6,1,1,1)) V1 464/476 with sweep_v.py ONLYV=1; 455 d=9 V ranks of three deficient components equal to the
v455b/c logs (228/540/270, 192/145/210, 419/210/135).

Restart: logs are written OUTSIDE the git tree. After a container rebuild: `mkdir -p /home/user/run/logs; cp
separator_search/v455d10a/logs/V455_d10_* /home/user/run/logs/`, then
`setsid nohup bash separator_search/v455d10a/run.sh >> /home/user/run/runner.log 2>&1 &` (resumes from the logs incl.
'#partial' direction checkpoints; kill the old runner first: `kill -- -$(cat /home/user/run/runner.pgid)`).
`sync.sh` copies logs here, refreshes this file and pushes; `tick.sh` is the foreground wait that keeps the turn open.
Needs `pip install numpy sympy opt_einsum`.

## Progress (2026-12-27T21:31:50Z)
```
done per slice: {'0': 35, '3': 36, '6': 31, '9': 38} total 140 of 1832; core-h of finished components 6.3
HITS: 0
span<g lines: 0
directions below the bound min(g n1, n23) with equal ranks: 59 (largest deficits first)
  ((8, 1, 1), (5, 2, 1, 1, 1), (4, 2, 2, 1, 1)) g=3 dims=(396, 224, 126) V1:516/516 bound 1188
  ((8, 1, 1), (4, 3, 1, 1, 1), (3, 3, 2, 1, 1)) g=3 dims=(396, 175, 75) V1:516/516 bound 1188
  ((4, 2, 2, 2), (6, 1, 1, 1, 1), (5, 2, 1, 1, 1)) g=4 dims=(10, 126, 224) V3:474/474 bound 896
  ((7, 1, 1, 1), (5, 2, 1, 1, 1), (3, 2, 2, 2, 1)) g=3 dims=(84, 224, 24) V2:320/320 bound 672
  ((4, 3, 2, 1), (6, 1, 1, 1, 1), (4, 2, 2, 1, 1)) g=15 dims=(64, 126, 126) V2:1575/1575 bound 1890
  ((5, 3, 2), (6, 1, 1, 1, 1), (3, 2, 2, 2, 1)) g=3 dims=(300, 126, 24) V1:619/619 bound 900
  ((6, 2, 1, 1), (6, 1, 1, 1, 1), (3, 2, 2, 2, 1)) g=3 dims=(140, 126, 24) V1:154/154 bound 420
  ((4, 4, 1, 1), (4, 2, 2, 1, 1), (3, 3, 2, 1, 1)) g=23 dims=(50, 126, 75) V2:2651/2651 bound 2898
  ((3, 3, 2, 2), (6, 1, 1, 1, 1), (4, 2, 2, 1, 1)) g=6 dims=(6, 126, 126) V2:520/520 bound 756
  ((6, 2, 1, 1), (6, 1, 1, 1, 1), (3, 2, 2, 2, 1)) g=3 dims=(140, 126, 24) V2:168/168 bound 378
  ((5, 3, 1, 1), (6, 1, 1, 1, 1), (3, 2, 2, 2, 1)) g=5 dims=(126, 126, 24) V2:420/420 bound 630
  ((4, 2, 2, 2), (6, 1, 1, 1, 1), (5, 2, 1, 1, 1)) g=4 dims=(10, 126, 224) V2:294/294 bound 504
  ((3, 3, 2, 2), (6, 1, 1, 1, 1), (4, 3, 1, 1, 1)) g=5 dims=(6, 126, 175) V2:420/420 bound 630
  ((7, 1, 1, 1), (4, 2, 2, 1, 1), (3, 2, 2, 2, 1)) g=6 dims=(84, 126, 24) V2:581/581 bound 756
  ((5, 3, 1, 1), (6, 1, 1, 1, 1), (3, 2, 2, 2, 1)) g=5 dims=(126, 126, 24) V1:466/466 bound 630
  ((3, 3, 2, 2), (6, 1, 1, 1, 1), (4, 2, 2, 1, 1)) g=6 dims=(6, 126, 126) V3:598/598 bound 756
  ((7, 1, 1, 1), (4, 2, 2, 1, 1), (4, 2, 2, 1, 1)) g=8 dims=(84, 126, 126) V1:540/540 bound 672
  ((7, 1, 1, 1), (4, 3, 1, 1, 1), (4, 3, 1, 1, 1)) g=7 dims=(84, 175, 175) V1:457/457 bound 588
  ((7, 1, 1, 1), (4, 3, 1, 1, 1), (3, 3, 2, 1, 1)) g=6 dims=(84, 175, 75) V1:373/373 bound 504
  ((7, 1, 1, 1), (4, 2, 2, 1, 1), (3, 2, 2, 2, 1)) g=6 dims=(84, 126, 24) V1:373/373 bound 504
  ((7, 1, 1, 1), (5, 2, 1, 1, 1), (3, 2, 2, 2, 1)) g=3 dims=(84, 224, 24) V1:123/123 bound 252
  ((7, 1, 1, 1), (3, 2, 2, 2, 1), (3, 2, 2, 2, 1)) g=5 dims=(84, 24, 24) V1:302/302 bound 420
  ((6, 2, 1, 1), (6, 1, 1, 1, 1), (4, 2, 2, 2)) g=3 dims=(140, 126, 200) V2:273/273 bound 378
  ((5, 3, 1, 1), (6, 1, 1, 1, 1), (4, 3, 1, 1, 1)) g=9 dims=(126, 126, 175) V2:1029/1029 bound 1134
  ((5, 3, 1, 1), (6, 1, 1, 1, 1), (4, 2, 2, 2)) g=6 dims=(126, 126, 200) V2:651/651 bound 756
  ((4, 3, 2, 1), (6, 1, 1, 1, 1), (4, 2, 2, 2)) g=9 dims=(64, 126, 200) V2:1029/1029 bound 1134
  ((4, 3, 2, 1), (6, 1, 1, 1, 1), (3, 3, 3, 1)) g=7 dims=(64, 126, 175) V2:777/777 bound 882
  ((4, 2, 2, 2), (6, 1, 1, 1, 1), (4, 2, 2, 2)) g=4 dims=(10, 126, 200) V2:399/399 bound 504
  ((3, 3, 2, 2), (6, 1, 1, 1, 1), (4, 3, 1, 1, 1)) g=5 dims=(6, 126, 175) V3:651/651 bound 756
  ((5, 2, 2, 1), (4, 2, 2, 1, 1), (3, 2, 2, 2, 1)) g=26 dims=(70, 126, 24) V1:1725/1725 bound 1820
  ((4, 4, 1, 1), (4, 3, 1, 1, 1), (3, 3, 2, 2)) g=12 dims=(50, 175, 126) V2:2021/2021 bound 2100
  ((6, 2, 2), (4, 3, 1, 1, 1), (2, 2, 2, 2, 2)) g=2 dims=(270, 175, 1) V2:195/195 bound 270
  ((6, 2, 1, 1), (6, 1, 1, 1, 1), (4, 2, 2, 2)) g=3 dims=(140, 126, 200) V1:355/355 bound 420
  ((3, 3, 2, 2), (6, 1, 1, 1, 1), (4, 2, 2, 2)) g=3 dims=(6, 126, 200) V3:546/546 bound 600
  ((7, 1, 1, 1), (5, 2, 1, 1, 1), (5, 2, 1, 1, 1)) g=6 dims=(84, 224, 224) V1:453/453 bound 504
  ((7, 1, 1, 1), (5, 2, 1, 1, 1), (4, 3, 1, 1, 1)) g=5 dims=(84, 224, 175) V1:369/369 bound 420
  ((7, 1, 1, 1), (3, 3, 2, 1, 1), (3, 2, 2, 2, 1)) g=5 dims=(84, 75, 24) V1:369/369 bound 420
  ((3, 3, 2, 2), (6, 1, 1, 1, 1), (3, 3, 2, 1, 1)) g=4 dims=(6, 126, 75) V2:399/399 bound 450
  ((7, 1, 1, 1), (6, 1, 1, 1, 1), (4, 2, 2, 1, 1)) g=2 dims=(84, 126, 126) V1:119/119 bound 168
  ((5, 3, 1, 1), (6, 1, 1, 1, 1), (4, 2, 2, 2)) g=6 dims=(126, 126, 200) V1:726/726 bound 756
```
