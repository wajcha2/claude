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
