# v455d10c: 455 (C^4 x C^5 x C^5, rank 8 vs 9) degree 10 V-stack pass, slices 2, 5, 8, 11 of 12

Scope: VN only (U = full multiplicity space on the source side), g >= 2 components at d = 10, seed 5, p = 524287.
Slicing `SLICE=k/12` (position k mod 12 in the cost-sorted list of g >= 2 components, same scheme as sweep_fast.py
[method] f37bd6b, shared with v455d10a/b); this agent runs k = 2, 5, 8, 11. Stages MAXDIM 400, 1000, 3000, cheapest
first. `MAXTRYMULT=20 VSAT=1 POOLMULT=5`; a line with span < g counts as not done.

Code: `sweep_fast_stream.py` (copy of separator_search/v455c/sweep_fast_stream.py = sweep_fast.py with a streamed,
compressed V-stack; same random streams and ranks) with three changes made here:
* `FASTRANK=1`: V-stack ranks by `fastrank.lu_rank` (copy of separator_search/big455/fastrank.py, exact blocked LU
  mod p) for stacks with min side >= 600; 4000 x 4000 rank 3500: 1.9 s against 12.1 s for isoflat.modrank, same rank.
* saturation (VSAT) tested only after need and need + 1 fillings, then at the end (suggestion of v455b).
* `PREPROBE=1`: a candidate filling is first evaluated at ONE probe point (1 x 1 slice of the 8 x 16 probe points, no
  extra random numbers) and dropped if zero; only nonzero ones get the full probe. Most random fillings vanish at d = 10,
  and the one-point probe is ~25x cheaper (60 fillings: 10.6 s -> 0.4 s, identical zero pattern on 3 components), so
  small components go 3-5x faster (((4,2,2,2),(4,3,1,1,1),(2,2,2,2,2)): 162 s -> 44 s, same line).
  RECOMMENDED for v455d10a/b and any sweep_fast job at d >= 9 (three-line patch, see `PREPROBE` in the script).

Calibration (logs/): 444 d=8 ((6,2),(3,2,2,1),(3,2,2,1)) H1 304/309 (calib_444_d8.log, sweep_fast.py noV);
444 d=9 ((6,3),(6,1,1,1),(6,1,1,1)) V1 464/476 with ONLYV=1, plain / FASTRANK / PREPROBE (calib_444_d9_V*.log);
455 d=9 ((7,2),(3,2,2,1,1),(3,2,2,1,1)) V1 840/840 as in v455c with FASTRANK (check_455_d9_fastrank.log).

Restart: copy separator_search/v455d10c/logs/v455_d10_* to /home/user/v455d10c_run/logs/ (workers write there, outside
the git tree), then `bash separator_search/v455d10c/launch.sh` (starts the missing slice workers; they resume from the
logs, including per-direction `#partial` checkpoints). `checkin.sh` relaunches, copies the logs here, refreshes this
file and pushes. Keep the session turn open with `tick.sh` (the container is suspended minutes after a turn ends).
Needs `pip install numpy sympy opt_einsum`. Summary: `python3 report.py` in this directory.

Started 2026-12-27 19:57 UTC (restarted 20:04 with PREPROBE). Stage 400 has 458 components per slice.

## Progress

2026-12-27 20:08 UTC
```
done per slice: {'11': 4, '2': 6, '5': 7, '8': 12} total 29 core-h 0.7
HITS: 0
span<g: 0
non-full V-stacks (rank-9 value below min(g n1, n23)): 6
  ('((5, 2, 2, 1), (6, 1, 1, 1, 1), (3, 2, 2, 2, 1))', 5, (70, 126, 24), 'V2:420/420', 630)
  ('((4, 4, 1, 1), (6, 1, 1, 1, 1), (3, 3, 2, 1, 1))', 4, (50, 126, 75), 'V2:399/399', 504)
  ('((5, 2, 2, 1), (6, 1, 1, 1, 1), (3, 2, 2, 2, 1))', 5, (70, 126, 24), 'V1:305/305', 350)
  ('((7, 1, 1, 1), (3, 3, 2, 2), (3, 2, 2, 2, 1))', 3, (84, 126, 24), 'V1:250/250', 252)
  ('((7, 1, 1, 1), (5, 2, 1, 1, 1), (3, 3, 2, 2))', 2, (84, 224, 126), 'V1:166/166', 168)
  ('((7, 1, 1, 1), (4, 3, 1, 1, 1), (3, 3, 2, 2))', 3, (84, 175, 126), 'V1:250/250', 252)
```
