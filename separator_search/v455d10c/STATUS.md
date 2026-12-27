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

2026-12-27 23:17 UTC
```
done per slice: {'11': 56, '2': 51, '5': 54, '8': 53} total 214 core-h 12.7
HITS: 0
span<g: 0
non-full V-stacks (rank-9 value below min(g n1, n23)): 143
  ('((5, 3, 2), (5, 2, 1, 1, 1), (3, 2, 2, 2, 1))', 15, (300, 224, 24), 'V1:3015/3015', 4500)
  ('((6, 2, 1, 1), (4, 2, 2, 1, 1), (4, 2, 2, 1, 1))', 33, (140, 126, 126), 'V1:3560/3560', 4620)
  ('((8, 1, 1), (4, 3, 1, 1, 1), (4, 2, 2, 1, 1))', 4, (396, 175, 126), 'V1:552/552', 1584)
  ('((6, 2, 1, 1), (4, 2, 2, 1, 1), (3, 2, 2, 2, 1))', 20, (140, 126, 24), 'V1:1769/1769', 2800)
  ('((6, 2, 2), (3, 3, 2, 1, 1), (3, 3, 2, 1, 1))', 17, (270, 75, 75), 'V1:3640/3640', 4590)
  ('((5, 3, 2), (4, 3, 1, 1, 1), (3, 2, 2, 2, 1))', 21, (300, 175, 24), 'V1:3380/3380', 4200)
  ('((5, 4, 1), (5, 2, 1, 1, 1), (3, 3, 2, 1, 1))', 15, (384, 224, 75), 'V1:5031/5031', 5760)
  ('((8, 1, 1), (3, 3, 2, 1, 1), (3, 3, 2, 1, 1))', 4, (396, 75, 75), 'V1:912/912', 1584)
  ('((8, 1, 1), (3, 3, 2, 1, 1), (3, 2, 2, 2, 1))', 3, (396, 75, 24), 'V1:516/516', 1188)
  ('((8, 1, 1), (4, 3, 1, 1, 1), (4, 3, 1, 1, 1))', 4, (396, 175, 175), 'V1:912/912', 1584)
  ('((5, 3, 1, 1), (4, 3, 1, 1, 1), (3, 3, 2, 1, 1))', 39, (126, 175, 75), 'V2:6163/6163', 6825)
  ('((6, 2, 2), (4, 3, 1, 1, 1), (4, 2, 2, 1, 1))', 19, (270, 175, 126), 'V1:4550/4550', 5130)
  ('((6, 2, 2), (4, 3, 1, 1, 1), (3, 3, 2, 1, 1))', 16, (270, 175, 75), 'V1:3760/3760', 4320)
  ('((5, 3, 1, 1), (4, 2, 2, 1, 1), (3, 3, 2, 1, 1))', 43, (126, 126, 75), 'V1:4885/4885', 5418)
  ('((6, 2, 1, 1), (5, 2, 1, 1, 1), (4, 3, 1, 1, 1))', 22, (140, 224, 175), 'V1:2566/2566', 3080)
  ('((4, 4, 1, 1), (5, 2, 1, 1, 1), (4, 3, 1, 1, 1))', 19, (50, 224, 175), 'V2:3764/3764', 4256)
  ('((5, 3, 1, 1), (4, 3, 1, 1, 1), (3, 3, 2, 1, 1))', 39, (126, 175, 75), 'V1:4432/4432', 4914)
  ('((6, 2, 1, 1), (4, 2, 2, 1, 1), (3, 2, 2, 2, 1))', 20, (140, 126, 24), 'V2:2098/2098', 2520)
  ('((5, 3, 1, 1), (4, 2, 2, 1, 1), (3, 3, 2, 1, 1))', 43, (126, 126, 75), 'V2:4996/4996', 5418)
  ('((5, 3, 1, 1), (3, 3, 2, 1, 1), (3, 3, 2, 1, 1))', 35, (126, 75, 75), 'V1:4033/4033', 4410)
  ('((5, 3, 1, 1), (5, 2, 1, 1, 1), (4, 2, 2, 2))', 21, (126, 224, 200), 'V2:4365/4365', 4704)
  ('((5, 2, 2, 1), (5, 2, 1, 1, 1), (3, 3, 2, 2))', 17, (70, 224, 126), 'V2:3469/3469', 3808)
  ('((5, 2, 2, 1), (5, 2, 1, 1, 1), (4, 2, 2, 2))', 19, (70, 224, 200), 'V2:3917/3917', 4256)
  ('((4, 3, 2, 1), (6, 1, 1, 1, 1), (3, 3, 2, 1, 1))', 13, (64, 126, 75), 'V2:1323/1323', 1638)
  ('((4, 3, 2, 1), (6, 1, 1, 1, 1), (4, 3, 1, 1, 1))', 14, (64, 126, 175), 'V2:1449/1449', 1764)
  ('((5, 2, 2, 1), (4, 2, 2, 1, 1), (3, 3, 2, 1, 1))', 39, (70, 126, 75), 'V2:4601/4601', 4914)
  ('((3, 3, 2, 2), (6, 1, 1, 1, 1), (5, 2, 1, 1, 1))', 4, (6, 126, 224), 'V3:474/474', 756)
  ('((4, 4, 1, 1), (5, 2, 1, 1, 1), (3, 3, 2, 2))', 10, (50, 224, 126), 'V2:1971/1971', 2240)
  ('((6, 2, 1, 1), (5, 2, 1, 1, 1), (4, 2, 2, 2))', 12, (140, 224, 200), 'V2:2419/2419', 2688)
  ('((6, 2, 2), (5, 2, 1, 1, 1), (5, 2, 1, 1, 1))', 14, (270, 224, 224), 'V1:3530/3530', 3780)
  ('((5, 4, 1), (6, 1, 1, 1, 1), (4, 2, 2, 1, 1))', 5, (384, 126, 126), 'V1:1680/1680', 1920)
  ('((6, 2, 1, 1), (6, 1, 1, 1, 1), (4, 2, 2, 1, 1))', 7, (140, 126, 126), 'V1:746/746', 980)
  ('((6, 2, 2), (6, 1, 1, 1, 1), (4, 3, 1, 1, 1))', 5, (270, 126, 175), 'V1:1120/1120', 1350)
  ('((4, 3, 2, 1), (6, 1, 1, 1, 1), (3, 2, 2, 2, 1))', 8, (64, 126, 24), 'V2:798/798', 1008)
  ('((4, 2, 2, 2), (6, 1, 1, 1, 1), (4, 3, 1, 1, 1))', 6, (10, 126, 175), 'V2:546/546', 756)
  ('((5, 2, 2, 1), (6, 1, 1, 1, 1), (3, 3, 2, 1, 1))', 9, (70, 126, 75), 'V2:924/924', 1134)
  ('((5, 2, 2, 1), (6, 1, 1, 1, 1), (3, 2, 2, 2, 1))', 5, (70, 126, 24), 'V2:420/420', 630)
  ('((3, 3, 2, 2), (6, 1, 1, 1, 1), (5, 2, 1, 1, 1))', 4, (6, 126, 224), 'V2:294/294', 504)
  ('((4, 2, 2, 2), (6, 1, 1, 1, 1), (4, 3, 1, 1, 1))', 6, (10, 126, 175), 'V3:867/867', 1050)
  ('((5, 3, 1, 1), (4, 3, 1, 1, 1), (3, 3, 2, 2))', 21, (126, 175, 126), 'V2:3492/3492', 3675)
```
