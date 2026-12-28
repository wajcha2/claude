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

2026-12-28 02:43 UTC
```
done per slice: {'11': 127, '2': 119, '5': 130, '8': 119} total 495 core-h 26.0
HITS: 0
span<g: 0
non-full V-stacks (rank-9 value below min(g n1, n23)): 242
  ('((7, 1, 1, 1), (5, 2, 2, 1), (3, 3, 2, 1, 1))', 5, (84, 1050, 75), 'V2:2700/2700', 5250)
  ('((8, 2), (3, 3, 2, 1, 1), (3, 3, 2, 1, 1))', 5, (770, 75, 75), 'V1:1645/1645', 3850)
  ('((8, 2), (5, 2, 1, 1, 1), (5, 2, 1, 1, 1))', 5, (770, 224, 224), 'V1:1670/1670', 3850)
  ('((5, 2, 2, 1), (7, 1, 1, 1), (3, 3, 2, 1, 1))', 5, (70, 924, 75), 'V2:2576/2576', 4620)
  ('((7, 2, 1), (5, 2, 1, 1, 1), (3, 2, 2, 2, 1))', 4, (640, 224, 24), 'V1:1001/1001', 2560)
  ('((8, 2), (4, 2, 2, 1, 1), (3, 2, 2, 2, 1))', 3, (770, 126, 24), 'V1:759/759', 2310)
  ('((4, 3, 2, 1), (5, 5), (3, 3, 2, 1, 1))', 4, (64, 1176, 75), 'V2:3184/3184', 4704)
  ('((6, 2, 2), (6, 2, 1, 1), (3, 2, 2, 2, 1))', 3, (270, 1750, 24), 'V2:3730/3730', 5250)
  ('((4, 3, 2, 1), (5, 5), (5, 2, 1, 1, 1))', 4, (64, 1176, 224), 'V2:3184/3184', 4704)
  ('((5, 3, 2), (5, 2, 1, 1, 1), (3, 2, 2, 2, 1))', 15, (300, 224, 24), 'V1:3015/3015', 4500)
  ('((7, 2, 1), (6, 1, 1, 1, 1), (5, 2, 1, 1, 1))', 5, (640, 126, 224), 'V1:1764/1764', 3200)
  ('((6, 2, 1, 1), (7, 1, 1, 1), (4, 2, 2, 1, 1))', 4, (140, 924, 126), 'V2:2322/2322', 3696)
  ('((5, 3, 1, 1), (7, 1, 1, 1), (3, 3, 2, 1, 1))', 4, (126, 924, 75), 'V2:2322/2322', 3696)
  ('((4, 2, 2, 2), (5, 5), (5, 2, 1, 1, 1))', 2, (10, 1176, 224), 'V2:896/896', 2240)
  ('((3, 3, 2, 2), (7, 1, 1, 1), (5, 2, 2, 1))', 3, (6, 924, 1050), 'V2:1432/1432', 2772)
  ('((5, 2, 2, 1), (7, 1, 1, 1), (3, 3, 2, 2))', 3, (70, 924, 126), 'V2:1432/1432', 2772)
  ('((5, 3, 1, 1), (7, 1, 1, 1), (4, 2, 2, 2))', 4, (126, 924, 200), 'V2:2356/2356', 3696)
  ('((4, 4, 1, 1), (6, 1, 1, 1, 1), (4, 4, 2))', 3, (50, 126, 1176), 'V3:2370/2370', 3528)
  ('((5, 2, 2, 1), (5, 5), (5, 2, 1, 1, 1))', 3, (70, 1176, 224), 'V2:2388/2388', 3528)
  ('((6, 2, 1, 1), (4, 2, 2, 1, 1), (4, 2, 2, 1, 1))', 33, (140, 126, 126), 'V1:3560/3560', 4620)
  ('((9, 1), (4, 2, 2, 1, 1), (4, 2, 2, 1, 1))', 2, (594, 126, 126), 'V1:139/139', 1188)
  ('((9, 1), (3, 3, 2, 1, 1), (3, 3, 2, 1, 1))', 2, (594, 75, 75), 'V1:139/139', 1188)
  ('((8, 2), (3, 3, 2, 1, 1), (3, 2, 2, 2, 1))', 3, (770, 75, 24), 'V1:759/759', 1800)
  ('((8, 1, 1), (4, 3, 1, 1, 1), (4, 2, 2, 1, 1))', 4, (396, 175, 126), 'V1:552/552', 1584)
  ('((6, 2, 1, 1), (4, 2, 2, 1, 1), (3, 2, 2, 2, 1))', 20, (140, 126, 24), 'V1:1769/1769', 2800)
  ('((6, 4), (4, 2, 2, 1, 1), (3, 2, 2, 2, 1))', 5, (540, 126, 24), 'V1:1679/1679', 2700)
  ('((6, 2, 2), (3, 3, 2, 1, 1), (3, 3, 2, 1, 1))', 17, (270, 75, 75), 'V1:3640/3640', 4590)
  ('((7, 2, 1), (6, 1, 1, 1, 1), (4, 2, 2, 1, 1))', 3, (640, 126, 126), 'V1:981/981', 1920)
  ('((7, 2, 1), (6, 1, 1, 1, 1), (4, 3, 1, 1, 1))', 3, (640, 126, 175), 'V1:1005/1005', 1920)
  ('((7, 1, 1, 1), (6, 2, 1, 1), (6, 1, 1, 1, 1))', 2, (84, 1750, 126), 'V2:2604/2604', 3500)
  ('((3, 3, 2, 2), (7, 1, 1, 1), (5, 2, 2, 1))', 3, (6, 924, 1050), 'V3:2325/2325', 3150)
  ('((5, 3, 2), (4, 3, 1, 1, 1), (3, 2, 2, 2, 1))', 21, (300, 175, 24), 'V1:3380/3380', 4200)
  ('((4, 4, 1, 1), (5, 5), (3, 3, 2, 1, 1))', 2, (50, 1176, 75), 'V2:1592/1592', 2352)
  ('((4, 4, 1, 1), (5, 5), (4, 3, 1, 1, 1))', 2, (50, 1176, 175), 'V2:1592/1592', 2352)
  ('((5, 2, 2, 1), (5, 5), (3, 3, 2, 1, 1))', 2, (70, 1176, 75), 'V2:1592/1592', 2352)
  ('((5, 3, 2), (5, 5), (4, 2, 2, 1, 1))', 2, (300, 1176, 126), 'V2:1592/1592', 2352)
  ('((4, 4, 1, 1), (5, 5), (5, 2, 1, 1, 1))', 2, (50, 1176, 224), 'V2:1592/1592', 2352)
  ('((4, 4, 2), (5, 5), (4, 2, 2, 1, 1))', 2, (126, 1176, 126), 'V2:1592/1592', 2352)
  ('((8, 2), (6, 1, 1, 1, 1), (6, 1, 1, 1, 1))', 2, (770, 126, 126), 'V1:791/791', 1540)
  ('((5, 4, 1), (5, 2, 1, 1, 1), (3, 3, 2, 1, 1))', 15, (384, 224, 75), 'V1:5031/5031', 5760)
```
