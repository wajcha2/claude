# v455c: 455 (C^4 x C^5 x C^5, rank 8 vs 9) degree 9 V-stack pass, slices 2, 5, 8, 11 of 12

Scope: VN only (U = full multiplicity space on the source side), g >= 2 components, seed 5, p = 524287, same tensors
and component streams as the noV pass. Slicing: `SLICE=k/12` of [method] f37bd6b (position k mod 12 in the cost-sorted
list of g >= 2 components); this agent runs k = 2, 5, 8, 11. Stages MAXDIM 400, 1000, 3000, inf, cheapest first.
`MAXTRYMULT=20` ([method] 48d9731), a line with span < g counts as not done.

Code: `sweep_fast_stream.py` = isotypic_flattenings/sweep_fast.py with the same ONLYV / SLICE / MAXTRYMULT options, but
the V-stack is streamed (one flattening in memory at a time) and, when taller than wide, compressed by random
(K+8) x N1 blocks from a separate generator; the component random stream is untouched, so VN equals the [method] code.

`VSAT=1` since 10:12 UTC (idea of [method] 6f6d049, v455b): a direction whose rank-8 V-stack reaches min(g n1, n23) is
closed without the rank-9 evaluation (log token xN:m/m next to VN:m/m); checked on five finished d=9 components.

`POOLMULT=5` since 11:40 UTC ([method] d0d5bd4, v455b): cheaper fillings from a larger pool; other fillings, same ranks.

Workers restarted 14:05 UTC on [method] 686991e (faster exact hwv_fast._fmod, v455b); two d=9 results re-checked equal.

Calibration (logs/): 444 d=8 ((6,2),(3,2,2,1),(3,2,2,1)) H1 304/309 reproduced (calib_444_d8.log); 455 d=8 V-stacks
of three components equal to hwv455V_d8*.log (check_d8_V.log: 30/80/20, 90/420/420, 680/350/20).

Restart: copy separator_search/v455c/logs/v455_d9_* to /home/user/v455c_run/logs/ (the workers write there, outside the
git tree, because `git pull --rebase` replaces tracked log files under running processes), then
`bash separator_search/v455c/launch.sh` (starts the missing slice workers; they resume from the logs). `checkin.sh`
relaunches, copies the logs back here, refreshes this file and pushes.
Needs `pip install numpy sympy opt_einsum`. Summary: `python3 report.py` in this directory.

## Final summary (2026-12-23 20:15 UTC, after ~12 h; workers stopped)

* Done: 389 of 764 components of slices 2, 5, 8, 11 (g >= 2, 455 d=9, VN in all three directions), 41.6 core-h of
  finished components. Stage MAXDIM 400 complete for all four slices (105 components); stage 1000 complete for slice 2
  (72 components with stages 400+1000) and unfinished for slices 5, 8, 11 (63, 56, 63 done in that stage); stage 3000:
  51 components of slice 2. Stage inf not started.
* HITS: none. Every one of the 1167 V-stack directions has equal rank on the rank-8 and the rank-9 tensor.
  1010 directions are saturated (rank = min(g n1, n23)); 157 are below the bound with EQUAL ranks, i.e. the V-stack
  is rank deficient for both tensors (list: `python3 report.py`). Largest deficits: ((4,3,1,1),(7,1,1),(4,2,1,1,1))
  V2 1120/1120 (bound 4620), ((5,3,1),(4,2,1,1,1),(4,2,1,1,1)) V1 3079/3079 (bound 6480),
  ((5,3,1),(4,2,1,1,1),(3,2,2,1,1)) V1 2349/2349 (bound 4725). No near-miss in the sense of a rank difference.
* No span < g line (MAXTRYMULT=20).
* Remaining for these slices: 375 components (rest of stage 1000 for slices 5, 8, 11; stages 3000 and inf). The
  in-flight components have `#partial` lines in the logs and resume at the next direction. The last stage-1000 components
  took 0.5-3 h each (g = 15..28, K up to 20000), so the remainder is of the order of several hundred core-hours.
* Restart: as above (copy logs/v455_d9_* to /home/user/v455c_run/logs/, `bash separator_search/v455c/launch.sh`); keep
  the session's turn open with `tick.sh` (foreground waits): the container is suspended a few minutes after a turn ends.

## Progress (output of report.py at the last push)

2026-12-23 20:12 UTC
```
done per slice: {'11': 92, '2': 123, '5': 90, '8': 84} total 389 core-h 41.6
HITS: 0
span<g: 0
non-full V-stacks (rank-9 value below min(g n1, n23)): 157
  ('((4, 3, 1, 1), (7, 1, 1), (4, 2, 1, 1, 1))', 3, (60, 1540, 105), 'V2:1120/1120', 4620)
  ('((5, 3, 1), (4, 2, 1, 1, 1), (4, 2, 1, 1, 1))', 18, (360, 105, 105), 'V1:3079/3079', 6480)
  ('((5, 2, 1, 1), (6, 3), (3, 2, 2, 1, 1))', 2, (84, 2400, 45), 'V2:620/620', 3780)
  ('((5, 3, 1), (4, 2, 1, 1, 1), (3, 2, 2, 1, 1))', 16, (360, 105, 45), 'V1:2349/2349', 4725)
  ('((5, 2, 1, 1), (5, 2, 1, 1), (5, 1, 1, 1, 1))', 6, (84, 945, 70), 'V2:3300/3300', 5670)
  ('((5, 2, 1, 1), (5, 2, 1, 1), (4, 2, 1, 1, 1))', 17, (84, 945, 105), 'V2:6450/6450', 8820)
  ('((4, 3, 1, 1), (4, 4, 1), (4, 2, 1, 1, 1))', 10, (60, 980, 105), 'V2:3980/3980', 6300)
  ('((3, 3, 2, 1), (8, 1), (3, 3, 2, 1))', 2, (20, 1760, 280), 'V2:1330/1330', 3520)
  ('((6, 1, 1, 1), (5, 2, 1, 1), (4, 2, 1, 1, 1))', 5, (56, 945, 105), 'V2:2670/2670', 4725)
  ('((4, 3, 2), (5, 4), (3, 2, 2, 1, 1))', 3, (140, 1470, 45), 'V2:2625/2625', 4410)
  ('((5, 2, 1, 1), (5, 4), (3, 3, 1, 1, 1))', 2, (84, 1470, 50), 'V2:1200/1200', 2940)
  ('((5, 2, 1, 1), (5, 2, 1, 1), (3, 2, 2, 2))', 8, (84, 945, 70), 'V2:4320/4320', 5880)
  ('((4, 4, 1), (5, 3, 1), (5, 1, 1, 1, 1))', 2, (140, 2430, 70), 'V2:3385/3385', 4860)
  ('((4, 3, 2), (4, 4, 1), (3, 2, 2, 1, 1))', 6, (140, 980, 45), 'V2:4510/4510', 5880)
  ('((4, 2, 2, 1), (6, 1, 1, 1), (4, 2, 1, 1, 1))', 5, (36, 560, 105), 'V2:1600/1600', 2800)
  ('((7, 2), (3, 2, 2, 1, 1), (3, 2, 2, 1, 1))', 5, (540, 45, 45), 'V1:840/840', 2025)
  ('((4, 3, 2), (4, 4, 1), (4, 2, 1, 1, 1))', 7, (140, 980, 105), 'V2:5700/5700', 6860)
  ('((7, 2), (3, 3, 1, 1, 1), (3, 3, 1, 1, 1))', 3, (540, 50, 50), 'V1:475/475', 1620)
  ('((5, 2, 1, 1), (6, 1, 1, 1), (3, 2, 2, 1, 1))', 4, (84, 560, 45), 'V2:1180/1180', 2240)
  ('((4, 2, 2, 1), (7, 1, 1), (3, 3, 1, 1, 1))', 2, (36, 1540, 50), 'V2:820/820', 1800)
  ('((4, 2, 2, 1), (5, 1, 1, 1, 1), (4, 4, 1))', 4, (36, 70, 980), 'V3:1600/1600', 2520)
  ('((3, 2, 2, 2), (5, 2, 1, 1), (5, 2, 1, 1))', 8, (4, 945, 945), 'V2:2895/2895', 3780)
  ('((3, 2, 2, 2), (5, 2, 1, 1), (5, 2, 1, 1))', 8, (4, 945, 945), 'V3:2895/2895', 3780)
  ('((6, 2, 1), (5, 1, 1, 1, 1), (3, 3, 1, 1, 1))', 3, (420, 70, 50), 'V1:440/440', 1260)
  ('((3, 3, 2, 1), (6, 1, 1, 1), (5, 2, 1, 1))', 4, (20, 560, 945), 'V3:2985/2985', 3780)
  ('((7, 2), (5, 1, 1, 1, 1), (5, 1, 1, 1, 1))', 2, (540, 70, 70), 'V1:455/455', 1080)
  ('((7, 2), (4, 2, 1, 1, 1), (3, 3, 1, 1, 1))', 2, (540, 105, 50), 'V1:465/465', 1080)
  ('((5, 2, 1, 1), (6, 1, 1, 1), (3, 3, 1, 1, 1))', 3, (84, 560, 50), 'V2:1080/1080', 1680)
  ('((6, 3), (4, 2, 1, 1, 1), (3, 3, 1, 1, 1))', 4, (480, 105, 50), 'V1:1320/1320', 1920)
  ('((4, 3, 2), (5, 1, 1, 1, 1), (4, 4, 1))', 3, (140, 70, 980), 'V3:2360/2360', 2940)
  ('((5, 3, 1), (4, 4, 1), (4, 2, 1, 1, 1))', 6, (360, 980, 105), 'V2:5300/5300', 5880)
  ('((5, 2, 2), (4, 4, 1), (3, 2, 2, 1, 1))', 3, (160, 980, 45), 'V2:2360/2360', 2940)
  ('((4, 4, 1), (4, 4, 1), (4, 2, 1, 1, 1))', 3, (140, 980, 105), 'V2:2360/2360', 2940)
  ('((6, 1, 1, 1), (5, 2, 1, 1), (5, 1, 1, 1, 1))', 2, (56, 945, 70), 'V2:1330/1330', 1890)
  ('((6, 1, 1, 1), (5, 2, 1, 1), (4, 2, 2, 1))', 6, (56, 945, 480), 'V2:5130/5130', 5670)
  ('((4, 4, 1), (4, 3, 1, 1), (4, 2, 1, 1, 1))', 10, (140, 720, 105), 'V2:6660/6660', 7200)
  ('((5, 3, 1), (4, 3, 1, 1), (3, 3, 1, 1, 1))', 11, (360, 720, 50), 'V2:7380/7380', 7920)
  ('((6, 3), (5, 1, 1, 1, 1), (5, 1, 1, 1, 1))', 2, (480, 70, 70), 'V1:455/455', 960)
  ('((7, 1, 1), (3, 2, 2, 1, 1), (3, 2, 2, 1, 1))', 4, (280, 45, 45), 'V1:620/620', 1120)
  ('((4, 2, 2, 1), (5, 1, 1, 1, 1), (4, 2, 2, 1))', 9, (36, 70, 480), 'V3:2025/2025', 2520)
```
