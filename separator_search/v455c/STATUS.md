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

Calibration (logs/): 444 d=8 ((6,2),(3,2,2,1),(3,2,2,1)) H1 304/309 reproduced (calib_444_d8.log); 455 d=8 V-stacks
of three components equal to hwv455V_d8*.log (check_d8_V.log: 30/80/20, 90/420/420, 680/350/20).

Restart: copy separator_search/v455c/logs/v455_d9_* to /home/user/v455c_run/logs/ (the workers write there, outside the
git tree, because `git pull --rebase` replaces tracked log files under running processes), then
`bash separator_search/v455c/launch.sh` (starts the missing slice workers; they resume from the logs). `checkin.sh`
relaunches, copies the logs back here, refreshes this file and pushes.
Needs `pip install numpy sympy opt_einsum`. Summary: `python3 report.py` in this directory.

## Progress (output of report.py at the last push)

2026-12-23 12:05 UTC
```
done per slice: {'11': 71, '2': 62, '5': 69, '8': 70} total 272 core-h 12.4
HITS: 0
span<g: 0
non-full V-stacks (rank-9 value below min(g n1, n23)): 102
  ('((5, 3, 1), (4, 2, 1, 1, 1), (4, 2, 1, 1, 1))', 18, (360, 105, 105), 'V1:3079/3079', 6480)
  ('((5, 3, 1), (4, 2, 1, 1, 1), (3, 2, 2, 1, 1))', 16, (360, 105, 45), 'V1:2349/2349', 4725)
  ('((5, 2, 1, 1), (5, 2, 1, 1), (5, 1, 1, 1, 1))', 6, (84, 945, 70), 'V2:3300/3300', 5670)
  ('((6, 1, 1, 1), (5, 2, 1, 1), (4, 2, 1, 1, 1))', 5, (56, 945, 105), 'V2:2670/2670', 4725)
  ('((4, 2, 2, 1), (6, 1, 1, 1), (4, 2, 1, 1, 1))', 5, (36, 560, 105), 'V2:1600/1600', 2800)
  ('((7, 2), (3, 2, 2, 1, 1), (3, 2, 2, 1, 1))', 5, (540, 45, 45), 'V1:840/840', 2025)
  ('((7, 2), (3, 3, 1, 1, 1), (3, 3, 1, 1, 1))', 3, (540, 50, 50), 'V1:475/475', 1620)
  ('((5, 2, 1, 1), (6, 1, 1, 1), (3, 2, 2, 1, 1))', 4, (84, 560, 45), 'V2:1180/1180', 2240)
  ('((4, 2, 2, 1), (5, 1, 1, 1, 1), (4, 4, 1))', 4, (36, 70, 980), 'V3:1600/1600', 2520)
  ('((6, 2, 1), (5, 1, 1, 1, 1), (3, 3, 1, 1, 1))', 3, (420, 70, 50), 'V1:440/440', 1260)
  ('((3, 3, 2, 1), (6, 1, 1, 1), (5, 2, 1, 1))', 4, (20, 560, 945), 'V3:2985/2985', 3780)
  ('((7, 2), (5, 1, 1, 1, 1), (5, 1, 1, 1, 1))', 2, (540, 70, 70), 'V1:455/455', 1080)
  ('((7, 2), (4, 2, 1, 1, 1), (3, 3, 1, 1, 1))', 2, (540, 105, 50), 'V1:465/465', 1080)
  ('((5, 2, 1, 1), (6, 1, 1, 1), (3, 3, 1, 1, 1))', 3, (84, 560, 50), 'V2:1080/1080', 1680)
  ('((6, 3), (4, 2, 1, 1, 1), (3, 3, 1, 1, 1))', 4, (480, 105, 50), 'V1:1320/1320', 1920)
  ('((4, 3, 2), (5, 1, 1, 1, 1), (4, 4, 1))', 3, (140, 70, 980), 'V3:2360/2360', 2940)
  ('((5, 2, 2), (4, 4, 1), (3, 2, 2, 1, 1))', 3, (160, 980, 45), 'V2:2360/2360', 2940)
  ('((4, 4, 1), (4, 4, 1), (4, 2, 1, 1, 1))', 3, (140, 980, 105), 'V2:2360/2360', 2940)
  ('((6, 1, 1, 1), (5, 2, 1, 1), (5, 1, 1, 1, 1))', 2, (56, 945, 70), 'V2:1330/1330', 1890)
  ('((6, 3), (5, 1, 1, 1, 1), (5, 1, 1, 1, 1))', 2, (480, 70, 70), 'V1:455/455', 960)
  ('((7, 1, 1), (3, 2, 2, 1, 1), (3, 2, 2, 1, 1))', 4, (280, 45, 45), 'V1:620/620', 1120)
  ('((4, 2, 2, 1), (5, 1, 1, 1, 1), (4, 2, 2, 1))', 9, (36, 70, 480), 'V3:2025/2025', 2520)
  ('((4, 2, 2, 1), (5, 1, 1, 1, 1), (4, 3, 1, 1))', 9, (36, 70, 720), 'V3:2025/2025', 2520)
  ('((4, 2, 2, 1), (6, 1, 1, 1), (3, 3, 2, 1))', 7, (36, 560, 280), 'V2:3440/3440', 3920)
  ('((5, 2, 1, 1), (6, 1, 1, 1), (3, 3, 2, 1))', 4, (84, 560, 280), 'V2:1770/1770', 2240)
  ('((4, 2, 2, 1), (6, 1, 1, 1), (3, 2, 2, 2))', 3, (36, 560, 70), 'V2:1210/1210', 1680)
  ('((4, 2, 2, 1), (6, 1, 1, 1), (4, 2, 2, 1))', 7, (36, 560, 480), 'V2:3450/3450', 3920)
  ('((5, 2, 1, 1), (6, 1, 1, 1), (4, 2, 2, 1))', 6, (84, 560, 480), 'V2:2890/2890', 3360)
  ('((3, 3, 2, 1), (6, 1, 1, 1), (5, 2, 1, 1))', 4, (20, 560, 945), 'V2:1770/1770', 2240)
  ('((6, 2, 1), (3, 2, 2, 2), (3, 2, 2, 1, 1))', 6, (420, 70, 45), 'V1:2115/2115', 2520)
  ('((6, 2, 1), (5, 1, 1, 1, 1), (5, 1, 1, 1, 1))', 2, (420, 70, 70), 'V1:455/455', 840)
  ('((6, 2, 1), (3, 3, 2, 1), (3, 2, 2, 1, 1))', 10, (420, 280, 45), 'V1:3890/3890', 4200)
  ('((5, 2, 1, 1), (4, 2, 1, 1, 1), (3, 2, 2, 1, 1))', 18, (84, 105, 45), 'V1:1203/1203', 1512)
  ('((4, 3, 2), (3, 2, 2, 1, 1), (3, 2, 2, 1, 1))', 14, (140, 45, 45), 'V1:1655/1655', 1960)
  ('((5, 3, 1), (4, 2, 2, 1), (3, 3, 1, 1, 1))', 12, (360, 480, 50), 'V2:5460/5460', 5760)
  ('((5, 2, 2), (4, 2, 2, 1), (3, 2, 2, 1, 1))', 12, (160, 480, 45), 'V2:5460/5460', 5760)
  ('((6, 2, 1), (4, 2, 2, 1), (2, 2, 2, 2, 1))', 3, (420, 480, 5), 'V2:1140/1140', 1440)
  ('((5, 2, 1, 1), (4, 2, 1, 1, 1), (3, 2, 2, 1, 1))', 18, (84, 105, 45), 'V2:1595/1595', 1890)
  ('((4, 2, 2, 1), (4, 2, 1, 1, 1), (4, 2, 1, 1, 1))', 20, (36, 105, 105), 'V2:1805/1805', 2100)
  ('((4, 2, 2, 1), (4, 2, 1, 1, 1), (4, 2, 1, 1, 1))', 20, (36, 105, 105), 'V3:1805/1805', 2100)
```
