# v455c: 455 (C^4 x C^5 x C^5, rank 8 vs 9) degree 9 V-stack pass, slices 2, 5, 8, 11 of 12

Scope: VN only (U = full multiplicity space on the source side), g >= 2 components, seed 5, p = 524287, same tensors
and component streams as the noV pass. Slicing: `SLICE=k/12` of [method] f37bd6b (position k mod 12 in the cost-sorted
list of g >= 2 components); this agent runs k = 2, 5, 8, 11. Stages MAXDIM 400, 1000, 3000, inf, cheapest first.
`MAXTRYMULT=20` ([method] 48d9731), a line with span < g counts as not done.

Code: `sweep_fast_stream.py` = isotypic_flattenings/sweep_fast.py with the same ONLYV / SLICE / MAXTRYMULT options, but
the V-stack is streamed (one flattening in memory at a time) and, when taller than wide, compressed by random
(K+8) x N1 blocks from a separate generator; the component random stream is untouched, so VN equals the [method] code.

Calibration (logs/): 444 d=8 ((6,2),(3,2,2,1),(3,2,2,1)) H1 304/309 reproduced (calib_444_d8.log); 455 d=8 V-stacks
of three components equal to hwv455V_d8*.log (check_d8_V.log: 30/80/20, 90/420/420, 680/350/20).

Restart: copy separator_search/v455c/logs/v455_d9_* to /home/user/v455c_run/logs/ (the workers write there, outside the
git tree, because `git pull --rebase` replaces tracked log files under running processes), then
`bash separator_search/v455c/launch.sh` (starts the missing slice workers; they resume from the logs). `checkin.sh`
relaunches, copies the logs back here, refreshes this file and pushes.
Needs `pip install numpy sympy opt_einsum`. Summary: `python3 report.py` in this directory.

## Progress (output of report.py at the last push)

2026-12-23 08:27 UTC
```
done per slice: {'11': 10, '2': 13, '5': 13, '8': 13} total 49 core-h 0.4
HITS: 0
span<g: 0
non-full V-stacks (rank-9 value below min(g n1, n23)): 15
  ('((3, 2, 2, 2), (5, 1, 1, 1, 1), (4, 2, 1, 1, 1))', 3, (4, 70, 105), 'V3:170/170', 280)
  ('((3, 2, 2, 2), (5, 1, 1, 1, 1), (5, 1, 1, 1, 1))', 2, (4, 70, 70), 'V2:75/75', 140)
  ('((3, 2, 2, 2), (5, 1, 1, 1, 1), (5, 1, 1, 1, 1))', 2, (4, 70, 70), 'V3:75/75', 140)
  ('((3, 3, 2, 1), (5, 1, 1, 1, 1), (3, 3, 1, 1, 1))', 4, (20, 70, 50), 'V2:215/215', 280)
  ('((4, 3, 1, 1), (5, 1, 1, 1, 1), (3, 3, 1, 1, 1))', 5, (60, 70, 50), 'V2:285/285', 350)
  ('((4, 3, 1, 1), (5, 1, 1, 1, 1), (3, 2, 2, 1, 1))', 7, (60, 70, 45), 'V2:425/425', 490)
  ('((3, 2, 2, 2), (5, 1, 1, 1, 1), (4, 2, 1, 1, 1))', 3, (4, 70, 105), 'V2:145/145', 210)
  ('((6, 1, 1, 1), (3, 2, 2, 1, 1), (3, 2, 2, 1, 1))', 6, (56, 45, 45), 'V1:283/283', 336)
  ('((6, 1, 1, 1), (4, 2, 1, 1, 1), (3, 3, 1, 1, 1))', 4, (56, 105, 50), 'V1:175/175', 224)
  ('((6, 1, 1, 1), (4, 2, 1, 1, 1), (3, 2, 2, 2))', 3, (56, 105, 70), 'V2:285/285', 315)
  ('((3, 3, 3), (4, 2, 1, 1, 1), (3, 3, 1, 1, 1))', 3, (20, 105, 50), 'V2:285/285', 315)
  ('((3, 3, 3), (4, 2, 1, 1, 1), (4, 2, 1, 1, 1))', 4, (20, 105, 105), 'V2:390/390', 420)
  ('((3, 3, 3), (4, 2, 1, 1, 1), (4, 2, 1, 1, 1))', 4, (20, 105, 105), 'V3:390/390', 420)
  ('((6, 1, 1, 1), (4, 2, 1, 1, 1), (3, 2, 2, 2))', 3, (56, 105, 70), 'V1:160/160', 168)
  ('((6, 1, 1, 1), (5, 1, 1, 1, 1), (4, 2, 1, 1, 1))', 2, (56, 70, 105), 'V1:108/108', 112)
```
