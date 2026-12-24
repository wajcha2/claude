# w455d12: 455 (C^4 x C^5 x C^5, rank 8 vs 9) single / stacked isotypic flattenings at degree 12

Started 2026-12-24 18:40 UTC. Branch: claude/project-thread-93ywct (= claude/project-thread-f3jfns + this directory).

## Calibration (both reproduced, seed 5, p = 524287)
- `ONLY=o444.txt sweep_fast.py 4 8 6,7 5 0 1 noV`, component ((6,2),(3,2,2,1),(3,2,2,1)): H1:304/309 (2 s).
- `ONLY=o445.txt MAXTRYMULT=20 POOLMULT=5 sweep_fast.py 4,4,5 8 7,8 5 0 1 noV`, component ((3,3,2),(3,2,2,1),(6,2)): g3:663/675 (15 s).

## Lists (make_prom455.py, cost-ordered by sweep_fast's proxy)
- prom455_d12.txt: 478 components. g > 0 and, in some direction, source with <= 2 rows, C^4 target >= 3 rows, C^5 target >= 4 rows,
  2 dim(source) >= dim(target1) dim(target2).
- prom455_d12_3row.txt: 1433 further components with a 3-row source (same other criteria).
- No separate rank-9 non-deficiency pre-screen: it costs half of the 8,9 sweep per component and would have discarded the
  444 d=8 calibration hit (H1 304/309 is below both dimensions 360 and 900). Deficiency is read off the sweep lines instead.

## Runs
`./run.sh prom455_d12.txt noV <MAXFLOPS>` (4 workers, gN + HN, MEMCAP=2^26 MAXTRYMULT=20 POOLMULT=5 CKPT_SECS=600, resumes from
/home/user/run/logs/noV_*.log; copies of the logs in logs/). V-stack pass: `./run.sh <list> V <MAXFLOPS> V` (ONLYV=1 VSAT=1).
