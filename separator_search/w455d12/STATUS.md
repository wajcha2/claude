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

## Final status (2026-12-27 05:52 UTC, ~10 h of 4-core compute; the session was interrupted Dec 24 20:01 -> Dec 26 21:03 and the container restarted once more)
**No separator.** Every flattening computed has the same rank on the random rank-8 and the random rank-9 tensor.

| pass | list | done | NOT CHECKED at MAXFLOPS 1e12 | not reached | flattenings | unequal 8 vs 9 | deficient (rank below both dims) |
|---|---|---|---|---|---|---|---|
| noV (gN + HN, 3 directions) | prom455_d12.txt, 478 | 296 | 113 | 69 | 1299 | 0 | 248 |
| V (ONLYV VSAT, g >= 2) | 269 of the 478 | 134 | 31 | 104 | 402 | 0 | 60 |

- Everything with cost proxy <= ~3e7 is done; the rest needs > 1e12 flops per flattening (hours per component here; the two noV
  workers finished about 1 component per hour at the end). Sum of component times of the noV pass: 24.8 core-hours, slowest 4239 s.
- The 3-row list prom455_d12_3row.txt (1433 components) was not started.
- Deficient flattenings are frequent at d=12 (248 of 1299) and all are flat between r=8 and r=9. Nearest to full
  (`python3 summ.py logs/noV_results.log logs/V_results.log`):
  ((9,3),(4,3,2,2,1),(4,2,2,2,2)) H1 1535/1535 of 1540; ((9,3),(4,3,2,2,1),(3,3,2,2,2)) H1 1535/1535 of 1540;
  ((11,1),(3,3,3,3),(3,3,3,2,1)) g1 997/997 of 1001; ((8,4),(4,2,2,2,2),(3,3,3,2,1)) g1 and V1 594/594 of 600;
  ((5,3,3,1),(10,2),(3,3,3,3)) g2 2880/2880 of 2940; ((7,5),(4,3,2,2,1),(3,3,2,2,2)) V1 1725/1725 of 1750;
  ((4,4,2,2),(6,6),(4,3,2,2,1)) V2 3450/3450 of 3500.
  Their ranks at r=7 were not computed (a 7|8 growth there would only be the classical range).
- Results: logs/noV_results.log, logs/V_results.log (all 'lam=' lines, seed 5, p = 524287).

## Restart (resumes from the result logs; put them back as /home/user/run/logs/noV_restore.log and V_restore.log first)
```
pip install numpy sympy opt_einsum
WORKERS="0 1" ./run.sh prom455_d12.txt noV 1e12      # finish stage 1e12 (69 not reached), then 1e13 for the 113 skipped
WORKERS="4 5" ./run.sh prom455_d12.txt V 1e12 V      # V-stack pass
./run.sh prom455_d12_3row.txt 3r 1e11                # 3-row sources, not started
```
run.sh paths (/home/user/wt, /home/user/run) are hard-coded; per-direction checkpoints live in the claim directory and are lost on relaunch.
