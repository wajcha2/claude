# s555a: 555 (rank 9 vs 10) full degree-9 single/stacked sweep, slices k = 0,2,4,6  -- FINAL 2026-12-23 20:08Z

**Result: no separator.** Every flattening computed has the same rank on the random rank-9 and rank-10 tensors
(seed 5, p = 524287). No `SEPARATES` line in any log.

Scope: ../s555_common/only_d9_new_k{0,2,4,6}.txt = 701 of the 1402 not yet tested d=9 components (lists: ../s555_common/README.md).

| status | components |
|---|---|
| gN + HN + VN, three directions (logs/d9_k*) | 100 (all with max Weyl dim <= 400 except a few <= 1000) |
| gN + HN, three directions (logs/d9nov_k*), VN missing | 476 |
| deferred: one flattening > MAXFLOPS = 5e11 (lines `NOT CHECKED`) | 96 (listed at the end of SUMMARY.md) |
| not reached | 29 |
| VN of the 6 prom5_d9 components (only_d9_promV_k{0,2,4,6}) | not started |

Calibration: `ONLY=<file with ((6, 2), (3, 2, 2, 1), (3, 2, 2, 1))> python3 sweep_fast.py 4 8 6,7 5 0 1 noV` -> H1:304/309 SEPARATES
(2.6 s); the same with `SAT=1` and sweep_fast_sat.py (with and without noV) -> identical.

Near-misses: none in the sense of a rank gap. 145 flattenings are rank-deficient (below min of the matrix sizes) with equal
rank on both tensors; full table in SUMMARY.md. Largest ones: H1 2200/2200 of 2400 for source (6,3) (three components),
H1 1675/1675 of 2475 for (7,2), H1 1625/1625 of 2625 for (6,2,1), V1 2245/2245 of 3360 for ((6,1,1,1),(4,2,1,1,1),(4,2,1,1,1)),
V2 3305/3305 of 3360 for ((5,1,1,1,1),(4,2,2,1),(4,2,1,1,1)). All multiplicity spans equal g (no span < g).

Method notes
- `sweep_fast_sat.py` = sweep_fast.py + `SAT=1`: when the rank-9 ranks of a direction all reach their a-priori bounds the
  rank-10 flattenings are skipped (marked `sN:1/1`); non-saturated directions are computed for both tensors as before.
- V-stacks cost ~8x the gN+HN pass above Weyl dim ~400 (K = min(g n1, n23) columns), so since 11:55Z the order is
  noV MAXDIM 1000 -> noV MAXDIM 3000 (MAXFLOPS 5e11) -> V-stacks (ONLYV=1 VSAT=1) MAXDIM 1000 -> promV -> V-stacks 3000.
- Timings (one core): gN+HN+VN 5 s - 30 min per component up to dim 400; noV 1-16 min per component up to dim 2625.
- Lost time: container reclaimed 08:30-09:56Z (session idle; fixed by foreground `hold.sh` waits); log writes lost
  12:25-12:53Z (git autostash replaced tracked logs under the writers; recovered from /proc fds; live logs now outside git).

What remains (this half): VN for 476 components (g >= 2 ones), the 96 deferred + 29 unreached components (raise MAXFLOPS,
e.g. `MAXFLOPS=1e14`; `grep -v 'NOT CHECKED'` the resume logs first), VN of 6 promV components.

Restart (resumes from logs/): `cd separator_search/s555a && for k in 0 2 4 6; do setsid nohup ./run_worker.sh $k >/dev/null 2>&1 & done`
then keep the session busy with `./hold.sh 560` in the foreground (relaunches dead workers, stops on a hit); `./push.sh`
snapshots the live logs (/home/user/work/s555a_live/logs, seeded from logs/ on a fresh container) and pushes.
