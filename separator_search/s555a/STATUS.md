# s555a: 555 (rank 9 vs 10) full degree-9 single/stacked sweep, slices k = 0,2,4,6

Scope: components of ../s555_common/only_d9_new_k{0,2,4,6}.txt (702 of the 1402 not yet tested components; gN + HN + VN,
three directions), then VN for ../s555_common/only_d9_promV_k{0,2,4,6}.txt (6 of 12). Lists: ../s555_common/README.md.

Calibration (2026-12-23 08:25Z): `ONLY=<file with ((6, 2), (3, 2, 2, 1), (3, 2, 2, 1))> python3 sweep_fast.py 4 8 6,7 5 0 1 noV`
gives H1:304/309 (SEPARATES), 2.6 s. OK.

Run: started 2026-12-23 08:35Z, 4 workers (one per core), stages MAXDIM 400, 1000, 3000. Logs: logs/d9_k<k>_part<n>.log
(result lines `lam=...`), logs/runner.log (stage ends, relaunches).

Restart (resumes from the logs): `cd separator_search/s555a && for k in 0 2 4 6; do setsid nohup ./run_worker.sh $k >/dev/null 2>&1 & done`
(`./watch.sh` relaunches dead workers and stops on a hit).

## Progress
see bottom of this file (updated at each push)
