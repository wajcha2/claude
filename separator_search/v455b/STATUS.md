# v455b: 455 (C^4 x C^5 x C^5, rank 8 vs 9) degree 9 V-stack pass, slices 1, 4, 7, 10 of 12

Scope: VN (U = full multiplicity space on the source side) for the g >= 2 components at d = 9 (2294 of the 3339
components; 12 slices, v455a = 0,3,6,9, v455b = 1,4,7,10, v455c = 2,5,8,11; about 191 components per slice).
Slicing: SLICE=k/12 = positions k mod 12 of the cost-sorted list of g >= 2 components (before the MAXDIM filter).

Method commits (isotypic_flattenings/sweep_fast.py): f37bd6b ONLYV=1 + SLICE=k/n, 48d9731 MAXTRYMULT.
Calibration (2026-12-23): 444 d=8 ((6,2),(3,2,2,1),(3,2,2,1)) H1 304/309 reproduced (noV); 444 d=9
((6,3),(6,1,1,1),(6,1,1,1)) V1 464/476 reproduced with ONLYV=1; 6 d=8 455 components: VN equal to hwv455V_d8.log.
Found on the way: with the default cap on filling tries a direction can end with span < g (444 d=9 component above,
seed 5, direction 3: span 1, V3 56/56 instead of 112/112).  My runs use MAXTRYMULT=20; lines with span < g are to be rerun.

Run: seed 5, default prime 524287, stages MAXDIM = 400, 1000, 3000, inf per slice, one process per core.
Logs: logs/V455_d9_s<k>_m<MAXDIM>_p<part>.log (+ .err).
Restart (kills my workers, clears claims, resumes from the logs incl. per-direction checkpoints):
    cd separator_search/v455b && setsid nohup bash run.sh >> runner.log 2>&1 &

## Progress
(see the end of this file, updated at each push)
