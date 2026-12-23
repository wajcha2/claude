# v455a: 455 (C^4 x C^5 x C^5, rank 8 vs 9) degree 9 V-stack pass, slices k = 0, 3, 6, 9 of 12

Scope: VN only (U = full multiplicity space on the source side), components with g >= 2, seed 5, p = 524287,
`ONLYV=1 SLICE=k/12 MAXTRYMULT=20 VLOCK_GB=1`, stages MAXDIM = 400, 1000, 3000, inf (cheapest first). 192 components per slice.
Code: sweep_fast.py at [method] commits f37bd6b + 48d9731 (by v455b; adopted, my own equivalent edit dropped).

## Calibration (2026-12-23)
* 444 d=8 ((6,2),(3,2,2,1),(3,2,2,1)) noV seed 5: H1 304/309, g1 225/225 -- reproduced.
* 455 d=8 ONLYV on 6 random g>=3 components: all V1/V2/V3 identical to hwv455V_d8*.log.
* 455 d=6 full V-only rerun (52 components with g>=2, equivalent local edit): identical to hwv455V_d6.log.

## Restart
`bash separator_search/v455a/launch.sh` (kills own runners, restarts the 4 slices; resumes from logs/, including
'#partial' direction checkpoints). `watch.sh` relaunches if the workers died. Logs: logs/d9V_s<k>_max<M>_<part>.log.

## Progress / hits
See the table below (updated at each push).
