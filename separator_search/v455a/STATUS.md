# v455a: 455 (C^4 x C^5 x C^5, rank 8 vs 9) degree 9 V-stack pass, slices k = 0, 3, 6, 9 of 12

Scope: VN only (U = full multiplicity space on the source side), components with g >= 2, seed 5, p = 524287,
`ONLYV=1 SLICE=k/12 MAXTRYMULT=20 VLOCK_GB=1` (+ `VSAT=1` from 10:05Z, `POOLMULT=5` from 11:36Z, hwv_fast._fmod 686991e from 14:01Z, [method] 6f6d049: saturated directions closed early, field xN), stages MAXDIM = 400, 1000, 3000, inf (cheapest first). 192 components per slice.
Code: sweep_fast.py at [method] commits f37bd6b + 48d9731 (by v455b; adopted, my own equivalent edit dropped).

## Calibration (2026-12-23)
* 444 d=8 ((6,2),(3,2,2,1),(3,2,2,1)) noV seed 5: H1 304/309, g1 225/225 -- reproduced.
* 455 d=8 ONLYV on 6 random g>=3 components: all V1/V2/V3 identical to hwv455V_d8*.log.
* 455 d=6 full V-only rerun (52 components with g>=2, equivalent local edit): identical to hwv455V_d6.log.

## Final state of this session (2026-12-23 20:10 UTC, after ~12 h)
* Stage MAXDIM=400: complete for all four slices. Stage 1000: complete for slice 9, a few large-g components left in
  slices 0, 3, 6 (each 0.5-1.5 h: g = 10..27 with a 480/945/980-dim C^5 factor). Stage 3000: slice 9 started (30 done).
* No separator. No direction with span < g. Remaining: about 400 of the 768 components (rest of stage 1000 in slices
  0/3/6, stages 3000 and inf everywhere); at the present rate that is several hundred core-hours.
* Pattern seen: direction-2 V-stacks (source = a 480/945-dim S^l(C^5), g >= 10) are often NOT saturated, with small deficits
  (e.g. 9850/10080, 12850/12960, 9225/9450, 9600 saturated) but always equal on rank 8 and rank 9.
* Lost time: container stopped once right after the first turn ended (08:29-08:41Z); three worker restarts to adopt
  v455b's speed-ups (VSAT, POOLMULT, _fmod) each redid the in-flight direction.

## Restart
`bash separator_search/v455a/launch.sh` (kills own runners, restarts the 4 slices; resumes from logs/, including
'#partial' direction checkpoints). `watch.sh` relaunches if the workers died. Logs: logs/d9V_s<k>_max<M>_<part>.log.

## Progress (2026-12-23 20:09 UTC)
| slice | components done (of ~191) | sum of times (h) |
|---|---|---|
| 0 | 90 | 9.24 |
| 3 | 79 | 9.17 |
| 6 | 86 | 10.33 |
| 9 | 112 | 10.69 |
| all | 367 | 39.44 |

## Hits
None: every V-stack has the same rank on the rank-8 and rank-9 tensors.

## Directions with span < g and unsaturated rank (NOT DONE, to redo with more tries): 0

## Unsaturated directions (V-stack rank below min(g n1, n23), equal on both tensors): 156 of 1101 directions
Rank deficit = bound - rank; the 40 smallest deficits (closest to full rank) and nothing else are listed.
| lam | g | dims | dir | V r8/r9 | bound | deficit |
|---|---|---|---|---|---|---|
| ((6, 1, 1, 1), (3, 3, 2, 1), (3, 3, 2, 1)) | 6 | (56, 280, 280) | 1 | 332/332 | 336 | 4 |
| ((6, 1, 1, 1), (4, 2, 2, 1), (3, 3, 2, 1)) | 7 | (56, 480, 280) | 1 | 388/388 | 392 | 4 |
| ((6, 1, 1, 1), (4, 3, 1, 1), (3, 3, 2, 1)) | 6 | (56, 720, 280) | 1 | 332/332 | 336 | 4 |
| ((6, 1, 1, 1), (4, 3, 1, 1), (4, 2, 2, 1)) | 8 | (56, 720, 480) | 1 | 444/444 | 448 | 4 |
| ((6, 1, 1, 1), (5, 2, 1, 1), (3, 2, 2, 2)) | 2 | (56, 945, 70) | 1 | 108/108 | 112 | 4 |
| ((6, 1, 1, 1), (3, 3, 2, 1), (3, 2, 2, 1, 1)) | 5 | (56, 280, 45) | 1 | 272/272 | 280 | 8 |
| ((6, 1, 1, 1), (4, 2, 2, 1), (3, 3, 1, 1, 1)) | 5 | (56, 480, 50) | 1 | 272/272 | 280 | 8 |
| ((6, 1, 1, 1), (4, 3, 1, 1), (3, 2, 2, 1, 1)) | 5 | (56, 720, 45) | 1 | 272/272 | 280 | 8 |
| ((4, 2, 2, 1), (6, 1, 1, 1), (6, 1, 1, 1)) | 2 | (36, 560, 560) | 2 | 1110/1110 | 1120 | 10 |
| ((4, 2, 2, 1), (6, 1, 1, 1), (6, 1, 1, 1)) | 2 | (36, 560, 560) | 3 | 1110/1110 | 1120 | 10 |
| ((5, 2, 1, 1), (6, 1, 1, 1), (5, 2, 1, 1)) | 6 | (84, 560, 945) | 2 | 3350/3350 | 3360 | 10 |
| ((4, 4, 1), (3, 2, 2, 1, 1), (3, 2, 2, 1, 1)) | 8 | (140, 45, 45) | 1 | 1100/1100 | 1120 | 20 |
| ((6, 2, 1), (3, 3, 2, 1), (2, 2, 2, 2, 1)) | 3 | (420, 280, 5) | 1 | 1240/1240 | 1260 | 20 |
| ((6, 2, 1), (4, 2, 2, 1), (3, 2, 2, 2)) | 6 | (420, 480, 70) | 1 | 2500/2500 | 2520 | 20 |
| ((6, 2, 1), (4, 3, 1, 1), (4, 3, 1, 1)) | 14 | (420, 720, 720) | 1 | 5860/5860 | 5880 | 20 |
| ((6, 2, 1), (5, 2, 1, 1), (3, 2, 2, 2)) | 3 | (420, 945, 70) | 1 | 1240/1240 | 1260 | 20 |
| ((6, 2, 1), (5, 2, 1, 1), (4, 2, 2, 1)) | 11 | (420, 945, 480) | 1 | 4600/4600 | 4620 | 20 |
| ((6, 3), (3, 3, 1, 1, 1), (3, 2, 2, 2)) | 2 | (480, 50, 70) | 1 | 940/940 | 960 | 20 |
| ((6, 3), (4, 2, 1, 1, 1), (3, 2, 2, 2)) | 2 | (480, 105, 70) | 1 | 940/940 | 960 | 20 |
| ((6, 3), (5, 1, 1, 1, 1), (4, 3, 1, 1)) | 2 | (480, 70, 720) | 1 | 940/940 | 960 | 20 |
| ((6, 3), (5, 2, 1, 1), (4, 2, 1, 1, 1)) | 5 | (480, 945, 105) | 1 | 2380/2380 | 2400 | 20 |
| ((3, 3, 2, 1), (5, 1, 1, 1, 1), (4, 2, 1, 1, 1)) | 6 | (20, 70, 105) | 3 | 600/600 | 630 | 30 |
| ((3, 3, 3), (4, 3, 1, 1), (4, 2, 1, 1, 1)) | 5 | (20, 720, 105) | 3 | 495/495 | 525 | 30 |
| ((4, 3, 2), (4, 2, 1, 1, 1), (3, 3, 2, 1)) | 16 | (140, 105, 280) | 2 | 1650/1650 | 1680 | 30 |
| ((4, 3, 2), (4, 2, 2, 1), (4, 2, 1, 1, 1)) | 20 | (140, 480, 105) | 3 | 2070/2070 | 2100 | 30 |
| ((4, 4, 1), (4, 2, 1, 1, 1), (3, 2, 2, 1, 1)) | 8 | (140, 105, 45) | 2 | 810/810 | 840 | 30 |
| ((5, 2, 1, 1), (4, 2, 2, 1), (3, 2, 2, 1, 1)) | 19 | (84, 480, 45) | 2 | 3750/3750 | 3780 | 30 |
| ((5, 2, 2), (4, 2, 1, 1, 1), (2, 2, 2, 2, 1)) | 3 | (160, 105, 5) | 2 | 285/285 | 315 | 30 |
| ((5, 2, 2), (4, 2, 2, 1), (4, 2, 1, 1, 1)) | 14 | (160, 480, 105) | 3 | 1440/1440 | 1470 | 30 |
| ((5, 3, 1), (4, 2, 1, 1, 1), (3, 2, 2, 2)) | 8 | (360, 105, 70) | 2 | 810/810 | 840 | 30 |
| ((6, 2, 1), (4, 2, 1, 1, 1), (3, 2, 2, 1, 1)) | 11 | (420, 105, 45) | 2 | 1125/1125 | 1155 | 30 |
| ((6, 3), (4, 2, 2, 1), (4, 2, 1, 1, 1)) | 6 | (480, 480, 105) | 1 | 2840/2840 | 2880 | 40 |
| ((3, 2, 2, 2), (5, 4), (4, 2, 1, 1, 1)) | 2 | (4, 1470, 105) | 2 | 375/375 | 420 | 45 |
| ((5, 2, 1, 1), (4, 3, 1, 1), (3, 2, 2, 1, 1)) | 18 | (84, 720, 45) | 2 | 3735/3735 | 3780 | 45 |
| ((6, 1, 1, 1), (4, 2, 1, 1, 1), (2, 2, 2, 2, 1)) | 2 | (56, 105, 5) | 1 | 67/67 | 112 | 45 |
| ((6, 1, 1, 1), (5, 1, 1, 1, 1), (3, 2, 2, 1, 1)) | 2 | (56, 70, 45) | 1 | 67/67 | 112 | 45 |
| ((3, 2, 2, 2), (5, 2, 1, 1), (4, 4, 1)) | 3 | (4, 945, 980) | 3 | 2885/2885 | 2940 | 55 |
| ((4, 2, 2, 1), (6, 1, 1, 1), (4, 4, 1)) | 3 | (36, 560, 980) | 3 | 2885/2885 | 2940 | 55 |
| ((5, 3, 1), (5, 2, 1, 1), (2, 2, 2, 2, 1)) | 2 | (360, 945, 5) | 2 | 1745/1745 | 1800 | 55 |
| ((6, 1, 1, 1), (3, 3, 1, 1, 1), (3, 3, 1, 1, 1)) | 3 | (56, 50, 50) | 1 | 109/109 | 168 | 59 |
