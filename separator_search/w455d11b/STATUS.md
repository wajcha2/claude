# w455d11b: 455 = C^4 x C^5 x C^5, rank 8 vs 9, single isotypic flattenings and full stacks at d = 11 (odd half)

FINAL 2026-12-27 04:35Z (about 9 h of 4-core time; stopped early because the container restarted three times in the last hours and each restart loses the multi-hour direction in progress, at a yield of ~1 component/hour). **No separator: every computed rank (gN, HN, VN) is the same on the random rank-8 and
the random rank-9 tensor** (no near-miss either: zero unequal pairs).

## Scope
Lists by w455d11a in ../w455_common/: tier 1 = 2-row sources (481), tier 2 = 3-row sources (2092); this agent takes the
`_odd` files (240 and 1046 components). No deficiency filter (see ../w455_common/NOTE_w455d11b.md: the 444 d=8 calibration
separator H1 304/309 is deficient at the generic rank, bound 360, so the non-deficiency screen would have discarded it).
Tool: stock isotypic_flattenings/sweep_fast.py, seed 5, p = 524287, MEMCAP=67108864 MAXTRYMULT=20 POOLMULT=5,
noV pass (gN + HN, 3 directions) and V pass (ONLYV=1 VSAT=1, g >= 2), MAXFLOPS stages 1e11 then 1e12.

## Calibration (reproduced 2026-12-24)
444 d=8 ((6,2),(3,2,2,1),(3,2,2,1)) H1 304/309 (r 6|7); 444 d=9 ((8,1),(3,3,3),(3,3,2,1)) g1 396/400;
445 d=8 `ONLY=((3,3,2),(3,2,2,1),(6,2)) sweep_fast.py 4,4,5 8 7,8 5 0 1 noV` g3 663/675 (r 7|8).

## Done (final)
| pass | list | checked | left above the cap / not reached | separations |
|---|---|---|---|---|
| noV (gN, HN) | tier 1 odd (240) | 131 (stage 1e11 complete: 78; stage 1e12 partial) | 109 | 0 |
| V (VN, g >= 2) | tier 1 odd (181 with g >= 2) | 56 (stage 1e11 complete: 41; stage 1e12 partial) | 125 | 0 |
| noV (gN, HN) | tier 2 odd (1046) | 75 (stage 1e11, first 145 positions only) | 971 | 0 |
Largest ranks reached: g2 5775/5775 for ((3,3,3,2),(7,4),(6,2,2,1)); V1 3300/3300 for ((8,3),(3,3,3,2),(3,3,2,2,1)).
Timing: ~1e9 flops/s per core; at d = 11 a flattening of the remaining tier-1 components costs 3e11..1e12 flops
(5..20 min), a component 1..3 h; 14 components have a flattening above 1e12 flops (up to 8e12).
Result lines: logs/*.log ('lam=' lines; 'NOT CHECKED (MAXFLOPS ..)' = above that stage's cap; 'xN:m/m' = V-stack closed by
saturation after m fillings). `python3 summ.py` (run in the run dir) prints the table numbers.

## Restart
```
cd separator_search/w455d11b            # run dir $RUN (default /home/user/run), logs in $RUN/logs; copy logs/ there first
for p in $(cat /home/user/run/pids); do kill $p; done; rm -f /home/user/run/pids
./launch.sh t1 1e12 2          # noV pass tier 1, 2 workers (resumes from all t1_noV logs incl. '#partial' checkpoints)
./launch.sh t1 1e12 2 V        # V pass tier 1
./launch.sh t2 1e11 4          # tier 2 noV, continues at position ~145 of 1046
./stat.sh; ./sync.sh "message" # status; copy logs into the repo and push
```
Note: sync.sh strips the '#partial' checkpoint lines from the pushed logs, so a restart from the repo copy redoes the
components that were in progress.
