# kz455: Koszul-of-isotypic degree law for 455 (rank 8 vs 9)

Agent kz455 (Opus), started 2026-12-24 07:10 UTC, finished 18:30 UTC, 4 cores, OPENBLAS_NUM_THREADS=1, one process per core.
Code: ../big555/big.py (k=1 flattenings of (stacked) isotypic tensors, plain factors on the small side full, both
orientations) run with ns=4,5,5 through run.sh; neighbors.py = d+1 neighbours (one box added to each partition) of
hit components, marked new / done-by-big455.

## Calibration (555 d=6 7|8 hits of big555), all reproduced
- (222|222|3111) gen Koszul V1+2, m=(46,11,70) 3850x7590: r=6/7/7'/8 = 2120/3780/3780/3850 with seed 11, seed 12,
  and seed 11 PRIME=524269 (logs/cal555a_*.log).
- (3111|3111|51) gen Koszul V1+1, m=(70,11,350) 3850x3850: 2035/3553/3553/3850, seed 12 PRIME=524269 (logs/cal555b_p2.log).

## 455 degree law
- d=6 (q=6, climb to 9; 12 components = 455 analogues of the 555 hits with A-partition <= 4 rows; dpmax 3,
  2-factor wedges dp=1; logs/d6{a,b,c}.log): every component separates 6|7; 7|8 separators:
  (222|222|3111) gen V1+1 m=(5,50,70) 3500x6125: 1715/3493/3500 (r=6/7/8); m=(10,15,70) 1050^2: 560/1043/1050;
  (2211|3111|51) gen V2+1 m=(5,70,50) 3500x6125: 3345/3492/3500; V0+1 m=(6,70,50) 420x750: 357/399/405/405.
  No flattening is below full at r=8 except constant structural deficits. => 455 sensitivity at d=6 is 7|8, as in 555
  (and 7|8 is the classical level for 455: sigma_7(455) is cut out by Strassen's equations).
- d=7 (q=8, climb to 9): 35 neighbours of the three d=6 hit components (nb7.txt). 10 not in big455's d7k1 log: all
  configs (Koszul p=1..3 on one factor, 2-factor wedges dp=1, gen + stacked places; l7n1/l7n2). 25 already in big455
  d7k1 (single wedge dp<=2): only what big455 did not run, 2-factor wedges (d7om) and Koszul p=3 (d7o3).
  Stacked places of all 17 g>=2 components were RERUN with the fixed big.py (kz555d7/big.py; the shared big555/big.py
  corrupted Y4(q+1) in place for stacked places) -> d7nfix1/2, d7ofix.  Result: every flattening full at r=8 or with a
  constant structural deficit (rank(8) = rank(9)); NO 8|9.
- d=7 r=7 probe (d7q7_genonly + d7q7f, single Koszul p<=2, all places, 25 comps): 7|8 only, tiny deficits:
  (4111|31111|511), (4111|31111|61), (4111|31111|52) gen V1+2 m=(20,12,60) 3960x4400: 3952/3960 (r=7/8);
  (3211|31111|511), (3211|31111|52) gen and place 2, V0+1 m=(20,15,100) 2000x2850: 1944/1945/1945 (r=7/8/9).
  => the deficit at the last sensitive level SHRINKS (d=6: 7, d=7: 8 and 1); the 455 family does not climb to 8|9 at d=7.
- d=8 family: 38 neighbours of the five d=7 7|8 components not done by big455 (nb8new.txt).
  Single Koszul p=1..3, gen + stacked places (d8f1/d8f2, ~2000 flattenings): NO 8|9 (only constant structural deficits).
  r=7 probe (d8q7, gen, Koszul p<=2): everything full at r=7 except (3221|41111|5111) gen V0+1 m=(15,35,185)
  2775x3675: 1991/2757/2760/2760 (r=6/7/8/9), deficit 3 -> sensitivity at d=8 is LOWER than at d=6/7 in this family.
  2-factor wedges dp=(1,1): gen all 38 (d8m), stacked places of the 28 g>=2 comps 27/28 (d8ms/d8msr): NO 8|9.
- big455 queues continued with big455's own bigscan.py (it copies its input, so not affected by the big.py bug),
  single wedge dp<=2, q=8 (b7, b8; runbig.sh; skip_d7/skip_d8.txt exclude components covered above):
  d=7 +108 comps (now 274+108+10 = 392 of 639), d=8 +172 comps (now 175+172+38 = 385 of 1578). NO 8|9.
Total here: ~6500 big.py flattenings + ~15700 bigscan flattenings.

## Hits
None (no 8|9).  Best near-misses are 7|8 (classical level for 455): d=6 (222|222|3111) gen V1+1 m=(5,50,70)
1715/3493/3500 (r=6/7/8); d=7 (4111|31111|511) gen V1+2 m=(20,12,60) 3952/3960 (r=7/8); d=8 (3221|41111|5111) gen V0+1
m=(15,35,185) 2757/2760 (r=7/8).

## Conclusion
The 555 "degree law" (d=5 6|7, d=6 7|8) has a 455 counterpart at d=6 (7|8), but it does not continue: at d=7 and d=8
the neighbours of the hits only reach 7|8 with deficits 8, 1, 3 (vs 7 at d=6), and at d=8 almost every flattening is
already full at r=7.  For 455 the Koszul-of-isotypic sensitivity seems stuck at the classical Strassen level 7|8.

## What remains
- big455 queues: d=7 247 comps, d=8 ~1190 comps (costlier ones), single wedge.
- d=8 family stacked 2-wedge: 1 comp; multi-wedge with dp=2 not run at d>=7.

## Restart
    cd separator_search/kz455 && mkdir -p /home/user/kzrun && cp logs/*.log /home/user/kzrun/   # logs are resumable
    # big455 queues (resume from big455 logs + ours + skip lists):
    SKIP=$PWD/skip_d7.txt nohup setsid sh runbig.sh b7 ../big455/logs/d7k1.log 7 8 --smax 4000 --ent 4e7 --nwedge 1 &
    SKIP=$PWD/skip_d8.txt nohup setsid sh runbig.sh b8 ../big455/logs/d8k1.log 8 8 --smax 3000 --ent 3e7 --nwedge 1 &
    # d=8 family stacked 2-wedge rest:
    Q=8 nohup setsid ./run2.sh d8ms 8 l8g2.txt --S 4000 --S2 8000 --E 1e8 --dpmax 1 --cfgs multi --maxwedge 2 --place 0,1,2 --minside 300 --climb 8 &
run.sh / run2.sh use the FIXED ../kz555d7/big.py (run2.sh relaunches after the 7000 s timeout).  Never pkill by a
pattern that appears on your own command line (it kills the calling shell).
Verification of a hit: big.py with --only/--msfix of the hit, --seed 11 / 12 and PRIME=524269.
