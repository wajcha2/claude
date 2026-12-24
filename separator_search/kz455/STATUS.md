# kz455: Koszul-of-isotypic degree law for 455 (rank 8 vs 9)

Agent kz455 (Opus), started 2026-12-24 07:10 UTC, 4 cores, OPENBLAS_NUM_THREADS=1, one process per core.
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
  configs (l7n1/l7n2). 25 already in big455 d7k1 (single wedge dp<=2): only the configs big455 did not run, 2-factor
  wedges (d7om) and Koszul p=3 (d7o3).  RUNNING.

## Hits
None so far.

## Restart
    cd separator_search/kz455 && cp logs/*.log /home/user/kzrun/   # logs are resumable
    ARGS="--S 4000 --S2 8000 --E 1e8 --dpmax 3 --maxdpmulti 1 --maxwedge 2 --minside 300 --climb 8"
    Q=8 nohup setsid ./run.sh d7n1 7 l7n1.txt $ARGS &  ;  Q=8 nohup setsid ./run.sh d7n2 7 l7n2.txt $ARGS &
    Q=8 nohup setsid ./run.sh d7om 7 l7old.txt $ARGS --cfgs multi &
    Q=8 nohup setsid ./run.sh d7o3 7 l7old.txt --S 4000 --S2 8000 --E 1e8 --dpmax 3 --mindp 3 --cfgs koszul --minside 300 --climb 8 &
Verification of a hit: big.py with --only/--msfix of the hit, --seed 11 / 12 and PRIME=524269.
