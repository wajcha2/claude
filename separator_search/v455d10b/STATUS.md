# v455d10b: 455 (C^4 x C^5 x C^5, rank 8 vs 9) degree 10 V-stack pass, slices 1, 4, 7, 10 of 12

Scope: VN (U = full multiplicity space on the source side) for the g >= 2 components at d = 10, never run before.
SLICE=k/12 = positions k mod 12 of the cost-sorted list of g >= 2 components (shared with v455d10a = 0,3,6,9 and
v455d10c = 2,5,8,11); my slices have 458 + 457 + 457 + 457 = 1829 components.  Stages MAXDIM 400, 1000, 3000.  Seed 5,
prime 524287, ranks 8,9.

Code: sweep_v10.py = copy of isotypic_flattenings/sweep_fast.py with (all in the ONLYV+VSAT branch)
* FASTRANK=1: V-stack rank by big455/fastrank.py (copied here) after a blockwise random compression of the stack to
  (min side + 8) x (min side); the stack is never materialised, no VLOCK needed;
* saturation tested only after need, need+1 and all g fillings;
* PR1/PR2 env = probe size (default 8 x 16; run with 2 x 8, at least g+8 probe coordinates are enforced).  At d=10 most
  random fillings vanish and the probes dominated: with PR 2x8 and POOLMULT=1 a g=2 component went 133 s -> 11 s.
  run.sh uses POOLMULT 1 / 2 / 5 for the stages 400 / 1000 / 3000.
Calibration (2026-12-27): 444 d=8 ((6,2),(3,2,2,1),(3,2,2,1)) H1 304/309 (sweep_fast noV); 444 d=9
((6,3),(6,1,1,1),(6,1,1,1)) V1 464/476 with ONLYV=1, FASTRANK=1 and FASTRANK=0; six rank-deficient 455 d=8 V-stacks
identical to hwv455V_d8.log with FASTRANK=1.
The first 5 result lines (logs *_p0.log) were computed with the old settings (PR 8x16, POOLMULT=5).

Run line (run.sh): OPENBLAS_NUM_THREADS=1 ONLYV=1 VSAT=1 MAXTRYMULT=20 FASTRANK=1 PR1=2 PR2=8 POOLMULT=<1|2|5> SLICE=k/12
    MAXDIM=<stage> RESUME=<logs> python3 sweep_v10.py 4,5,5 10 8,9 5
Restart (kills the old runner and workers, resumes from logs incl. '#partial' direction checkpoints): copy this directory
to /home/user/run/v455d10b (live logs must stay outside git), have the campaign branch checked out at /home/user/camp
(or set ISODIR), then   cd /home/user/run/v455d10b && setsid nohup bash run.sh >> runner.log 2>&1 < /dev/null &
Keep the session turn open with foreground waits (tick.sh).

## Progress
2026-12-27T20:11Z: 53 components done (max dim <= 400: 53, <= 1000: 0, <= 3000: 0), 159 directions (137 saturated, 22 rank-deficient), sum of component times 1.1 h.
Hits: 0. Lines with span < g: 0.

Directions NOT closed by saturation (rank-8 rank below the bound min(g n1, n23); both ranks computed):
    lam, g, dims, direction, rank r=8 / rank r=9, bound
    ((6, 2, 1, 1), (6, 1, 1, 1, 1), (3, 3, 2, 1, 1)) g=4 dims=(140, 126, 75) V1 295/295 bound 560
    ((4, 2, 2, 2), (6, 1, 1, 1, 1), (4, 2, 2, 1, 1)) g=5 dims=(10, 126, 126) V2 420/420 bound 630
    ((5, 5), (3, 2, 2, 2, 1), (3, 2, 2, 2, 1)) g=2 dims=(196, 24, 24) V1 247/247 bound 392
    ((6, 2, 1, 1), (5, 2, 1, 1, 1), (2, 2, 2, 2, 2)) g=2 dims=(140, 224, 1) V1 79/79 bound 224
    ((5, 5), (3, 3, 2, 1, 1), (3, 3, 2, 1, 1)) g=3 dims=(196, 75, 75) V1 447/447 bound 588
    ((4, 2, 2, 2), (6, 1, 1, 1, 1), (3, 3, 2, 1, 1)) g=6 dims=(10, 126, 75) V2 625/625 bound 750
    ((4, 2, 2, 2), (6, 1, 1, 1, 1), (6, 1, 1, 1, 1)) g=2 dims=(10, 126, 126) V2 147/147 bound 252
    ((4, 2, 2, 2), (6, 1, 1, 1, 1), (6, 1, 1, 1, 1)) g=2 dims=(10, 126, 126) V3 147/147 bound 252
    ((4, 4, 1, 1), (6, 1, 1, 1, 1), (3, 2, 2, 2, 1)) g=3 dims=(50, 126, 24) V2 273/273 bound 378
    ((6, 2, 1, 1), (6, 1, 1, 1, 1), (3, 3, 2, 1, 1)) g=4 dims=(140, 126, 75) V2 399/399 bound 504
    ((4, 2, 2, 2), (6, 1, 1, 1, 1), (4, 2, 2, 1, 1)) g=5 dims=(10, 126, 126) V3 545/545 bound 630
    ((6, 2, 1, 1), (5, 2, 1, 1, 1), (2, 2, 2, 2, 2)) g=2 dims=(140, 224, 1) V2 75/75 bound 140
    ((5, 2, 2, 1), (5, 2, 1, 1, 1), (2, 2, 2, 2, 2)) g=3 dims=(70, 224, 1) V1 165/165 bound 210
    ((4, 3, 3), (3, 2, 2, 2, 1), (3, 2, 2, 2, 1)) g=6 dims=(70, 24, 24) V1 379/379 bound 420
    ((5, 3, 2), (3, 3, 2, 1, 1), (2, 2, 2, 2, 2)) g=3 dims=(300, 75, 1) V2 210/210 bound 225
    ((5, 5), (3, 3, 2, 1, 1), (3, 3, 2, 1, 1)) g=3 dims=(196, 75, 75) V2 210/210 bound 225
    ((5, 5), (3, 3, 2, 1, 1), (3, 3, 2, 1, 1)) g=3 dims=(196, 75, 75) V3 210/210 bound 225
    ((6, 2, 1, 1), (4, 3, 1, 1, 1), (2, 2, 2, 2, 2)) g=3 dims=(140, 175, 1) V2 125/125 bound 140
    ((6, 2, 1, 1), (4, 3, 1, 1, 1), (2, 2, 2, 2, 2)) g=3 dims=(140, 175, 1) V1 170/170 bound 175
    ((7, 1, 1, 1), (4, 2, 2, 2), (3, 3, 2, 2)) g=2 dims=(84, 200, 126) V1 167/167 bound 168
    ((7, 1, 1, 1), (3, 3, 2, 2), (3, 3, 2, 2)) g=3 dims=(84, 126, 126) V1 251/251 bound 252
    ((7, 1, 1, 1), (6, 1, 1, 1, 1), (5, 2, 1, 1, 1)) g=2 dims=(84, 126, 224) V1 167/167 bound 168
