# kstack: Koszul flattenings of STACKED isotypic tensors (455 r8|9, 555 r9|10)

Agent: thread "Test Koszul flattenings of stacked isotypic tensors" (Opus), started 2026-12-23 08:16 UTC.

## Scope
Koszul flattenings Lambda^p A' (x) B^* -> Lambda^{p+1} A' (x) C (p = 1, 2, both orders of B, C) of the stacked isotypic tensor
Y4 in U^* (x) S^{l1} (x) S^{l2} (x) S^{l3}, U = full multiplicity space (g >= 2):
W s = wedge the stacked factor U^*(x)S^{ls}; V f / H f = wedge plain factor f, the g Koszul matrices stacked by rows / columns.
A -> A' = C^m random quotient, m = largest with matrix entries <= BUDGET (full dimension when it fits).
Key names: kind, factor, swap, p (e.g. W102 = wedge stacked factor 1, unswapped, p = 2).

## Before this agent (isotypic_flattenings/kstack5_done.log, koszul_stack.py, size cap 4e6)
C^5 r9|10: d=5 1/2, d=6 6/24, d=7 32/121 components computed, none; 108 size-skipped (list: skip555.txt).

## Code
kstack2.py (copy here; run it from isotypic_flattenings/, it imports hwv, hwv_fast, isoflat, specialU):
factor dims n1,n2,n3; profile ranks; per-component checkpoints; claims for several workers; PRIME / SEED env.
Order: rank r first; keys already of full rank at r cannot separate and are not evaluated further; r+1 and the profile
rank r-1 only for the remaining keys; a second rank-r tensor (low2) for any key with rank(r) < rank(r+1).
EXTRA=0 (exactly dim random orbit points per factor = a basis; with EXTRA=2 an unprojected wedged factor is embedded
in a bigger space, which changes the Koszul map).
run.sh NAME ns d ranks worker nworkers (logs /home/user/ks/logs/NAME.wW.log, checkpoints /home/user/ks/ck/NAME).

## Calibration
444 d=5 ((3,1,1),(2,2,1),(2,2,1)) g=1 (GMIN=1, KINDS=W, BUDGET=3e7, EXTRA=2): W102 / W202 at m=14 (matrix 3458x8008):
rank 3264 at r=6 vs 3276 at r=7 -> the known Koszul separator (drop 12, as at m=8: 996/1008) is reproduced.
Note: 444 has no g >= 2 component for d <= 4, so stacking cannot lower the 444 separating degree below 5.

## Runs (2026-12-23)
- k455_d5: 4,5,5 d=5 g>=2 (4 components), ranks 8,9,7, BUDGET 1.5e7, 2 workers.
- k555_skip: the 108 size-skipped C^5 components (d=5,6,7), ranks 9,10,8, BUDGET 1.5e7, MAXGRID 3e7, 2 workers.

## Final results (2026-12-23 19:40 UTC, ~11.5 h)  -- NO SEPARATOR
Every result: exact mod 524287, seed 71, ranks r-1, r, r+1; 36 keys per component (W/V/H x factor x swap x p=1,2).
- 455 r8|9, stacked U = M (g >= 2): d=5 4/4, d=6 51/52 (((4,2),(4,2),(4,2)) not run: grid 4.4e7), d=7 135/269 (cheapest
  first; the rest not run). No 8|9.
- 455 g=1 (Koszul of the isotypic tensor, generic functional): d=4 28/28, d=5 82/82. No 8|9. d=6, d=7 not run.
- 555 r9|10, the 108 components koszul_stack.py had skipped for size: 34/34 with grid <= 3e7 and 14 of the 35 with grid
  3e7..1e8 (skip555big.txt) computed; 39 with grid > 1e8 not run. No 9|10.
- 444 control (r6|7) stacked g>=2: d=5 2/2, d=6 23/23: no 6|7, but many 5|6 hits, e.g. ((4,2),(3,1,1,1),(3,1,1,1)) W101
  794/1224/1224 at r=5/6/7, ((4,1,1),(3,2,1),(3,1,1,1)) V101 2940/3752/3752. Stacking does not beat the known g=1 Koszul
  separators (d=5,6) in 444, and 444 has no g>=2 component for d <= 4, so it cannot lower the degree.
- Pattern: in almost every component all keys already have FULL rank at r. Non-full keys are either constant over
  r-1, r, r+1 or separate one level too low (r-1 | r), never r | r+1.
- Best near-misses (r-1 | r, saturated at r):
  455 d=6 ((2,2,1,1),(4,1,1),(3,1,1,1)) V011 819/825/825 (r=7/8/9);
  455 d=7 ((5,1,1),(3,1,1,1,1),(2,2,1,1,1)) W101 2400/2484/2484; ((5,2),(2,2,1,1,1),(2,2,1,1,1)) W101 1500/1540/1540;
  ((3,2,1,1),(4,2,1),(2,2,1,1,1)) g=4 H211 1908/1920/1920;
  455 g=1 d=4 ((2,1,1),(3,1),(2,2)) W002 2756/2775/2775 (7|8; sigma_7(455) is classical anyway).
- Calibration: 444 d=5 ((3,1,1),(2,2,1),(2,2,1)) W102 m=14: 3264 (r6) / 3276 (r7) -> known separator reproduced.

## What remains
455 stacked d=7 (134 costlier components), 455 g=1 d=6/7, 555 21 components with grid 3e7..1e8 and 39 above 1e8, partial
stacks (PARTIAL=k), larger BUDGET (m). Given that everything saturates at r, larger m / partial stacks look unpromising.

## Restart
git checkout claude/project-thread-f3jfns; cp separator_search/kstack/kstack2.py isotypic_flattenings/;
mkdir /home/user/ks; copy run.sh chain455.sh chain555.sh watch.sh skip555*.txt there and the logs into /home/user/ks/logs
(RESUME skips logged components); then cd /home/user/ks && ./watch.sh as a run_in_background task (relaunches the chains),
or a single job, e.g.  EXTRA=0 BUDGET=1.5e7 MAXGRID=1e8 LAMS=skip555big.txt ./run.sh k555_skipbig 5 7 9,10,8 0 1
Note: the container sleeps ~5-10 min after the agent's turn ends even with a background watcher.

## Hits
None.
