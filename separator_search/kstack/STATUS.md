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

## Results so far (2026-12-23 11:12 UTC)
455 d=5: 4/4 g>=2 components, d=6: 8/52; 555 size-skipped: 7/108. No separation. In almost all components every one of the
36 keys already has FULL rank at r (455: r=8, 555: r=9); the few non-full keys have the same rank at r-1, r, r+1 (structural
deficiency, no growth). ~10 min per component per core. Container was down 08:55-10:22 (jobs resumed from checkpoints).
Restart: cd /home/user/ks && ./watch.sh (run_in_background), chains chain455.sh / chain555.sh, logs/ck mirrored to /mnt/project-files/kstack/.

## Hits
None.
