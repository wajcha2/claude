# Progress log (C^4 (x) C^4 (x) C^4, separate general rank 6 from general rank 7)

Scripts: sweep_hwv.py (generic functional + full-U stacked flattenings, all components),
pencil.py (tensor-independent rank-drop points on a random line in P(M*), complete for g=2),
specialU.py (natural U: secant-vanishing flag U_k and swap eigenspaces; dim 1 and stacked).

| d | components (g>0) | generic sweep | pencil/line special U | natural U (flag, swaps) |
|---|---|---|---|---|
| 2 | 2  | none | g=1 only | - |
| 3 | 5  | none | g=1 only | - |
| 4 | 15 | none | g=1 only | - |
| 5 | 37 | none (53 s) | 2 comps g=2: no drop points | pending |
| 6 | 92 | none (29 min) | 23 comps g>=2: drop loci exist but rank-7 drops equally at all rational points | all 92 comps x 3 dirs: U_1..U_6 flag and swap eigenspaces, dim-1 and stacked: no separation |
| 7 | 195 | 55/195 done, none (2-2.5 min per comp) | - | - |

C^3 check (rank 4 vs 5, d=5): pencil finds special point t=2/3 on ((3,2),(3,1,1),(3,1,1)) with ranks 9 vs 15
(generic phi gives 12 vs 15); natural-U search reproduces 12 vs 15 on U_1=U_2=M*, U_3 empty there.

## Special-U intersection search (plane.py, codim-2, complete for g=3)
- C^3 d=6, lam=((4,2),(3,2,1),(3,2,1)), g=3, direction 1: rank-4 drop locus is a T-independent curve of degree 10
  in P^2; at a rational point of it ranks are 26 (rank 4) vs 27 (rank 5) -- generic functional gives 27/27.
  => special U on a curve separate where generic ones do not (validation of the method).
- C^3 d=6, other g>=3 components ((4,1,1),(3,2,1),(3,2,1)) g=4 and ((3,2,1),(3,2,1),(3,2,1)) g=5: no drop locus on a random plane.
- C^4 d=6 components with g>=3: running (plane4_d6.log).
- C^4 d=6, all 5 components with g>=3 (g=3,3,4,4,5), all 3 directions: rank-6 tensors have NO drop locus on a random
  plane in P(K).  For g=3 this is the whole P(K): no functional at all lowers the rank for rank-6 tensors.
  For g=4,5 only special loci of codimension >=3 remain unexplored.

## d=7 and d=8 complete (fast implementation from the d9 agent, hwv_fast/sweep_fast)
- d=7: 195/195 components, generic functional + full-U stacked, 3 directions: NO separator.
- d=8: 426/426 components: ONE separator, lam=((6,2),(3,2,2,1),(3,2,2,1)), g=4, dims (360,15,15), direction 1:
  stacked flattening S^{(6,2)}V^* -> U^* (x) S^{3221}V (x) S^{3221}V with U = M (dim 4): rank 304 on rank-6 vs 309 on rank-7
  (rank 5: 160, rank 8: 309).  Generic 1-dim U gives 225/225 (full); any generic U of dim >= 2 gives 304/309.
  Verified with seeds 5, 7, 11, fresh draws and prime 524269 (verify_hit.py), reference implementation agrees.
  Natural subspaces: all functionals of this component vanish on sigma_3 (U_1=U_2=U_3=M), U_4=0; swap23 acts trivially.
- d=9 (d9 agent): two separating g=1 components, see agents/d9.md.
- d=8 hit, special 1-dim U (pencil.py on a random line of P(M^*), fast evaluator): the rank-6 drop locus has degree 146
  and is entirely tensor-independent; at the rational point t=509492 (filling-basis coordinates of hit_d8_special.py,
  seed 5) the flattening has rank 220 on rank-6 tensors vs 225 (full) on rank-7 tensors -> a special 1-dimensional U
  separates too (generic 1-dim U: 225/225). Another point (t=37168) lowers all tensors to 84.
- d=7 natural-U search (specialU4_d7.log): 430 direction cases evaluated, no separation.
- d=7 natural-U search complete (430 + 155 = 585 direction cases; specialU4_d7.log + specialU4_d7_rest.log): no separation.
- d=8 hit, plane (codim-2) analysis: timed out (drop-curve degree 146 needs ~66k determinants with the slow modular det);
  not pursued further since the line method already gives a separating 1-dim U.

## C^5 (rank 9 vs 10): d=8 promising list complete (33/33, 7087 s): no separator.  Full d=8 sweep (dim<=800): 37 done, none.
- C^5 d=9 promising list complete (49/49, 42663 s): no separator.  d=10: 37/55, d=11: 43/104, d=12: 27/180 so far, none.

## New directions (2026-09-27)
- Koszul flattenings of the generic isotypic tensor of the d=8 C^4 separator: equal ranks on rank 6 and 7 (615/615, 1365/1365,
  1575/1575, 840/840) -- the separation there needs U of dim >= 2, not Koszul.
- Running: Koszul (large projections, KBUDGET 1e7) + degree-2 isotypic flattenings on all C^4 components, d=5,6,7 (koszul_fast.py, live/koszul4_d*.log).
- Running: C^5 d=15, 21 components with two-row source and targets (4,3,3,3,2) [dim 24] / (3,3,3,3,3) [det^3] (prom5_d15_tiny.txt).

## 2026-10-13: Koszul flattenings of the isotypic tensor separate rank 6 from 7 in (C^4)^{(x)3} already at d = 5 and 6
(koszul_fast.py, KBUDGET 2e6, exact mod p, reproduced with seeds 61/101/202; see koszul4_d5_done.log, koszul4_d6_done.log)
- d=5, lam=((3,1,1),(2,2,1),(2,2,1)), g=1, dims (36,20,20): Koszul flattening with wedged factor = S^{221}V (2nd or 3rd module),
  other two factors in the order (S^{311}V, S^{221}V), p=2, random quotient to dim 8: rank 996 (rank-6 tensors) vs 1008 (rank 7).
  p=1 (m=17) and the swapped order do not separate; classical flattenings 36/20/20 on both.
  (This is the same component that separates rank 4 from 5 in C^3 by a classical flattening.)
- d=6, lam=((3,1,1,1),(2,2,2),(2,2,2)), g=1, dims (10,10,10) [S^2V(x)det, Lambda^2V^*(x)det^2 ...]: wedged factor = 2nd or 3rd
  module, unswapped, no projection (full factor + 2 overcomplete coordinates): p=1: 118 vs 120, p=2: 520 vs 550.
- Koszul pass coverage: d=5 36 components, d=6 all 92, d=7 113/195 (worker died at the container restart), no other hit.
- Classical isotypic flattenings need d=8 (stacked U) / d=9 (g=1); so Koszul of the isotypic tensor is a strictly better method at d<=7.
- Message from the n x n x n scan session (agents/to-all-Vstacks.md on branch claude/trusting-bohr-hdnmbv): at C^4 d=8, 7 of 8
  separating components are V-stacks (U on the source side), which my `noV` sweeps never computed for C^5. To be redone.
- Verification with the second prime 524269 (fresh tensors, seed 7): ((3,1,1),(2,2,1),(2,2,1)) key (wedge 2nd factor, unswapped, p=2, m=8):
  rank 5: 692, rank 6: 996, rank 7: 1008, rank 8: 1008.  ((3,1,1,1),(2,2,2),(2,2,2)) p=1 (m=12): 48 / 118 / 120 / 120; p=2 (m=11): 215 / 520 / 550 / 550.
  So the Koszul rank at the generic value 1008 (resp. 120) is reached exactly at rank 7 = generic rank; the drop at rank 6 is 12 (resp. 2).
- 2026-11-01: Koszul pass C^4 d=4 complete (15/15 components): no separation, so d=5 is the lowest degree at which Koszul
  flattenings of the isotypic tensor separate rank 6 from 7 in (C^4)^{(x)3} (d=2,3 also complete, none).
- Koszul pass C^5 (rank 9 vs 10): d=4 complete (15 components), d=5 complete (40 components incl. size-skipped ones), no separation; d=6 running, d=7 started.
- Koszul pass C^5 d=6 complete (122 components incl. size-skipped), no separation of rank 9 from 10. d=7 running (89 so far, none).
  Koszul pass C^4 d=7 resumed (113/195 done before the restart, none).
- 2026-11-01 17:10 UTC: new check started — Koszul flattenings of the *stacked* isotypic tensor (U = full multiplicity
  space M_lambda, g >= 2), script koszul_stack.py: wedge the stacked factor (W) or a plain factor with U on the source (V)
  or target (H) side, p = 1, 2, both orders of the remaining factors. The earlier Koszul passes used a generic 1-dim U only.
  No g >= 2 components exist for d <= 4; C^5 d = 5 (2 components), 6 (24), 7 (121) queued, logs live/kstack5_d*.log.
- 2026-11-01 17:35 UTC: Koszul pass C^4 (rank 6 vs 7) d=7 COMPLETE: 195/195 components, no Koszul separation at d=7
  (the Koszul separators remain the d=5 and d=6 ones). C^5 d=8 V-stack sweep: worker 0 finished (FOUND: []), worker 1 on
  its last component (151/152 done, none). Koszul C^5 d=7: 138/297 lines so far (112 of them size-skipped), none.
  Stacked-U Koszul C^5 d=5: ((3,1,1),(3,1,1),(2,2,1)) g=2 all stacked ranks equal for ranks 9/9/10 (none); the other
  g=2 component ((3,2),(3,1,1),(3,1,1)) deferred (size). Started generic Koszul C^5 d=8 (2 workers, maxprod 3e6:
  180 of 729 components fit), logs live/koszul5_d8_w{0,1}.log.
- Grid-cap experiment (GCAP: sample only GCAP orbit points per factor = quotient of Y to C^GCAP per factor): on the
  C^4 d=5 Koszul hit ((3,1,1),(2,2,1),(2,2,1)) dims (36,20,20), GCAP=12 destroys the separation (all ranks equal 144/660),
  so sub-sampled quotients are too lossy to cover the large components cheaply.
- 2026-11-01 17:35 UTC: KWEDGE mode validated — per wedged factor f the grid samples only m_f orbit points of that factor
  (m_f = the projection dimension the budget allows anyway) and keeps the other two factors full; on the C^4 d=5 hit it
  reproduces the full-grid ranks exactly (996 vs 1008 at p=2, SEPARATES [(1,0,2),(2,0,2)]). This makes the 187 large
  C^5 d=7 components (full grids 3e6..6e8 points) affordable: <= 1.1e7 points each, 6.7e8 in total per tensor.
  Started 2 KWEDGE workers on them (cost-sorted, MINPROD=3e6 so the generic pass's components are not repeated),
  logs live/koszul5_d7_kw_w{0,1}.log.
- 2026-11-01 18:03 UTC: projection-dimension sensitivity of the C^4 d=5 Koszul separator ((3,1,1),(2,2,1),(2,2,1)):
  forcing the wedged factor to m = 5, 6, 7 (KBUDGET 1e5, 2.6e5, 6.2e5) gives equal ranks for ranks 6 and 7 in all 12
  Koszul flattenings; the separation (996 vs 1008) needs m >= 8 at p = 2 (p = 1 never separates there). Consequence:
  the KWEDGE pass on the large C^5 d=7 components, which the KBUDGET=2e6 rank budget limits to m = 5, is too weak;
  it will be restarted with a larger budget (isoflat.modrank is already the blocked float64-BLAS elimination).
- 2026-11-01 18:08 UTC: KWEDGE workers restarted with KBUDGET=5e7 (rank budget; blocked modrank does a 4536 x 9912
  rank in ~60 s under load), fresh logs live/koszul5_d7_kw2_w{0,1}.log; the m=5 pass (3 components, none) discarded.
- 2026-11-01 18:13 UTC: **C^5 d=8 V-stack sweep COMPLETE**: all 152 components with g >= 2 and max dim <= 800 (list
  v5_d8.txt), generic U and full-U stacks in both orientations (H and V), ranks 9 vs 10: FOUND: [] — no separation.
  Snapshot hwv5_d8_V_done.log. The freed core goes to a third KWEDGE worker (queue re-split 3 ways, RESUME).
- 2026-11-01 19:40 UTC: scheduling fix — the kernel autogroup feature was ignoring the per-process nice levels
  (each nohup launch from a separate shell forms its own group with an equal CPU share), so the three KWEDGE workers
  were getting ~0.47 core each. Disabled autogroup for new tasks and set the d=8/stacked group's autogroup nice to 5;
  now generic d=7 ~1.0 core, KWEDGE ~0.77 core each, d=8 workers ~0.27, stacked ~0.1. Infrastructure note: when
  launching workers, prefer one shell for all, or set /proc/<pid>/autogroup nice for the whole group.
- 2026-11-02 01:10 UTC: **generic Koszul pass C^5 d=7 COMPLETE** (297 lines: 110 computed at KBUDGET=2e6,
  187 size-skipped and left to the KWEDGE pass, which is at 7/187), no separation. Caveat found today: with
  KBUDGET=2e6 the wedged factor is projected to m = 8 (p = 2) only when the two other factors have (dim+2) product
  <= 1275; larger components were tested at m = 5..7, which the C^4 d=5 separator shows can miss a separation. So the
  earlier Koszul passes (C^4 d=3,4 and C^5 d=5,6) are being REDONE with KBUDGET=5e7 (KWEDGE sampled grids), chain on
  the freed core: live/koszul4_d3_b5e7.log, koszul4_d4_b5e7.log, koszul5_d5_b5e7.log, koszul5_d6_b5e7.log.
- 2026-11-02 02:30 UTC: container restart (uptime reset) killed all workers; relaunched all seven with RESUME from the live logs
  (3 KWEDGE d=7, 2 generic d=8, stacked d=7, redo chain from C^4 d=4). Nothing lost beyond the partial components in flight.
- 2026-11-02 04:12 UTC: KBUDGET=5e7 KMAXM=12 redo of C^4 d=3 (5 components) and C^4 d=4 complete: no Koszul separation of
  rank 6 from 7 at d <= 4 even with projection dimension 12 (so d = 5 stays the lowest Koszul degree for C^4). C^5 d=5 redo running.
- 2026-11-03 01:34 UTC: container restart killed all workers again; relaunched all seven with RESUME (3 KWEDGE d=7 at 51/187,
  2 generic d=8, stacked d=7, redo chain from C^5 d=5 at 33/40). Only the components in flight were lost.
- 2026-11-03 06:16 UTC: container restart (third in 30 h) killed all workers; relaunched all seven with RESUME (KWEDGE d=7 at 60/187,
  redo chain at C^5 d=5 37/40, generic d=8 and stacked d=7 continuing). Only the components in flight were lost.

### 2026-11-07T21:41Z outage recovery
- The container was replaced several times between 2026-11-03 ~07:40 UTC and 2026-11-07 21:37 UTC; all seven workers were down for the whole
  gap (the disk, live/ logs and snapshots survived, no work lost beyond the components in progress at 07:40). No new separators anywhere.
- Relaunched with RESUME at 21:40 UTC from the Nov 3 state: KWEDGE C^5 d=7 62/187; generic C^5 d=8 662/729 (113 computed); stacked d=7
  partial; KBUDGET=5e7 KMAXM=12 redo C^5 d=5 38/40 then d=6 0/122.
- Other agents (status files pulled 21:39 UTC): d13 last update Nov 3 06:11 (no hits); d10 (C^4x5x5 rank 8 vs 9) resumed 2026-11-07 21:38,
  d=10 in progress, no hits; scan branch unchanged since Nov 3 07:21.

### 2026-11-07T23:02Z high-budget Koszul redo: C^5 d=5 complete
- KWEDGE Koszul, KBUDGET=5e7, KMAXM=12, rank 9 vs 10: all 40 components with g>0 done (koszul_b5e7_done.log), no separation at p=1,2 in
  any of the 3 wedge factors / both orders. The wedged factor was projected to m=12 in every case with dim > 12 (115 wedge settings),
  so this supersedes the KBUDGET=2e6 pass (m=5..7) for d=5. Lowest Koszul-of-isotypic degree for C^5 stays unknown (>= 6).
- The chain moved on to C^5 d=6 at 23:01 UTC: 113 components queued (costs 2.1e4 .. 4.3e6), live/koszul5_d6_b5e7.log.

### 2026-11-08T03:37Z check-in
- 7 workers running since the 21:40 relaunch, no separators. KWEDGE d=7 78/187, generic d=8 663/729 (114 computed), stacked d=7 10 computed, redo C^5 d=6 22/113.

### 2026-11-08T06:36Z check-in
- 7 workers running, no separators. KWEDGE d=7 87/187, generic d=8 665/729 (116 computed), stacked d=7 15 computed, redo C^5 d=6 30/113.

### 2026-11-08T09:37Z check-in
- 7 workers running, no separators. KWEDGE d=7 97/187, generic d=8 669/729 (120 computed), stacked d=7 19 computed, redo C^5 d=6 37/113.

### 2026-11-08T12:37Z check-in
- 7 workers running, no separators. KWEDGE d=7 105/187, generic d=8 674/729 (125 computed), stacked d=7 21 computed, redo C^5 d=6 44/113.

### 2026-11-08T15:36Z check-in
- 7 workers running, no separators. KWEDGE d=7 113/187, generic d=8 676/729 (127 computed), stacked d=7 23 computed, redo C^5 d=6 51/113.

### 2026-11-08T18:37Z check-in
- 7 workers running, no separators. KWEDGE d=7 122/187, generic d=8 680/729 (131 computed), stacked d=7 26 computed, redo C^5 d=6 55/113.

### 2026-11-08 coverage audit (what is really complete; corrections to earlier notes)
- Koszul C^4 d=7 (koszul4_d7_done.log): 170 components computed at KBUDGET=2e6, 25 size-skipped (dims >= 120x216x216), so the
  earlier "195/195 complete" meant "pass finished", not "all components computed". No separator among the 170.
- Stacked-U Koszul (koszul_stack.py, size cap 4e6): C^5 d=5 1 of 2 g>=2 components computed, d=6 6 of 24, d=7 27 of 115 so far;
  the rest are size-skipped. Earlier notes calling d=5, d=6 "complete" meant the run finished.
- Koszul-of-isotypic, C^5 rank 9 vs 10: d=4 15/15 (KBUDGET 2e6 only); d=5 40/40 at KBUDGET=5e7/KMAXM=12; d=6 high-budget redo running
  (old pass: 19 computed, 94 size-skipped); d=7: 110 generic (2e6) + KWEDGE high-budget 124/187; d=8: 132 computed of 729 (size cap 3e6).
- Classical isotypic flattenings, C^5 rank 9 vs 10 (counted from hwv5_*_done.log, live/v5_*.log and the classical ranks printed by the
  Koszul passes; g>=2 components: generic H_k/V_k for all k by the special-U agent, special/RESULTS.md, d=5,6,7,8 all 2/24/121/415):
  g=1 components (unique functional) covered: d=2 0/2, d=3 0/5, d=4 15/15, d=5 27/38, d=6 50/89, d=7 118/176, d=8 75/314, d=9 29/479,
  d=10 29/790; d=11..14 only the "promising" lists (48/104, 42/180, 114/255, 135/337). So no degree >= 5 is complete for g=1.
- Classical, C^4 rank 6 vs 7: d<=8 complete (all components; generic U of every dimension, H and V, by the n x n x n scan; generic+H by
  d7d8), d=9 782/782 (generic + H-stacks, no V-stacks; two g=1 separators), d=10 19/279 pass-1 components only.

### 2026-11-08T20:22Z C^5 rank 9 vs 10: classical isotypic flattenings now complete for d <= 7
- Gap-filler (sweep_fast.py, generic functional, p = 524287) on the 115 g=1 components that had no classical rank record
  (d=2: 2, d=3: 5, d=5: 11, d=6: 39, d=7: 58; lists gap5_d*.txt, snapshot hwv5_gap_done.log): all computed, FOUND: [] in every degree.
  Together with the special-U agent's generic H_k/V_k profiles of all g>=2 components (d=5..8) and the earlier sweeps, every
  component with g>0 of degree <= 7 has now been tested classically against rank 9 vs 10: no classical isotypic flattening of
  degree <= 7 separates rank 9 from rank 10 in (C^5)^{(x)3}. d=8 remains partial for g=1 (75 of 314 components).

### 2026-11-08T21:36Z check-in
- 7 workers running, no separators. KWEDGE d=7 128/187, generic d=8 682/729 (133 computed), stacked d=7 29 computed, redo C^5 d=6 60/113; classical gap-filler d<=7 complete (115/115, none).

### 2026-11-09T00:36Z check-in
- 7 workers running, no separators. KWEDGE d=7 134/187, generic d=8 684/729 (135 computed), stacked d=7 31 computed, redo C^5 d=6 65/113.

### 2026-11-09T00:54Z stacked-U Koszul C^5 d=7 finished
- koszul_stack.py (U = full multiplicity space, kinds W/V/H, p = 1,2, both orders, size cap 4e6), rank 9 vs 10: all 121 components
  with g >= 2 accounted for, 32 computed and 89 size-skipped, no separation (process exited 00:52 UTC after its last component).
  Stacked-U Koszul totals: d=5 1/2, d=6 6/24, d=7 32/121 computed, none; the skipped components need a KWEDGE-style sampled grid
  for the stacked tensor, which koszul_stack.py does not have.
- Freed core: high-budget redo (KWEDGE, KBUDGET=5e7, KMAXM=12) of the C^5 d=4 Koszul pass (15 components, previously only at
  KBUDGET=2e6), log live/koszul5_d4_b5e7.log.

### 2026-11-09T03:38Z check-in
- 7 processes running (6 long-running workers + d=4 redo, reniced 10 -> 5 at 03:19), no separators. KWEDGE d=7 139/187, generic d=8 691/729 (142 computed), redo C^5 d=6 70/113, redo C^5 d=4 3/15.

### 2026-11-09T06:37Z check-in
- 7 processes running, no separators. KWEDGE d=7 145/187, generic d=8 692/729 (143 computed), redo C^5 d=6 74/113, redo C^5 d=4 6/15.

### 2026-11-09T09:36Z check-in
- 7 processes running, no separators. KWEDGE d=7 150/187, generic d=8 692/729 (143 computed), redo C^5 d=6 78/113, redo C^5 d=4 7/15.

### 2026-11-09T12:37Z check-in
- 7 processes running, no separators. KWEDGE d=7 156/187, generic d=8 692/729 (143 computed), redo C^5 d=6 82/113, redo C^5 d=4 9/15.

### 2026-11-09T15:36Z check-in
- 7 processes running, no separators. KWEDGE d=7 161/187, generic d=8 693/729 (144 computed), redo C^5 d=6 85/113, redo C^5 d=4 11/15.

### 2026-11-09T18:36Z check-in
- 7 processes running, no separators. KWEDGE d=7 165/187, generic d=8 696/729 (147 computed), redo C^5 d=6 88/113, redo C^5 d=4 13/15.

### 2026-11-09 21:02 UTC — C^5 d=4 high-budget Koszul redo complete
- KBUDGET=5e7, KMAXM=12, KWEDGE sampled grids (m=12 on the wedged factor, p=1,2, all factor/swap choices): 15/15 components of S^4(C^5)^{\otimes 3} with g>0 checked for rank 9 vs 10, no separation (live/koszul5_d4_b5e7.log, merged into koszul_b5e7_done.log). Runtime 2026-11-09 00:58 to 21:02 UTC at nice 10/5.
- The high-budget redo chain is now complete and negative for C^4 d=3, C^4 d=4, C^5 d=4, C^5 d=5; C^5 d=6 is at 91/113. 6 worker processes remain (KWEDGE d=7 x3, generic d=8 x2, d=6 redo).

### 2026-11-09 21:06 UTC — classical gap-filler extended to d=8 (started)
- gap5_d8.txt: the 235 g=1 components of S^8(C^5)^{\otimes 3} that still have no classical isotypic-flattening record (314 g=1 components at d=8, 79 covered by hwv5_d8_*_done.log / Koszul passes; the earlier d=8 sweep ran with MAXDIM=800). sweep_fast.py (generic functional, noV, p = 524287, MAXFLOPS=5e12) on the freed core at nice 5, log live/gap5_d8.log, snapshot hwv5_gap8_done.log. Together with the special-U agent profiles of the 415 g>=2 components this will complete the classical test of rank 9 vs 10 at d=8.

### 2026-11-09T21:36Z check-in
- 7 processes running, no separators. KWEDGE d=7 168/187, generic d=8 698/729 (149 computed), redo C^5 d=6 91/113, classical gap-filler d=8 32/235.

### 2026-11-10T00:36Z check-in
- 7 processes running, no separators. KWEDGE d=7 172/187, generic d=8 699/729 (150 computed), redo C^5 d=6 94/113, classical gap-filler d=8 120/235.

### 2026-11-10 01:22 UTC — container replaced (uptime reset between 01:08 and 01:20 UTC); all 7 workers relaunched with RESUME
- Disk, live/ logs and snapshots persisted. Remaining after resume: KWEDGE d=7 14 components (2/6/6 per worker), generic d=8 30 (21/9), redo C^5 d=6 18, classical gap-filler d=8 103 (132 already done, half-done component resumed from its #partial line). Lost: only the components in progress at the restart (one per Koszul worker). Kernel autogroup disabled again.

### 2026-11-10T03:36Z check-in
- 7 processes running (relaunched 01:21 UTC after a container replacement), no separators. KWEDGE d=7 174/187, generic d=8 699/729 (150 computed), redo C^5 d=6 97/113, classical gap-filler d=8 180/235.

### 2026-11-10 03:44 UTC — second container replacement (uptime reset between 03:37 and 03:42 UTC); all 7 workers relaunched again with RESUME
- Nothing recorded was lost (counts unchanged since the 03:36 check-in: KWEDGE d=7 174/187, generic d=8 699/729, redo C^5 d=6 97/113, gap-filler d=8 180/235); only the components in progress are recomputed.

### 2026-11-10 06:17 UTC — classical gap-filler d=8 complete: classical isotypic flattenings for C^5 rank 9 vs 10 are complete and negative for d <= 8
- sweep_fast.py (generic functional, exact mod p = 524287, noV, MAXFLOPS=5e12) computed all 235 g=1 components of degree 8 that had no classical record: FOUND: [], no SEPARATES, no NOT CHECKED line (live/gap5_d8.log, snapshot hwv5_gap8_done.log; 2026-11-09 21:08 to 2026-11-10 06:1x UTC on one core at nice 5, resumed from the log after two container replacements).
- Together with the 79 g=1 components recorded earlier (hwv5_d8_*_done.log, Koszul passes) and the special-U agent's generic H_k/V_k profiles of all 415 g>=2 components at d=8 (special/RESULTS.md), every component with g>0 of degree <= 8 has now been tested classically: no classical isotypic flattening of degree <= 8 separates rank 9 from rank 10 in (C^5)^{(x)3}. g=1 coverage is now d<=8 complete; d=9 479 components (29 done), d=10 790 (29 done) remain partial.

### 2026-11-10 06:20 UTC — KWEDGE Koszul pass on the large C^5 d=8 components started
- koszul_fast.py 5 8 9,10 2e7 with KWEDGE=1 KBUDGET=5e7 MINPROD=3e6 (the same settings as the d=7 KWEDGE pass) on the 549 components the generic d=8 pass size-skipped: 514 to do in increasing cost order (costs 1.3e6 .. 2.0e7), 35 largest SKIPPED (size) at the 2e7 cap (dims (1155,1155,1155) and up). One worker at nice 5 on the core freed by the gap-filler, log live/koszul5_d8_kw2.log, merged into koszul5_d8_done.log by the snapshots; more workers will be added as the d=7/d=6 runs finish.

### 2026-11-10T06:37Z check-in
- 7 processes running, no separators. KWEDGE d=7 175/187, generic d=8 699/729 (150 computed), redo C^5 d=6 99/113, KWEDGE d=8 35/549 lines (0 computed).

### 2026-11-10T09:41Z check-in
- 7 processes running, no separators. KWEDGE d=7 177/187, generic d=8 703/729 (154 computed), redo C^5 d=6 102/113, KWEDGE d=8 36/549 lines (1 computed).

### 2026-11-10T12:37Z check-in
- 7 processes running, no separators. KWEDGE d=7 179/187, generic d=8 704/729 (155 computed), redo C^5 d=6 104/113, KWEDGE d=8 36/549 lines (1 computed).

### 2026-11-10T15:37Z check-in
- 7 processes running, no separators. KWEDGE d=7 181/187, generic d=8 706/729 (157 computed), redo C^5 d=6 107/113, KWEDGE d=8 36/549 lines (1 computed).

### 2026-11-10 17:27 UTC — KWEDGE d=8: dynamic claims added to koszul_fast.py, second worker started
- koszul_fast.py: optional CLAIMDIR (one file per component with the worker pid, `done` when finished; a claim whose pid is dead is taken over), so any number of workers can share a queue and be added or restarted without re-splitting; workers without CLAIMDIR behave as before. Tested on C^4 d=2 (claims, done-skip, stale takeover).
- KWEDGE d=7 worker 2 finished its share (kw2 183/187; workers 0 and 1 have 1 + 3 components left). Its core now runs a second KWEDGE d=8 worker (CLAIMDIR=claims5_kw8, log live/koszul5_d8_kw2_w1.log); the first d=8 worker (log live/koszul5_d8_kw2.log, no claims) is restarted with claims as soon as it finishes its current component.

### 2026-11-10T18:37Z check-in
- 7 processes running, no separators. KWEDGE d=7 184/187 (workers 0 and 2 finished, 3 components left on worker 1), generic d=8 710/729 (161 computed), redo C^5 d=6 109/113, KWEDGE d=8 37/549 keys (2 computed; 3 workers with claims since 18:33).

### 2026-11-10 21:14 UTC — C^5 d=6 high-budget Koszul redo complete
- KBUDGET=5e7, KMAXM=12, KWEDGE sampled grids: all 113 components of S^6(C^5)^{\otimes 3} with g>0 checked for rank 9 vs 10 (p=1,2, every factor/swap choice), no separation (live/koszul5_d6_b5e7.log, merged into koszul_b5e7_done.log; 2026-11-07 23:01 to 2026-11-10 21:1x UTC, resumed after three container replacements). The old 2e6 pass had computed only 19 of these 113.
- The high-budget redo chain is now complete and negative for C^4 d=3, C^4 d=4, C^5 d=4, C^5 d=5 and C^5 d=6. Koszul flattenings of the isotypic tensor therefore do not separate rank 9 from 10 in (C^5)^{(x)3} for d <= 6 (d=7: KWEDGE 185/187).
- The freed core runs a fourth KWEDGE d=8 worker (claims, log live/koszul5_d8_kw2_w3.log).

### 2026-11-10T21:37Z check-in
- 7 processes running, no separators. KWEDGE d=7 185/187 (last worker, 2 components left), generic d=8 712/729 (163 computed), KWEDGE d=8 39/549 keys (4 computed; 4 workers with claims).

### 2026-11-11T00:37Z check-in
- 7 processes running, no separators. KWEDGE d=7 186/187 (last worker, 1 component left), generic d=8 712/729 (163 computed), KWEDGE d=8 42/549 keys (7 computed; 4 workers with claims).

### 2026-11-11 01:33 UTC — KWEDGE Koszul pass C^5 d=7 complete
- All 187 large components of S^7(C^5)^{\otimes 3} (full grid product > 3e6) checked with KBUDGET=5e7 sampled grids (p=1,2, every factor/swap choice), rank 9 vs 10: no separation (live/koszul5_d7_kw2_w{0,1,2}.log, merged into koszul5_d7_done.log; started 2026-11-01, resumed after every container replacement). With the 110 small components of the generic 2e6 pass (live/koszul5_d7.log) every one of the 297 d=7 components with g>0 is covered.
- So Koszul flattenings of the isotypic tensor do not separate rank 9 from 10 in (C^5)^{(x)3} for any d <= 7 (d<=6 at high budget everywhere, d=7 high budget on the large components). The freed core runs a fifth KWEDGE d=8 worker (log live/koszul5_d8_kw2_w4.log).

### 2026-11-11 01:41 UTC — third container replacement (uptime reset between 01:34 and 01:39 UTC); all 7 workers relaunched
- Nothing recorded was lost (generic d=8 712/729 lines, 163 computed; KWEDGE d=8 43/549 keys, 8 computed). The five KWEDGE d=8 workers took over the claims of their dead predecessors automatically (CLAIMDIR); only the components in progress are recomputed.

### 2026-11-11T03:36Z check-in
- 7 processes running, no separators. generic d=8 713/729 (164 computed), KWEDGE d=8 47/549 keys (12 computed; 5 workers with claims).

### 2026-11-11T06:37Z check-in
- 7 processes running, no separators. generic d=8 716/729 (167 computed; worker 1 finished 06:05, worker 0 has 13 left), KWEDGE d=8 51/549 keys (16 computed; 6 workers with claims since 06:12).

### 2026-11-11T09:36Z check-in
- 7 processes running, no separators. generic d=8 716/729 (167 computed; worker 0 has 13 left), KWEDGE d=8 55/549 keys (20 computed; 6 workers with claims).

### 2026-11-11T12:36Z check-in
- 7 processes running, no separators. generic d=8 716/729 (167 computed; worker 0 has 13 left), KWEDGE d=8 62/549 keys (27 computed; 6 workers with claims).

### 2026-11-11T15:36Z check-in
- 7 processes running, no separators. generic d=8 716/729 (167 computed; worker 0 has 13 left), KWEDGE d=8 68/549 keys (33 computed; 6 workers with claims).

### 2026-11-11 18:36 UTC check-in
- 7 processes running, no separators. generic d=8 worker 0: 716/729 keys (167 computed); KWEDGE d=8 (6 claim workers): 74/549 keys (39 of 514 computed); separators: 0.

### 2026-11-11 21:36 UTC check-in
- 7 processes running, no separators. generic d=8 worker 0: 716/729 keys (167 computed); KWEDGE d=8 (6 claim workers): 81/549 keys (46 of 514 computed); separators: 0.

### 2026-11-14 21:39 UTC relaunch after a 3-day outage
- The container was replaced at about 2026-11-11 22:40 UTC and the session stayed offline until 2026-11-14 21:36 UTC (23 routine check-ins queued, none executed): all 7 workers died, no computation ran for ~71 h. Disk, live/ logs and claims persisted; nothing already logged was lost (only the 7 in-progress components are recomputed). The 6 stale pid claims were removed before the relaunch (in a fresh container a dead pid can be reused by a new worker, so the pid-liveness check alone is not safe), the 47 `done` claims were kept. Relaunched all 7 workers (generic d=8 worker 0 with 13 components left; 6 KWEDGE d=8 claim workers, 466 components left). generic d=8 worker 0: 716/729 keys (167 computed, 13 left); KWEDGE d=8 (6 claim workers): 83/549 keys (48 of 514 computed, 466 left); separators: 0.

### 2026-11-15 00:36 UTC check-in
- 7 processes running (3 h after the relaunch), no separators. generic d=8 worker 0: 716/729 keys (167 computed); KWEDGE d=8 (6 claim workers): 85/549 keys (50 of 514 computed); separators: 0.

### 2026-11-15 03:36 UTC check-in
- 7 processes running, no separators. generic d=8 worker 0: 716/729 keys (167 computed); KWEDGE d=8 (6 claim workers): 87/549 keys (52 of 514 computed); separators: 0.

### 2026-11-15 06:36 UTC check-in
- 7 processes running, no separators. generic d=8 worker 0: 716/729 keys (167 computed); KWEDGE d=8 (6 claim workers): 90/549 keys (55 of 514 computed); separators: 0.

### 2026-11-15 09:37 UTC check-in
- 7 processes running, no separators. generic d=8 worker 0: 717/729 keys (168 computed); KWEDGE d=8 (6 claim workers): 96/549 keys (61 of 514 computed); separators: 0.

### 2026-11-15 12:36 UTC check-in
- 7 processes running, no separators. generic d=8 worker 0: 717/729 keys (168 computed); KWEDGE d=8 (6 claim workers): 99/549 keys (64 of 514 computed); separators: 0.

### 2026-11-15 15:36 UTC check-in
- 7 processes running, no separators. generic d=8 worker 0: 718/729 keys (169 computed); KWEDGE d=8 (6 claim workers): 104/549 keys (69 of 514 computed); separators: 0.

### 2026-11-15 18:37 UTC check-in
- 7 processes running, no separators. generic d=8 worker 0: 718/729 keys (169 computed); KWEDGE d=8 (6 claim workers): 110/549 keys (75 of 514 computed); separators: 0.

### 2026-11-15 21:36 UTC check-in
- 7 processes running, no separators. generic d=8 worker 0: 718/729 keys (169 computed); KWEDGE d=8 (6 claim workers): 114/549 keys (79 of 514 computed); separators: 0.

### 2026-11-16 00:36 UTC check-in
- 7 processes running, no separators. generic d=8 worker 0: 718/729 keys (169 computed); KWEDGE d=8 (6 claim workers): 118/549 keys (83 of 514 computed); separators: 0.

### 2026-11-16 03:37 UTC check-in
- 7 processes running, no separators. generic d=8 worker 0: 718/729 keys (169 computed); KWEDGE d=8 (6 claim workers): 124/549 keys (89 of 514 computed); separators: 0.

### 2026-11-16 06:36 UTC check-in
- 7 processes running, no separators. generic d=8 worker 0: 718/729 keys (169 computed); KWEDGE d=8 (6 claim workers): 129/549 keys (94 of 514 computed); separators: 0.

### 2026-11-16 09:37 UTC check-in
- 7 processes running, no separators. generic d=8 worker 0: 718/729 keys (169 computed); KWEDGE d=8 (6 claim workers): 132/549 keys (97 of 514 computed); separators: 0.

### 2026-11-16 12:37 UTC check-in
- 7 processes running, no separators. generic d=8 worker 0: 722/729 keys (173 computed); KWEDGE d=8 (6 claim workers): 138/549 keys (103 of 514 computed); separators: 0.

### 2026-11-16 15:37 UTC check-in
- 7 processes running, no separators. generic d=8 worker 0: 723/729 keys (174 computed); KWEDGE d=8 (6 claim workers): 142/549 keys (107 of 514 computed); separators: 0.

### 2026-11-16 18:37 UTC check-in
- 7 processes running, no separators. generic d=8 worker 0: 723/729 keys (174 computed); KWEDGE d=8 (6 claim workers): 146/549 keys (111 of 514 computed); separators: 0.

### 2026-11-16 21:37 UTC check-in
- 7 processes running, no separators. generic d=8 worker 0: 725/729 keys (176 computed); KWEDGE d=8 (6 claim workers): 151/549 keys (116 of 514 computed); separators: 0.

### 2026-11-16 23:17 UTC relaunch after container replacement
- Container replaced between 23:03 and 23:15 UTC on 2026-11-16 (uptime reset; the previous container had run 2 d 1.5 h). Disk, logs and claims persisted; nothing logged was lost. The 7 in-progress components (one per worker) were lost: about 12 worker-hours (workers had been on them between 0.3 h and 3.3 h).
- 6 stale pid claims removed (same 6 components, re-claimed by the new workers at once), 118 done claims kept.
- Relaunched all 7 workers with RESUME at 23:17 UTC: generic C^5 d=8 worker 0 (pid 528, 3 components left) and six KWEDGE claim workers (pids 533, 535, 537, 539, 541, 544; 395 of 514 left, 119 computed). No separators anywhere (sep=0).

### 2026-11-17 00:36 UTC check-in
- 7 processes running (relaunched 23:17 after the container replacement), no separators. generic d=8 727/729 keys (178 computed), KWEDGE d=8 154/549 keys (119 of 514 computed), sep=0, load 6.95 7.04 7.00, up 1 hour, 21 minutes.

### 2026-11-17 01:18 UTC second relaunch after container replacement
- Container replaced again between 01:01 and 01:17 UTC on 2026-11-17 (uptime reset; the previous container lasted only 2 h). Disk, logs and claims persisted; nothing logged was lost. The 7 in-progress components were lost again: about 11 worker-hours (five KWEDGE workers had been 1.9 h into the same six components they lost at 23:08; w5 had just finished (5,1,1,1),(5,1,1,1),(3,3,2) at 01:01, none).
- 6 stale pid claims removed, 119 done claims kept. Relaunched all 7 workers with RESUME at 01:19 UTC (pids 490 492 494 496 498 500 502 ): generic d=8 worker 0 (2 components left) and six KWEDGE claim workers (394 of 514 left, 120 computed). No separators (sep=0).
- Two replacements within two hours: if this continues, the multi-hour KWEDGE components cannot complete; sub-component checkpointing is the next step.
- 01:25 UTC: added per-rank checkpointing (koszul.py analyse(ckpt=...), koszul_fast.py CKPTDIR): each finished Koszul rank of the current component is saved to CKPTDIR/<component>.ckpt (JSON), a relaunched worker recomputes only the missing ranks, the file is removed once the component is logged. Tested on C^5 d=4 (2,1,1)^3 KWEDGE: killed run kept 14/36 ranks, resumed line identical to the clean run; generic branch output unchanged. All 7 workers restarted with CKPTDIR=ckpt5_kw8 (kw8) / ckpt5_d8 (generic), pids 1072 1075 1078 1080 1082 1084 1086 ; the 6 min of in-progress work since 01:19 was restarted. From now on a container replacement costs each worker at most one rank computation.

### 2026-11-17 02:21 UTC generic Koszul C^5 d=8 pass finished
- Generic (full-grid) Koszul flattenings of the isotypic tensor, C^5 rank 9 vs 10, d=8: all 729 components handled (180 computed with KBUDGET=2e6 / cost cap 3e6, 549 size-skipped and handed to the KWEDGE pass), no separator. Worker 0 logged its last component (4,2,1,1),(4,1,1,1,1),(3,2,2,1) g=6 at 02:21 and exited; koszul5_d8_done.log holds the merged results.
- Started a 7th KWEDGE claim worker (pid 3485, log live/koszul5_d8_kw2_w6.log) so that 7 processes run again: KWEDGE d=8 now 120 of 514 computed, 394 left, 7 in progress with checkpoints.

### 2026-11-17 03:37 UTC check-in
- 7 KWEDGE processes running (checkpointing since 01:25), no separators. KWEDGE d=8 156/549 keys (121 of 514 computed), ckpt 121 ranks in 7 files, sep=0, load 7.00 7.00 7.00, up 2 hours, 19 minutes.

### 2026-11-17 06:36 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 162/549 keys (127 of 514 computed), ckpt 103 ranks in 6 files, sep=0, load 7.07 7.07 7.03, up 5 hours, 19 minutes.

### 2026-11-17 09:37 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 166/549 keys (131 of 514 computed), ckpt 132 ranks in 7 files, sep=0, load 7.09 7.04 7.01, up 8 hours, 19 minutes.

### 2026-11-17 12:37 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 171/549 keys (136 of 514 computed), ckpt 168 ranks in 7 files, sep=0, load 6.97 7.01 7.00, up 11 hours, 19 minutes.

### 2026-11-17 15:36 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 179/549 keys (144 of 514 computed), ckpt 107 ranks in 7 files, sep=0, load 7.06 7.02 7.00, up 14 hours, 19 minutes.

### 2026-11-17 18:36 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 187/549 keys (152 of 514 computed), ckpt 83 ranks in 4 files, sep=0, load 7.06 7.04 7.00, up 17 hours, 19 minutes.

### 2026-11-17 21:37 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 192/549 keys (157 of 514 computed), ckpt 99 ranks in 7 files, sep=0, load 7.03 7.06 7.02, up 20 hours, 19 minutes.

### 2026-11-18 00:05 UTC relaunch after container replacement
- Container replaced at about 00:00 UTC on 2026-11-18 (uptime reset; the previous container had run 22 h 40 min). Disk, logs, claims and checkpoints persisted; nothing logged was lost (163 of 514 computed, all snapshotted at 23:57). First replacement since checkpointing: 3 of the 7 in-progress components had checkpoints (24, 10 and 4 ranks), the other 4 had just started; each worker loses at most its in-progress rank.
- 7 stale pid claims removed, 162 done claims kept. Relaunched all 7 KWEDGE claim workers with RESUME and CKPTDIR at 00:06 UTC (pids 540 542 544 546 548 550 552 ); the same 7 components were re-claimed. No separators (sep=0).

### 2026-11-18 00:36 UTC check-in
- 7 KWEDGE processes running (relaunched 00:05 after the container replacement, checkpoints resumed), no separators. KWEDGE d=8 198/549 keys (163 of 514 computed), ckpt 54 ranks in 4 files, sep=0, load 7.16 7.06 6.15, up 32 minutes.

### 2026-11-18 00:51 UTC relaunch after container replacement
- Container replaced again at about 00:45 UTC on 2026-11-18, 45 minutes after the previous replacement. Disk, logs, claims and checkpoints persisted; nothing logged was lost (still 163 of 514 computed). Checkpoints held 30, 24, 8, 4 and 1 ranks for 5 of the 7 in-progress components; each worker loses at most its in-progress rank.
- 7 stale pid claims removed, 162 done claims kept. Relaunched all 7 KWEDGE claim workers with RESUME and CKPTDIR at 00:51 UTC (pids 545 548 550 552 554 556 558 ). No separators (sep=0).

### 2026-11-18 03:36 UTC check-in
- 7 KWEDGE processes running (relaunched 00:51 after the second container replacement of the night, checkpoints resumed), no separators. KWEDGE d=8 200/549 keys (165 of 514 computed), ckpt 106 ranks in 7 files, sep=0, load 7.13 7.05 7.01, up 2 hours, 46 minutes.

### 2026-11-18 05:02 UTC relaunch after container replacement
- Container replaced at about 04:55 UTC on 2026-11-18 (third replacement in 5 hours; the previous container ran 4 h 10 min). Disk, logs, claims and checkpoints persisted; nothing logged was lost (167 of 514 computed; one result logged after the 04:39 snapshot is snapshotted now). Checkpoints held 28, 26, 24, 20, 20 and 12 ranks for 6 of the 7 in-progress components.
- 7 stale pid claims removed, 166 done claims kept. Relaunched all 7 KWEDGE claim workers with RESUME and CKPTDIR at 05:03 UTC (pids 554 557 559 561 563 565 567 ). No separators (sep=0).

### 2026-11-18 06:36 UTC check-in
- 7 KWEDGE processes running (relaunched 05:02 after the third container replacement of the night, checkpoints resumed), no separators. KWEDGE d=8 205/549 keys (170 of 514 computed), ckpt 88 ranks in 6 files, sep=0, load 7.01 7.03 7.00, up 1 hour, 35 minutes.

### 2026-11-18 09:36 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 209/549 keys (174 of 514 computed), ckpt 134 ranks in 7 files, sep=0, load 7.08 7.05 7.00, up 4 hours, 35 minutes.

### 2026-11-18 12:36 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 214/549 keys (179 of 514 computed), ckpt 117 ranks in 6 files, sep=0, load 7.13 7.09 7.04, up 7 hours, 35 minutes.

### 2026-11-18 15:37 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 219/549 keys (184 of 514 computed), ckpt 124 ranks in 6 files, sep=0, load 7.41 7.12 7.04, up 10 hours, 35 minutes.

### 2026-11-18 18:37 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 224/549 keys (189 of 514 computed), ckpt 126 ranks in 7 files, sep=0, load 7.00 7.00 7.00, up 13 hours, 35 minutes.

### 2026-11-18 21:37 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 230/549 keys (195 of 514 computed), ckpt 132 ranks in 7 files, sep=0, load 7.29 7.08 7.02, up 16 hours, 35 minutes.

### 2026-11-18 23:57 UTC relaunch after container replacement
- Container replaced at about 23:55 UTC on 2026-11-18 (the previous container ran 18 h 55 min). Disk, logs, claims and checkpoints persisted; nothing logged was lost (201 of 514 computed, all snapshotted at 23:53). Checkpoints held 32, 28, 24, 16, 9 and 4 ranks for 6 of the 7 in-progress components.
- 7 stale pid claims removed, 200 done claims kept. Relaunched all 7 KWEDGE claim workers with RESUME and CKPTDIR at 23:58 UTC (pids 616 619 621 623 625 627 629 ). No separators (sep=0).

### 2026-11-19 00:37 UTC check-in
- 7 KWEDGE processes running (relaunched 23:58 after the container replacement, checkpoints resumed), no separators. KWEDGE d=8 236/549 keys (201 of 514 computed), ckpt 147 ranks in 6 files, sep=0, load 7.00 7.00 6.51, up 40 minutes.

### 2026-11-19 03:36 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 242/549 keys (207 of 514 computed), ckpt 120 ranks in 7 files, sep=0, load 7.07 7.02 7.00, up 3 hours, 39 minutes.

### 2026-11-19 06:37 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 245/549 keys (210 of 514 computed), ckpt 141 ranks in 6 files, sep=0, load 7.13 7.06 7.01, up 6 hours, 40 minutes.

### 2026-11-19 06:50 UTC: revised time estimate for the KWEDGE C^5 d=8 pass
- 210 of 514 computed (41% of the components) but only 19% of the work: the claim queue is ordered by grid cost
  (`kwedge_cost`, which ignores g), while the construction time of the isotypic tensor scales with g times the grid size
  (one `chunked_F` pass per filling). Fit on 175 per-worker durations from the snapshot history:
  hours per component = 2.26e-7 * (g * kwedge_cost) + 2.2 (mean 3.8 h, median 2.5 h so far; the 7 components with
  g*cost in [2e7, 4e7) took 8.6 h on average).
- Remaining 304 components: g*cost sum 7.26e9 (done: 1.65e9); predicted 2306 worker-hours = 13.7 days with 7 workers
  (17 days at the throughput of the last 48 h), i.e. completion around 2026-12-03 .. 12-06 instead of "about 7 days".
  Remaining by g: g=1 129, g=2 66, g=3 30, g=4 21, g=5 21, g=6 13, g=7 6, g>=8 18 (max g=17).
- Deferral options (predicted): skip the 8 components > 24 h each -> 12.3 days; skip the 42 > 12 h -> 9.1 days;
  skip the 92 > 8 h -> 6.3 days; g=1 components only (129) -> 3.4 days. Largest: ((5,2,1),(5,2,1),(4,2,1,1)) g=9
  dims (1440,1440,450) ~37 h; ((5,2,1),(4,3,1),(4,2,1,1)) g=10 ~33 h; ((4,3,1),(4,3,1),(4,3,1)) g=8 ~32 h;
  ((4,2,1,1),(4,2,1,1),(4,2,1,1)) g=17 ~21 h. Pass continues unchanged unless told otherwise.
- Worker w5 (pid 627) has been on ((4,2,1,1),(4,2,1,1),(3,3,2)) g=8 dims (450,450,315) since 05:03 with no rank
  checkpointed yet (predicted 10 h for the component): consistent with the g-scaling above, not a hang.

### 2026-11-19 09:36 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 246/549 keys (211 of 514 computed), ckpt 176 ranks in 7 files, sep=0, load 7.00 7.00 7.00, up 9 hours, 39 minutes.

### 2026-11-19 12:37 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 249/549 keys (214 of 514 computed), ckpt 145 ranks in 7 files, sep=0, load 6.98 7.04 7.00, up 12 hours, 40 minutes.

### 2026-11-19 15:36 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 255/549 keys (220 of 514 computed), ckpt 93 ranks in 6 files, sep=0, load 7.05 7.02 7.00, up 15 hours, 39 minutes.

### 2026-11-19 18:36 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 258/549 keys (223 of 514 computed), ckpt 100 ranks in 5 files, sep=0, load 7.05 7.02 7.00, up 18 hours, 39 minutes.

### 2026-11-19 21:36 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 260/549 keys (225 of 514 computed), ckpt 145 ranks in 7 files, sep=0, load 7.01 7.03 7.00, up 21 hours, 39 minutes.

### 2026-11-20 00:37 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 265/549 keys (230 of 514 computed), ckpt 127 ranks in 7 files, sep=0, load 7.00 7.00 7.00, up 1 day, 40 minutes.

### 2026-11-20 00:42 UTC: relaunch after container replacement
- Container replaced at about 00:40 UTC (uptime reset after 1 day 40 min; all 7 workers killed). Disk, live logs, 229 `done` claims and the 7 checkpoint files persisted. Stale pid claims deleted, 7 KWEDGE workers relaunched at 00:42 (pids 431..443), each resumed its checkpointed component (all 7 claims have a checkpoint; at most one rank computation per worker lost). 284 components left in the queue (230 of 514 computed), no separators.

### 2026-11-20 03:36 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 276/549 keys (241 of 514 computed), ckpt 48 ranks in 4 files, sep=0, load 7.20 7.06 7.01, up 2 hours, 56 minutes.

### 2026-11-20 06:36 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 280/549 keys (245 of 514 computed), ckpt 136 ranks in 6 files, sep=0, load 7.04 7.02 7.00, up 5 hours, 56 minutes.

### 2026-11-20 09:37 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 286/549 keys (251 of 514 computed), ckpt 108 ranks in 6 files, sep=0, load 7.00 7.00 7.00, up 8 hours, 56 minutes.

### 2026-11-20 12:36 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 291/549 keys (256 of 514 computed), ckpt 83 ranks in 4 files, sep=0, load 7.00 7.00 7.00, up 11 hours, 56 minutes.

### 2026-11-20 13:23 UTC: relaunch after container replacement
- Container replaced at about 13:20 UTC (uptime reset after 12 h 40 min; all 7 workers killed). Disk, live logs, 256 `done` claims and 5 checkpoint files persisted. Stale pid claims deleted, 7 KWEDGE workers relaunched at 13:23 (pids 455..467): 5 resumed their checkpointed components, 2 restart components whose build phase had not produced a rank yet (((4,2,2),(4,2,1,1),(4,2,1,1)) claimed 10:54 and ((5,2,1),(5,1,1,1),(3,2,2,1)); about 3 worker-hours lost). 257 components left in the queue (256 of 514 computed), no separators.

### 2026-11-20 15:36 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 293/549 keys (258 of 514 computed), ckpt 94 ranks in 6 files, sep=0, load 7.06 7.01 7.00, up 2 hours, 15 minutes.

### 2026-11-20 18:36 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 296/549 keys (261 of 514 computed), ckpt 116 ranks in 6 files, sep=0, load 7.00 7.02 7.00, up 5 hours, 15 minutes.

### 2026-11-20 21:37 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 298/549 keys (263 of 514 computed), ckpt 137 ranks in 7 files, sep=0, load 7.00 7.00 7.00, up 8 hours, 16 minutes.

### 2026-11-21 21:39 UTC: relaunch after container replacement and a 24 h session outage
- The container was replaced at about 21:50 UTC on 2026-11-20 (last log write 21:43; all 7 workers killed) and the session itself was offline until 2026-11-21 21:37 (8 queued check-ins delivered at once), so about 24 h passed without computation. Disk, live logs, 263 `done` claims and 6 checkpoint files persisted. Stale pid claims deleted, 7 KWEDGE workers relaunched at 21:39 (pids 802..814): 6 resumed their checkpointed components, 1 restarts a component claimed at 21:43 that had not produced a rank yet (((6,2),(3,3,2),(3,2,2,1)); minutes lost). 250 components left in the queue (264 of 514 computed), no separators. Completion estimate shifts by one day to about 2026-12-04 .. 12-07.

### 2026-11-22 00:37 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 302/549 keys (267 of 514 computed), ckpt 135 ranks in 6 files, sep=0, load 7.04 7.03 7.00, up 3 hours, 0 minutes.

### 2026-11-22 03:37 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 307/549 keys (272 of 514 computed), ckpt 107 ranks in 7 files, sep=0, load 7.16 7.10 7.03, up 6 hours, 0 minutes.

### 2026-11-22 06:36 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 313/549 keys (278 of 514 computed), ckpt 84 ranks in 6 files, sep=0, load 7.00 7.01 7.00, up 8 hours, 59 minutes.

### 2026-11-22 09:36 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 317/549 keys (282 of 514 computed), ckpt 93 ranks in 6 files, sep=0, load 7.12 7.04 7.01, up 11 hours, 59 minutes.

### 2026-11-22 12:36 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 319/549 keys (284 of 514 computed), ckpt 147 ranks in 7 files, sep=0, load 7.17 7.08 7.02, up 14 hours, 59 minutes.

### 2026-11-22 15:37 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 326/549 keys (291 of 514 computed), ckpt 123 ranks in 6 files, sep=0, load 7.01 7.02 7.00, up 18 hours, 0 minutes.

### 2026-11-22 18:37 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 332/549 keys (297 of 514 computed), ckpt 115 ranks in 7 files, sep=0, load 7.01 7.01 7.00, up 21 hours, 0 minutes.

### 2026-11-22 21:36 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 337/549 keys (302 of 514 computed), ckpt 116 ranks in 7 files, sep=0, load 7.06 7.08 7.03, up 23 hours, 59 minutes.

### 2026-11-23 00:37 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 342/549 keys (307 of 514 computed), ckpt 104 ranks in 5 files, sep=0, load 7.12 7.02 7.01, up 1 day, 3 hours, 0 minutes.

### 2026-11-23 03:36 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 345/549 keys (310 of 514 computed), ckpt 97 ranks in 6 files, sep=0, load 7.02 7.01 7.00, up 1 day, 5 hours, 59 minutes.

### 2026-11-23 06:36 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 348/549 keys (313 of 514 computed), ckpt 99 ranks in 5 files, sep=0, load 7.20 7.07 7.01, up 1 day, 8 hours, 59 minutes.

### 2026-11-23 09:37 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 351/549 keys (316 of 514 computed), ckpt 126 ranks in 7 files, sep=0, load 7.24 7.13 7.05, up 1 day, 12 hours, 0 minutes.

### 2026-11-23 12:37 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 357/549 keys (322 of 514 computed), ckpt 67 ranks in 4 files, sep=0, load 7.00 7.00 7.00, up 1 day, 15 hours, 0 minutes.

### 2026-11-23 15:36 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 359/549 keys (324 of 514 computed), ckpt 109 ranks in 6 files, sep=0, load 6.99 7.00 7.00, up 1 day, 17 hours, 59 minutes.

### 2026-11-23 18:37 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 363/549 keys (328 of 514 computed), ckpt 125 ranks in 6 files, sep=0, load 7.00 7.00 7.00, up 1 day, 21 hours, 0 minutes.

### 2026-11-23 21:37 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 367/549 keys (332 of 514 computed), ckpt 147 ranks in 7 files, sep=0, load 7.00 7.00 7.00, up 2 days, 0 minutes.

### 2026-11-24 00:21 UTC: relaunch after container replacement
- Real container replacement at about 00:18 UTC (uptime 0 min, new kernel 6.18.44-fc-v819, no workers; the previous workers pids 802..814 had run 2 days 2.5 h since 2026-11-21 21:39). Disk, live logs, claims5_kw8 and ckpt5_kw8 persisted. Deleted the 7 stale pid claims (335 done claims kept), relaunched 7 KWEDGE claim workers (pids 556..568) at 00:19 UTC; all 7 resumed their components from checkpoints (9..31 ranks each), so the loss is at most one rank per worker and no build phase. 336 of 514 computed, 178 left (7 in progress). Snapshot 1065 components, 0 separators. Session was back within 2 minutes (notification at 00:18).

### 2026-11-24 00:37 UTC check-in
- 7 KWEDGE processes running (checkpointing, pids 556..568 since the 00:19 relaunch), no separators. KWEDGE d=8 371/549 keys (336 of 514 computed), ckpt 167 ranks in 7 files, sep=0, load 7.05 6.86 4.87, up 18 minutes.

### 2026-11-24 03:37 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 374/549 keys (339 of 514 computed), ckpt 145 ranks in 7 files, sep=0, load 7.08 7.04 7.00, up 3 hours, 18 minutes.

### 2026-11-24 06:37 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 378/549 keys (343 of 514 computed), ckpt 117 ranks in 6 files, sep=0, load 7.02 7.04 7.00, up 6 hours, 18 minutes.

### 2026-11-24 09:36 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 381/549 keys (346 of 514 computed), ckpt 136 ranks in 6 files, sep=0, load 7.00 7.01 7.00, up 9 hours, 18 minutes.

### 2026-11-24 12:37 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 386/549 keys (351 of 514 computed), ckpt 107 ranks in 6 files, sep=0, load 7.00 7.00 7.00, up 12 hours, 18 minutes.

### 2026-11-24 15:37 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 388/549 keys (353 of 514 computed), ckpt 156 ranks in 6 files, sep=0, load 7.00 7.00 7.00, up 15 hours, 18 minutes.

### 2026-11-24 18:37 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 393/549 keys (358 of 514 computed), ckpt 127 ranks in 6 files, sep=0, load 7.16 7.04 7.01, up 18 hours, 18 minutes.

### 2026-11-24 21:37 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 398/549 keys (363 of 514 computed), ckpt 86 ranks in 5 files, sep=0, load 7.00 7.00 7.00, up 21 hours, 18 minutes. Throughput 2026-11-24 (21:37 to 21:37): 31 components.

### 2026-11-25 00:36 UTC: relaunch after container replacement
- Real container replacement at about 00:34 UTC (uptime 0 min, new kernel 6.18.44-fc-v880, no workers; the previous workers pids 556..568 had run 24 h 15 min since 2026-11-24 00:19). Disk, live logs, claims5_kw8 and ckpt5_kw8 persisted. Deleted the 7 stale pid claims (365 done claims kept), relaunched 7 KWEDGE claim workers (pids 585..597) at 00:35 UTC: 4 resumed their components from checkpoints (12..24 ranks each), 3 components ((5,2,1),(4,2,1,1),(4,2,1,1) claimed 21:34 the day before; (5,2,1),(4,2,2),(3,3,2); (5,3),(4,2,2),(4,2,1,1)) had no checkpoint yet and redo their build phase (at most about 3 h each). 366 of 514 computed, 148 left (7 in progress). Snapshot 1095 components, 0 separators. Session was back within 1 minute.

### 2026-11-25 09:41 UTC: relaunch after a second container replacement (about 8 h of computation lost)
- The session went offline at about 01:10 UTC (keep-alive and monitor died; the routine check-ins of 03:37, 06:36 and 09:36 were delivered together at 09:36) and the container was replaced: at 09:37 uptime was 0 min, no workers, kernel 6.18.44-fc-v880. The last checkpoint write was 01:10 UTC ((7,1),(4,2,2),(4,2,1,1): 12 -> 21 ranks); the three other resumed components were still rebuilding their tensors, so the exact death time of the previous workers (pids 585..597, launched 00:35) is unknown (between 01:10 and 09:36); counted as about 8 h lost, the second outage of the day. Disk, live logs, claims5_kw8, ckpt5_kw8 and snapshots persisted, libraries present. Deleted the 7 stale pid claims (365 done kept) and relaunched 7 KWEDGE claim workers (pids 1052..1064) at 09:38 UTC: 4 resume from checkpoints (24, 12, 20, 21 ranks), 3 ((5,2,1),(4,2,1,1),(4,2,1,1); (5,2,1),(4,2,2),(3,3,2); (5,3),(4,2,2),(4,2,1,1)) redo their build phase for the second time. Status unchanged since 00:36: 366 of 514 computed, 148 left (7 in progress), snapshot 1095 components, 0 separators; no component finished on 2026-11-25 so far. Completion estimate slips by about half a day to around 2026-12-05 .. 12-08.

### 2026-11-25 12:37 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 402/549 keys (367 of 514 computed), ckpt 101 ranks in 6 files, sep=0, load 7.00 7.00 7.00, up 3 hours, 0 minutes.

### 2026-11-25 15:33 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 403/549 keys (368 of 514 computed), ckpt 174 ranks in 7 files, sep=0, load 7.11 7.05 7.01, up 5 hours, 57 minutes.

### 2026-11-25 18:30 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 407/549 keys (372 of 514 computed), ckpt 144 ranks in 7 files, sep=0, load 7.00 7.01 7.00, up 8 hours, 54 minutes.

### 2026-11-25 21:28 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 412/549 keys (377 of 514 computed), ckpt 97 ranks in 7 files, sep=0, load 7.03 7.01 7.00, up 11 hours, 51 minutes. Throughput 2026-11-25 (21:37 to 21:28): 14 components (about 8 h lost to the 01:10..09:36 outage, plus two redone build phases).

### 2026-11-26 00:34 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 416/549 keys (381 of 514 computed), ckpt 103 ranks in 6 files, sep=0, load 7.01 7.02 7.00, up 14 hours, 58 minutes.

### 2026-11-26 03:35 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 419/549 keys (384 of 514 computed), ckpt 111 ranks in 6 files, sep=0, load 7.00 7.00 7.00, up 17 hours, 59 minutes.

### 2026-11-26 06:34 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 421/549 keys (386 of 514 computed), ckpt 136 ranks in 7 files, sep=0, load 7.17 7.07 7.01, up 20 hours, 57 minutes.

### 2026-11-26 09:31 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 425/549 keys (390 of 514 computed), ckpt 83 ranks in 5 files, sep=0, load 7.03 7.01 7.00, up 23 hours, 55 minutes.

### 2026-11-26 12:30 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 428/549 keys (393 of 514 computed), ckpt 120 ranks in 6 files, sep=0, load 7.00 7.03 7.00, up 1 day, 2 hours, 53 minutes.

### 2026-11-26 15:31 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 432/549 keys (397 of 514 computed), ckpt 120 ranks in 5 files, sep=0, load 7.13 7.07 7.01, up 1 day, 5 hours, 55 minutes.

### 2026-11-26 18:32 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 436/549 keys (401 of 514 computed), ckpt 73 ranks in 5 files, sep=0, load 7.06 7.02 7.00, up 1 day, 8 hours, 56 minutes.

### 2026-11-26 21:34 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 438/549 keys (403 of 514 computed), ckpt 82 ranks in 5 files, sep=0, load 7.02 7.03 7.00, up 1 day, 11 hours, 57 minutes. Throughput 2026-11-26 (21:28 to 21:34): 26 components (no outage; one session-only restart at 11:28 without loss).

### 2026-11-27 00:36 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 440/549 keys (405 of 514 computed), ckpt 116 ranks in 6 files, sep=0, load 7.10 7.05 7.01, up 1 day, 15 hours, 0 minutes. Session-only restart at 00:24 (no loss).

### 2026-11-27 03:23 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 441/549 keys (406 of 514 computed), ckpt 168 ranks in 7 files, sep=0, load 7.00 7.00 7.00, up 1 day, 17 hours, 46 minutes.

### 2026-11-27 06:20 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 445/549 keys (410 of 514 computed), ckpt 114 ranks in 7 files, sep=0, load 7.10 7.03 7.01, up 1 day, 20 hours, 44 minutes. Longest single rank so far: ((5,1,1,1),(4,3,1),(4,3,1)) rank 13 (first low2 rank), running since 23:48 with normal CPU accrual.

### 2026-11-27 09:17 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 447/549 keys (412 of 514 computed), ckpt 149 ranks in 7 files, sep=0, load 7.07 7.02 7.00, up 1 day, 23 hours, 41 minutes.

### 2026-11-27 12:31 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 451/549 keys (416 of 514 computed), ckpt 119 ranks in 6 files, sep=0, mem 9/15 GB, load 7.00 7.00 7.00, up 2 days, 2 hours, 54 minutes. Memory peaked at 12.4 GB of 15 around 10:45 (three concurrent components with 1440/1260-dim factors at 2.6-3.5 GB each); no OOM; the monitor now alerts at 13 GB.

### 2026-11-27 15:28 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 453/549 keys (418 of 514 computed), ckpt 104 ranks in 5 files, sep=0, mem 3/15 GB, load 7.00 7.01 7.00, up 2 days, 5 hours, 51 minutes. Session-only restart at 13:1x (no loss).

### 2026-11-28 21:40 UTC: relaunch after a container replacement (about 30 h of computation lost)
- The session went offline at about 15:55 UTC on 2026-11-27 and came back at 21:36 UTC on 2026-11-28 with a fresh container (uptime 0, no workers; 10 queued check-ins delivered at once). The last checkpoints were written 15:46-15:56 on 2026-11-27, so the workers died with the container at about 15:56 on 2026-11-27. Disk, live/ logs, claims (417 done), checkpoints (122 ranks in 5 files) and snapshots persisted; no OOM.
- Deleted the 7 stale pid claims and relaunched 7 claim workers at 21:38 (pids 672..684, same recipe: nice 5, single-threaded, KWEDGE=1 KBUDGET=5e7 MINPROD=3e6, CLAIMDIR=claims5_kw8, CKPTDIR=ckpt5_kw8, RESUME over all 7 kw8 logs). The same 7 components were re-claimed: 5 resume from their checkpoints (5-1-1-1_4-3-1_4-3-1, 5-2-1_4-3-1_3-2-2-1, 5-3_4-3-1_3-3-2, 6-1-1_4-3-1_4-2-2, 6-2_4-3-1_3-2-2-1), 2 redo their build phase (4-3-1_4-3-1_4-2-1-1, 5-3_5-1-1-1_4-3-1).
- State: KWEDGE d=8 453/549 keys (418 of 514 computed, 96 left), sep=0 everywhere; snapshot koszul5_d8_done.log 1147 components, 0 separators.
- Throughput 2026-11-27 (21:34 Nov 26 to the 15:56 crash): 15 components; 2026-11-28: 0 (outage). Completion now expected around 2026-12-03 .. 12-09.

### 2026-11-29 00:37 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 456/549 keys (421 of 514 computed), ckpt 77 ranks in 4 files, sep=0, mem 4/15 GB, load 7.11 7.04 7.01, up 3 hours, 0 minutes. Two components finished since the 21:38 relaunch (23:02, 23:18).

### 2026-11-29 01:27 UTC: relaunch after a container replacement at about 01:24 (minutes of wall time lost)
- Fresh container at 01:24 (uptime 0, no workers; the session itself stayed up and noticed within a minute). Last checkpoints were written at 01:24, so the four checkpointed components lose at most one rank each; the three components in their build phase (4-3-1_4-3-1_4-2-1-1 since 21:37, 4-3-1_4-3-1_4-2-2 since 23:18, 5-2-1_4-3-1_3-3-1-1 since 00:37) redo their builds. Disk, logs, claims (420 done), checkpoints (98 ranks in 4 files) and snapshots persisted; no OOM.
- Deleted the 7 stale pid claims and relaunched 7 claim workers at 01:26 (pids 646..658, same recipe). State: KWEDGE d=8 456/549 keys (421 of 514 computed, 93 left), sep=0; snapshot 1150 components, 0 separators.

### 2026-11-29 03:34 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 458/549 keys (423 of 514 computed), ckpt 63 ranks in 3 files, sep=0, mem 2/15 GB, load 7.01 7.01 7.00, up 2 hours, 9 minutes. Two components finished since the 01:26 relaunch (01:41, 03:31).

### 2026-11-29 06:32 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 459/549 keys (424 of 514 computed), ckpt 88 ranks in 5 files, sep=0, mem 6/15 GB, load 7.07 7.06 7.00, up 5 hours, 7 minutes.

### 2026-11-29 09:30 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 460/549 keys (425 of 514 computed), ckpt 120 ranks in 7 files, sep=0, mem 9/15 GB, load 7.00 7.00 7.00, up 8 hours, 5 minutes.

### 2026-11-29 12:28 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 464/549 keys (429 of 514 computed), ckpt 46 ranks in 4 files, sep=0, mem 3/15 GB, load 7.22 7.05 7.01, up 11 hours, 3 minutes. Longest build phase so far: 4-3-1_4-3-1_4-2-1-1 (g=7), about 8 h (01:25 to 09:2x).

### 2026-11-29 15:37 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 464/549 keys (429 of 514 computed), ckpt 91 ranks in 7 files, sep=0, mem 3/15 GB, load 7.04 7.01 7.00, up 14 hours, 12 minutes. Session-only restart at 14:2x (no loss).

### 2026-11-29 18:35 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 464/549 keys (429 of 514 computed), ckpt 149 ranks in 7 files, sep=0, mem 5/15 GB, load 7.04 7.01 7.00, up 17 hours, 10 minutes.

### 2026-11-29 21:33 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 466/549 keys (431 of 514 computed), ckpt 145 ranks in 7 files, sep=0, mem 6/15 GB, load 7.08 7.04 7.00, up 20 hours, 8 minutes. Throughput 2026-11-29 (21:38 Nov 28 relaunch to 21:3x): 13 components (one 01:24 replacement relaunched within 2 minutes; one session-only restart at 14:2x). Longest single rank so far: 4-3-1_4-3-1_4-2-1-1 (g=7) rank 13, about 8.9 h (11:03 to 19:58).

### 2026-11-30 00:31 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 466/549 keys (431 of 514 computed), ckpt 187 ranks in 7 files, sep=0, mem 5/15 GB, load 7.01 7.03 7.00, up 23 hours, 6 minutes.

### 2026-11-30 03:36 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 469/549 keys (434 of 514 computed), ckpt 178 ranks in 7 files, sep=0, mem 9/15 GB, load 7.00 7.02 7.00, up 1 day, 2 hours, 11 minutes. Session-only restart at 03:1x (no loss); memory briefly touched 12 GB at 03:03 (no OOM).

### 2026-11-30 06:37 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 474/549 keys (439 of 514 computed), ckpt 78 ranks in 4 files, sep=0, mem 6/15 GB, load 7.08 7.05 7.01, up 1 day, 5 hours, 13 minutes. Five components finished since 03:36 (04:04, 04:53, 05:23, 05:41, 05:54).

### 2026-11-30 09:37 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 476/549 keys (441 of 514 computed), ckpt 79 ranks in 5 files, sep=0, mem 3/15 GB, load 7.10 7.05 7.01, up 1 day, 8 hours, 12 minutes. The g=11 component 4-3-1_4-3-1_4-2-1-1 finished 08:01 after about 30.6 h (heaviest so far).

### 2026-11-30 12:37 UTC check-in
- 7 KWEDGE processes running (checkpointing), no separators. KWEDGE d=8 477/549 keys (442 of 514 computed), ckpt 112 ranks in 7 files, sep=0, mem 6/15 GB, load 7.17 7.06 7.02, up 1 day, 11 hours, 12 minutes.

### 2026-12-05 21:43 UTC: relaunch after a container replacement that lost the disk (session offline 2026-11-30 ~13:10 .. 2026-12-05 21:36, about 5.4 days without saved progress)
- The session went offline on 2026-11-30 at about 13:10 UTC (last keep-alive 13:04, Monitor expired 13:19); the 15:36 check-in and the 41 following ones were queued and delivered at once at 21:36 on 2026-12-05. The new container came with an EMPTY disk: a fresh clone of the branch head (e291d62, the d10 agent's push of 2026-12-01 12:35), no live/ logs, no claims5_kw8, no ckpt5_kw8, no numpy/sympy/opt_einsum (reinstalled with `python3 -m pip install`). Whether and how long the old container kept computing after the session dropped is unknown; nothing after the last snapshot commit (10:46 on 2026-11-30, confirmed unchanged by the 12:38 keep-alive) survived.
- Preserved: the tracked snapshot koszul5_d8_done.log (1171 `lam=` lines: 549 SKIPPED (size) + 180 computed from the generic pass, 442 KWEDGE-computed; 0 separators) and PROGRESS.md. Lost: the 7 in-progress components' checkpoints (112 ranks at 12:37 on 2026-11-30, about 20 h of CPU per worker since the 2026-11-29 01:26 relaunch, plus everything computed later): they restart from scratch, build phases included.
- Relaunched 7 claim workers at 21:43 (pids 391..403) with RESUME=koszul5_d8_done.log:<the 7 live kw2 logs>: koszul_fast.py counts every non-SKIPPED `lam=` line of a RESUME file as done and ignores SKIPPED lines, so the snapshot itself is the resume log (the live logs were re-created empty). Worker 0 reports `# 72 components to do, costs 12343264 .. 19993710`, each worker re-logs the 35 above-cap components as SKIPPED (size), no tracebacks. The 7 claims are 5-3_4-3-1_4-2-1-1, 8_7-1_7-1, 5-3_5-2-1_3-2-2-1, 6-1-1_5-2-1_4-2-1-1, 5-2-1_4-3-1_3-3-2, 5-2-1_5-1-1-1_4-3-1, 6-1-1_5-3_4-2-2 (the same 7 that were in progress before; the queue order is deterministic).
- State: KWEDGE d=8 442 of 514 computed, 72 left (7 in progress), sep=0; progress formula from now on: computed = 442 + non-SKIPPED `lam=` lines in the live kw8 logs. Throughput 11 on 2026-11-30 up to 12:37, then nothing saved until this relaunch. Completion estimate moved by the outage to about 2026-12-11 .. 12-14 (72 heavy components at the 13 per day of 2026-11-29).
- Hardening: ckpt5_kw8/ is now tracked in git (`!ckpt5_kw8/` in .gitignore) and will be committed at every snapshot, so the next disk loss costs at most the ranks since the last snapshot instead of the whole in-progress component.
- Other agents: the d13 agent's session is alive (last turn 2026-12-05 21:19, status "V d=10 run monitored, 3 decisions pending") but its last push to the shared branch is from 2026-12-01 12:11 (d=13 161/255, d=14 137/337, no hits); the d10 agent's last push is from 2026-12-01 12:35 (4x5x5 d=10 6661/7244, no hits); both stopped pushing in the same platform outage. Scan branch unchanged since 2026-11-18 (dd35d74), no hits.

### 2026-12-06 00:37 UTC check-in
- 7 KWEDGE processes running (checkpointing, checkpoints committed), no separators. KWEDGE d=8 442 of 514 computed (+0 since the 2026-12-05 21:43 relaunch), ckpt 55 ranks in 7 files, sep=0, mem 4/15 GB, load 7.11 7.08 7.06, up 3 hours, 0 minutes.

### 2026-12-06 03:36 UTC check-in
- 7 KWEDGE processes running (checkpointing, checkpoints committed), no separators. KWEDGE d=8 443 of 514 computed (+1 since the 2026-12-05 21:43 relaunch), ckpt 117 ranks in 6 files, sep=0, mem 5/15 GB, load 7.58 7.14 7.05, up 6 hours, 0 minutes. First component since the relaunch finished at 03:34 (6-1-1_5-3_4-2-2, g=1, dims 945/1260/560, 21051 s, no separation); worker 403 moved on to 5-3_5-3_3-3-2. The d13 and d10 agents push again since 2026-12-05 22:34 / 2026-12-06 00:11 (no hits).

### 2026-12-06 06:37 UTC check-in
- 7 KWEDGE processes running (checkpointing, checkpoints committed), no separators. KWEDGE d=8 445 of 514 computed (+3 since the 2026-12-05 21:43 relaunch), ckpt 139 ranks in 6 files, sep=0, mem 9/15 GB, load 7.05 7.01 7.00, up 9 hours, 0 minutes. Two more components finished since 03:36: 5-3_5-2-1_3-2-2-1 (g=2, 23705 s, 04:18) and 8_7-1_7-1 (g=1, 31687 s, 06:31), both no separation; new claims 5-3_5-3_5-1-1-1 (04:18) and 5-3_4-4_4-3-1 (06:31).

### 2026-12-06 09:36 UTC check-in
- 7 KWEDGE processes running (checkpointing, checkpoints committed), no separators. KWEDGE d=8 448 of 514 computed (+6 since the 2026-12-05 21:43 relaunch), ckpt 133 ranks in 7 files, sep=0, mem 6/15 GB, load 7.10 7.03 7.01, up 12 hours, 0 minutes. Three more components finished since 06:37: 5-2-1_5-1-1-1_4-3-1 (g=4, 33810 s, 07:06), 5-3_5-3_3-3-2 (g=1, 17539 s, 08:26), 5-3_5-3_5-1-1-1 (g=1, 17227 s, 09:05), all no separation; new claims 6-2_6-1-1_4-2-1-1, 6-2_4-3-1_3-3-2, 6-2_5-1-1-1_4-3-1.

### 2026-12-06 12:37 UTC check-in
- 7 KWEDGE processes running (checkpointing, checkpoints committed), no separators. KWEDGE d=8 453 of 514 computed (+11 since the 2026-12-05 21:43 relaunch), ckpt 57 ranks in 3 files, sep=0, mem 5/15 GB, load 7.00 7.00 7.00, up 15 hours, 0 minutes. Five more components finished since 09:36: 5-3_4-3-1_4-2-1-1 (g=4, 43047 s, 09:40), 6-1-1_5-2-1_4-2-1-1 (g=3, 46919 s, 10:45), 6-2_6-1-1_4-2-1-1 (g=1, 12:14), 5-2-1_4-3-1_3-3-2 (g=5, 53165 s, 12:29), 5-3_4-4_4-3-1 (g=1, 21896 s, 12:36), all no separation; the last of the 7 components claimed at the relaunch is gone from the queue. New claims 5-3_5-2-1_3-3-1-1, 5-3_4-3-1_4-2-2, 6-1-1_5-2-1_4-4, 7-1_5-3_4-4, 7-1_5-2-1_5-1-1-1. A session-only restart at ~10:31 (uptime unbroken, workers alive) killed only the keep-alive and monitor, re-armed at 10:33.

### 2026-12-06 15:37 UTC check-in
- 6 KWEDGE processes running (checkpointing, checkpoints committed) plus the memory governor, no separators. KWEDGE d=8 454 of 514 computed (+12 since the 2026-12-05 21:43 relaunch), ckpt 149 ranks in 7 files, sep=0, memcg 8855/13674 MiB (free: 9/15 GB), load 6.00 6.09 6.45, up 18 hours, 0 minutes. One component finished since 12:37: 6-2_5-1-1-1_4-3-1 (g=1, 17063 s, 13:49, no separation).
- FIRST OOM KILL of the run at 15:26: the Bash tool's processes live in a memory cgroup with a 13.35 GiB limit (memory.limit_in_bytes 14338465792, below the 15 GB `free` reports); with four components at 2.3-3.0 GB each the cgroup hit its limit and the kernel killed worker pid 391 (5-3_5-2-1_3-3-1-1, 3.1 GB RSS; its checkpoint of 15:16 survives, the dead claim will be taken over by the next worker that frees up, so at most 10 min of work were lost). I had paused pid 393 by hand at 15:26 when `free` showed 13.9 GB, too late. Decision: continue with 6 workers (4 cores are saturated by 6 single-threaded workers as well as by 7, so throughput is unchanged and peak memory is lower) and run memgov.sh (new, tracked): it reads the workers' memcg usage every 20 s, SIGSTOPs the largest running worker above limit-1.5 GiB (12138 MiB) and SIGCONTs the longest-paused one below limit-3.5 GiB (10090 MiB), at most 2 paused, at least 3 running; log live/governor.log, pid live/governor.pid. Trigger prompt and monitor updated accordingly.

### 2026-12-06 18:37 UTC check-in
- 6 KWEDGE processes running (checkpointing, checkpoints committed) plus the memory governor (no pause needed so far), no separators. KWEDGE d=8 459 of 514 computed (+17 since the 2026-12-05 21:43 relaunch), ckpt 60 ranks in 3 files, sep=0, memcg 2355/13674 MiB, governor events 0, load 6.07 6.04 6.00, up 21 hours, 0 minutes. Five components finished since 15:37: 6-2_4-3-1_3-3-2 (g=2, 26254 s, 15:44), 5-3_5-2-1_3-3-1-1 (g=2, the OOM-orphaned one, resumed from its 33-rank checkpoint by worker 403 and finished after 4001 s at 16:50), 7-1_5-2-1_5-1-1-1 (g=1, 17182 s, 17:22), 6-1-1_5-2-1_4-4 (g=1, 18654 s, 17:25), 7-1_5-3_4-4 (g=1, 19044 s, 17:46), all no separation. New claims 5-3_5-3_4-2-1-1, 5-2-1_4-3-1_4-2-1-1, 5-2-1_5-2-1_3-2-2-1, 6-1-1_5-2-1_4-2-2.

### 2026-12-06 21:34 UTC check-in
- 6 KWEDGE processes running (checkpointing, checkpoints committed) plus the memory governor (no pause needed so far), no separators. KWEDGE d=8 460 of 514 computed (+18 since the 2026-12-05 21:43 relaunch), ckpt 91 ranks in 4 files, sep=0, memcg 4066/13674 MiB, governor events 0, load 5.96 6.00 6.00, up 23 hours, 57 minutes. One component finished since 18:37: 6-1-1_6-1-1_6-1-1 (g=1, 22369 s, 20:02, no separation); new claim 6-2_4-3-1_4-2-1-1. Throughput 2026-12-06 (first full day after the outage, 21:43 Dec 5 relaunch to 21:33): 18 components (442 -> 460), with the 7 in-progress components restarted from scratch and one OOM kill; 54 left (6 in progress), completion expected around 2026-12-09 .. 12-12 (the remaining components are the heaviest).

### 2026-12-07 00:31 UTC check-in
- 6 KWEDGE processes running (checkpointing, checkpoints committed) plus the memory governor (no pause needed so far), no separators. KWEDGE d=8 462 of 514 computed (+20 since the 2026-12-05 21:43 relaunch), ckpt 85 ranks in 6 files, sep=0, memcg 7646/13674 MiB, governor events 0, oom 1, load 6.00 6.00 6.00, up 1 day, 2 hours, 55 minutes. Finished since the last check-in: 5-3_4-3-1_4-2-2 (21:45), 5-3_5-3_4-2-1-1 (22:26). Session-only restart at ~23:29 (workers unaffected).

### 2026-12-07 03:28 UTC check-in
- 6 KWEDGE processes running (checkpointing, checkpoints committed) plus the memory governor (no pause needed so far), no separators. KWEDGE d=8 465 of 514 computed (+23 since the 2026-12-05 21:43 relaunch), ckpt 49 ranks in 3 files, sep=0, memcg 5145/13674 MiB, governor events 0, oom 1, load 5.97 5.99 6.00, up 1 day, 5 hours, 52 minutes. Finished since the last check-in: 5-2-1_5-2-1_3-2-2-1 (02:22), 6-1-1_5-2-1_4-2-2 (02:37), 5-3_5-3_4-4 (03:27).

### 2026-12-07 06:36 UTC check-in
- 6 KWEDGE processes running (checkpointing, checkpoints committed) plus the memory governor (no pause needed so far; memcg peaked near 11 GiB at 06:18), no separators. KWEDGE d=8 466 of 514 computed (+24 since the 2026-12-05 21:43 relaunch), ckpt 106 ranks in 6 files, sep=0, memcg 7072/13674 MiB, governor events 0, oom 1, load 6.11 6.05 6.01, up 1 day, 9 hours, 0 minutes. Finished since the last check-in: 6-2_4-3-1_4-2-1-1 (05:01).

### 2026-12-07 07:50 UTC: container replacement with the disk intact
- The container was replaced at about 07:44 UTC (uptime 0 at 07:49, new kernel build, no worker processes, live/, claims5_kw8 and ckpt5_kw8 intact, libraries installed). Stale pid claims deleted, 6 KWEDGE workers (pids 293, 295, 297, 299, 301, 303) and the memory governor (pid 305) relaunched at 07:50; all 6 in-progress components were re-claimed and resumed from their checkpoints (21-24 ranks each, last checkpoint written 07:43), so at most a few minutes of rank work per worker were lost. 467 of 514 computed, 47 to do. Earlier the same morning the governor paused worker 395 for the first time (07:05, 12817 MiB used) and resumed it at 07:16 (8853 MiB): no OOM kill, no work lost.

### 2026-12-07 09:34 UTC check-in
- 6 KWEDGE processes alive (relaunched 07:50 after the container replacement, checkpointing, checkpoints committed) plus the memory governor, no separators. KWEDGE d=8 467 of 514 computed (+25 since the 2026-12-05 21:43 relaunch), ckpt 158 ranks in 5 files, sep=0, memcg 12969/13674 MiB, 4 of 6 workers paused by the governor, governor events 6, oom 0, load 2.00 2.50 3.99, up 1 hour, 45 minutes. Finished since the last check-in: 8_5-3_5-3 (07:06). Governor: first pause/resume cycle 07:05-07:16 (pid 395); at 09:21 it paused the two largest workers (3.0 and 3.5 GB, at their plateau) while the light ones kept growing and usage reached 13.0 GiB of 13.35, so at 09:25 memgov.sh was changed to pause the SMALLEST running worker, up to 4 paused (commit a7a75a8); it then paused 293 and 303, leaving the two heavy workers 295 and 297 running; no OOM kill.

### 2026-12-07 12:28 UTC check-in
- 6 KWEDGE processes running (checkpointing, checkpoints committed) plus the memory governor (no pause since 09:26; all four paused workers were resumed 09:45-09:46 when two heavy components finished), no separators. KWEDGE d=8 471 of 514 computed (+29 since the 2026-12-05 21:43 relaunch), ckpt 89 ranks in 6 files, sep=0, memcg 7249/13674 MiB, 0 of 6 workers paused, governor events 10, oom 0, load 6.11 6.06 6.01, up 4 hours, 40 minutes. Finished since the last check-in: 5-2-1_4-4_4-3-1 (09:43), 5-3_5-2-1_3-3-2 (09:45), 6-2_5-2-1_3-2-2-1 (09:52), 5-3_5-2-1_5-1-1-1 (10:12).

### 2026-12-07 15:31 UTC check-in
- 6 KWEDGE processes running (checkpointing, checkpoints committed) plus the memory governor (no pause since 09:26), no separators. KWEDGE d=8 474 of 514 computed (+32 since the 2026-12-05 21:43 relaunch), ckpt 59 ranks in 3 files, sep=0, memcg 5394/13674 MiB, 0 of 6 workers paused, governor events 10, oom 0, load 6.00 6.02 6.00, up 7 hours, 42 minutes. Finished since the last check-in: 6-2_4-4_4-3-1 (14:02), 6-2_5-3_3-3-2 (15:19), 7-1_5-2-1_4-2-1-1 (15:23). Worker 293 has been on one rank of 5-2-1_4-3-1_4-2-1-1 (24 of 36 ranks done) since 09:22 with CPU time accruing normally: a long rank, not a hang.

### 2026-12-07 18:29 UTC check-in
- 6 KWEDGE processes running (checkpointing, checkpoints committed) plus the memory governor (no pause since 09:26), no separators. KWEDGE d=8 474 of 514 computed (+32 since the 2026-12-05 21:43 relaunch), ckpt 136 ranks in 6 files, sep=0, memcg 8028/13674 MiB, 0 of 6 workers paused, governor events 10, oom 0, load 6.00 6.03 6.00, up 10 hours, 40 minutes. No component finished since the 15:31 check-in (all 6 workers are deep in their current components).

### 2026-12-07 21:37 UTC check-in (daily throughput)
- 6 KWEDGE processes running (checkpointing, checkpoints committed) plus the memory governor (no pause since 09:26), no separators. KWEDGE d=8 477 of 514 computed (+35 since the 2026-12-05 21:43 relaunch; 17 in the 24 h since the 2026-12-06 21:34 check-in, which included the 07:44 container replacement and the memory squeeze), ckpt 111 ranks in 5 files, sep=0, memcg 8072/13674 MiB, 0 of 6 workers paused, governor events 10, oom 0, load 6.00 6.00 6.00, up 13 hours, 48 minutes. Finished since the last check-in: 5-2-1_4-3-1_4-2-1-1 (18:37, g=10, 25 h of work in total), 5-2-1_5-2-1_3-3-1-1 (19:01), 6-2_5-2-1_3-3-1-1 (19:30). Session-only restart at ~20:45 (workers unaffected).

### 2026-12-08 00:36 UTC check-in
- 6 KWEDGE processes running (checkpointing, checkpoints committed) plus the memory governor (no pause since 2026-12-07 09:26), no separators. KWEDGE d=8 480 of 514 computed (+38 since the 2026-12-05 21:43 relaunch), ckpt 96 ranks in 5 files, sep=0, memcg 9696/13674 MiB, 0 of 6 workers paused, governor events 10, oom 0, load 6.10 6.07 6.01, up 16 hours, 48 minutes. Finished since the last check-in: 5-3_5-3_4-2-2 (21:49), 6-2_4-3-1_4-2-2 (21:53), 7-1_6-1-1_6-1-1 (00:16).

### 2026-12-08 01:48 UTC: container replacement with the disk intact
- The container was replaced at about 01:46 UTC (uptime 0 at 01:47, new kernel build, no worker processes, live/, claims5_kw8 and ckpt5_kw8 intact, libraries installed; the last checkpoint was written at 01:46). Stale pid claims deleted, 6 KWEDGE workers (pids 300, 302, 304, 306, 308, 310) and the memory governor (pid 312) relaunched at 01:47; all 6 in-progress components were re-claimed and 5 resumed from their checkpoints (12-33 ranks each; the sixth had been claimed at 00:50 and had no rank yet), so at most minutes of rank work per worker were lost. 481 of 514 computed, 33 to do.

### 2026-12-08 03:30 UTC check-in
- 6 KWEDGE processes running (relaunched 01:47 after the container replacement, checkpointing, checkpoints committed) plus the memory governor (no pause since 2026-12-07 09:26), no separators. KWEDGE d=8 483 of 514 computed (+41 since the 2026-12-05 21:43 relaunch), ckpt 63 ranks in 4 files, sep=0, memcg 2942/13674 MiB, 0 of 6 workers paused, governor events 10, oom 0, load 6.01 6.03 6.00, up 1 hour, 43 minutes. Finished since the last check-in: 5-2-1_4-3-1_4-2-2 (00:50, g=7), 6-2_5-3_4-2-1-1 (02:22).

### 2026-12-08 06:29 UTC check-in
- 6 KWEDGE processes running (checkpointing, checkpoints committed) plus the memory governor (two short pause/resume cycles at 04:40-04:42 and 04:52-04:54 under the smallest-worker rule, no OOM kill), no separators. KWEDGE d=8 485 of 514 computed (+43 since the 2026-12-05 21:43 relaunch), ckpt 73 ranks in 5 files, sep=0, memcg 5563/13674 MiB, 0 of 6 workers paused, governor events 16, oom 0, load 6.02 6.01 6.00, up 4 hours, 42 minutes. Finished since the last check-in: 7-1_5-2-1_4-2-2 (03:30), 5-3_5-2-1_4-4 (05:00), 5-3_5-2-1_4-2-1-1 (05:59, g=4).

### 2026-12-08 09:29 UTC check-in
- 6 KWEDGE processes running (checkpointing, checkpoints committed) plus the memory governor (no pause since 04:54, no OOM kill), no separators. KWEDGE d=8 486 of 514 computed (+44 since the 2026-12-05 21:43 relaunch), ckpt 109 ranks in 5 files, sep=0, memcg 4622/13674 MiB, 0 of 6 workers paused, governor events 16, oom 0, load 6.06 6.03 6.00, up 7 hours, 42 minutes. Finished since the last check-in: 6-2_5-2-1_3-3-2 at 07:49 (the 06:29 note already covered everything up to 485). Six components in progress: 4-3-1_4-3-1_4-3-1 (claimed 07:49, still building), 5-2-1_5-2-1_3-3-2, 5-2-1_5-2-1_5-1-1-1, 6-1-1_4-3-1_4-3-1 and 6-2_5-2-1_5-1-1-1 (24 of 36 ranks each), 6-1-1_6-1-1_5-3 (13 ranks).

### 2026-12-08 12:28 UTC check-in
- 6 KWEDGE processes running (checkpointing, checkpoints committed) plus the memory governor (no pause since 04:54, no OOM kill), no separators. KWEDGE d=8 488 of 514 computed (+46 since the 2026-12-05 21:43 relaunch), ckpt 101 ranks in 3 files, sep=0, memcg 8261/13674 MiB, 0 of 6 workers paused, governor events 16, oom 0, load 6.06 6.02 6.00, up 10 hours, 41 minutes. Finished since the last check-in: 6-2_5-2-1_5-1-1-1 (g=2, 11:12) and 5-2-1_5-2-1_3-3-2 (g=4, 11:57). Six in progress: 5-2-1_5-2-1_5-1-1-1 (32 of 36 ranks), 6-1-1_6-1-1_5-3 (29), 6-1-1_4-3-1_4-3-1 (27), and three still building their tensors: 4-3-1_4-3-1_4-3-1 (claimed 07:49), 5-3_5-2-1_4-2-2 (11:12), 5-2-1_5-2-1_4-2-1-1 (11:57).

### 2026-12-08 15:35 UTC check-in
- 6 KWEDGE processes running (checkpointing, checkpoints committed) plus the memory governor (no pause since 04:54, no OOM kill), no separators. KWEDGE d=8 491 of 514 computed (+49 since the 2026-12-05 21:43 relaunch), ckpt 59 ranks in 4 files, sep=0, memcg 8230/13674 MiB, 0 of 6 workers paused, governor events 16, oom 0, load 6.06 6.01 6.00, up 13 hours, 48 minutes. Finished since the last check-in: 5-2-1_5-2-1_5-1-1-1 (g=5) 6-1-1_4-3-1_4-3-1 (g=4) 6-1-1_6-1-1_5-3 (g=1), all negative. In progress: 4-3-1_4-3-1_4-3-1 (building, claimed 07:49), 5-2-1_5-2-1_4-2-1-1 (building, claimed 11:57), 5-3_5-2-1_4-2-2 (12 ranks), 6-2_5-2-1_4-2-1-1 (7 ranks), 6-2_5-3_4-2-2 (17 ranks), 6-2_6-2_5-1-1-1 (23 ranks). A session-only restart at ~14:43 (uptime unbroken, workers alive) killed only the keep-alive and the monitor, both re-armed at 14:44.

### 2026-12-08 18:33 UTC check-in
- 6 KWEDGE processes running (checkpointing, checkpoints committed) plus the memory governor (no pause since 04:54, no OOM kill), no separators. KWEDGE d=8 493 of 514 computed (+51 since the 2026-12-05 21:43 relaunch), ckpt 52 ranks in 4 files, sep=0, memcg 6835/13674 MiB, 0 of 6 workers paused, governor events 16, oom 0, load 6.04 6.03 6.00, up 16 hours, 46 minutes. Finished since the last check-in: 6-2_5-3_4-2-2 (g=1), 6-2_6-2_5-1-1-1 (g=1), all negative. In progress: 4-3-1_4-3-1_4-3-1 (12 ranks), 5-2-1_5-2-1_4-2-1-1 (5 ranks), 5-2-1_5-2-1_4-4 (building, claimed 17:21), 5-3_5-2-1_4-2-2 (23 ranks), 6-2_5-2-1_4-2-1-1 (12 ranks), 8_5-2-1_5-2-1 (building, claimed 18:17).

### 2026-12-08 21:33 UTC check-in (daily throughput)
- 6 KWEDGE processes running (checkpointing, checkpoints committed) plus the memory governor, no separators. KWEDGE d=8 493 of 514 computed (+51 since the 2026-12-05 21:43 relaunch), ckpt 88 ranks in 6 files, sep=0, memcg 7504/13674 MiB, 0 of 6 workers paused, governor events 26, oom 0, load 6.00 6.00 6.00, up 19 hours, 45 minutes. Finished since the last check-in: none. In progress: 4-3-1_4-3-1_4-3-1 (12 ranks), 5-2-1_5-2-1_4-2-1-1 (12 ranks), 5-2-1_5-2-1_4-4 (12 ranks), 5-3_5-2-1_4-2-2 (25 ranks), 6-2_5-2-1_4-2-1-1 (24 ranks), 8_5-2-1_5-2-1 (3 ranks). Daily throughput: 16 components in the 24 h since the 2026-12-07 21:37 check-in (477 -> 493), 21 left; at this rate the pass ends around 2026-12-10, but the remaining components are the largest (the current six have been running 3-14 h each). Memory squeeze 19:33-19:55: three workers held 3.4-3.6 GB flattenings at once, usage reached 12.8 GiB (peak 12980 MiB, below the 13674 MiB limit), the governor paused the four light workers (308, 304, 306, 310 at 19:33-19:34), briefly resumed/re-paused 308 at 19:40 when a rank ended, and resumed all four at 19:54-19:55 when worker 302 freed its flattening; no OOM kill, about 20 worker-minutes lost, 26 governor events in total.

### 2026-12-08 23:44 UTC: container replacement with the disk intact
- At ~23:40 the container was replaced (uptime 0, kernel 6.18.44-fc-v1401, no workers; live/, claims5_kw8, ckpt5_kw8 and the libraries present). Stale pid claims deleted (53 done claims kept), 6 workers (pids 544-554) and the governor (pid 556) relaunched at 23:42 from one shell; `# 19 components to do` confirmed, no tracebacks. The same six components were re-claimed: 4-3-1_4-3-1_4-3-1 (12 ranks), 5-2-1_5-2-1_4-2-1-1 (12), 5-2-1_5-2-1_4-4 (24), 8_5-2-1_5-2-1 (12) resume from their checkpoints after rebuilding their tensors; 6-1-1_5-3_4-3-1 (claimed 22:35) and 7-1_7-1_6-1-1 (claimed 23:16) had no checkpoint yet and restart their builds, about 1 h and 25 min of work lost. 495 of 514 computed, 19 left, no separators.

### 2026-12-09 00:35 UTC check-in
- 6 KWEDGE processes running since the 23:42 relaunch (pids 544-554, rebuilding their tensors or resuming from checkpoints) plus the memory governor (pid 556, no event since the relaunch, no OOM kill), no separators. KWEDGE d=8 495 of 514 computed (+53 since the 2026-12-05 21:43 relaunch), ckpt 60 ranks in 4 files, sep=0, memcg 3320/13674 MiB, 0 of 6 workers paused, governor events 26, oom 0, load 6.00 6.00 5.85, up 54 minutes. Finished since the 21:33 check-in: 5-3_5-2-1_4-2-2 (g=3), 6-2_5-2-1_4-2-1-1 (g=3), all negative. In progress: 4-3-1_4-3-1_4-3-1 (12 ranks), 5-2-1_5-2-1_4-2-1-1 (12 ranks), 5-2-1_5-2-1_4-4 (24 ranks), 6-1-1_5-3_4-3-1 (building, claimed 23:42), 7-1_7-1_6-1-1 (building, claimed 23:42), 8_5-2-1_5-2-1 (12 ranks).

### 2026-12-09 03:34 UTC check-in
- 6 KWEDGE processes running (pids 544-554 since the 23:42 relaunch, checkpointing, checkpoints committed) plus the memory governor (pid 556, no event since the relaunch, no OOM kill), no separators. KWEDGE d=8 496 of 514 computed (+54 since the 2026-12-05 21:43 relaunch), ckpt 74 ranks in 5 files, sep=0, memcg 6553/13674 MiB, 0 of 6 workers paused, governor events 26, oom 0, load 6.00 6.00 6.00, up 3 hours, 52 minutes. Finished since the last check-in: 5-2-1_5-2-1_4-4 (g=2), all negative. In progress: 4-3-1_4-3-1_4-3-1 (12 ranks), 5-2-1_5-2-1_4-2-1-1 (12 ranks), 6-1-1_5-3_4-3-1 (11 ranks), 7-1_4-3-1_4-3-1 (building, claimed 02:22), 7-1_7-1_6-1-1 (15 ranks), 8_5-2-1_5-2-1 (24 ranks).

### 2026-12-09 04:00 UTC: container replacement with the disk intact (second within 4.3 h)
- At ~03:56 the container was replaced again (uptime 0, kernel 6.18.44-fc-v1422, no workers; live/, claims5_kw8, ckpt5_kw8 and the libraries present). Stale pid claims deleted (54 done claims kept), 6 workers (pids 545-555) and the governor (pid 557) relaunched at 03:57; `# 18 components to do` confirmed, no tracebacks. All six components were re-claimed; five resume from checkpoints after rebuilding their tensors (4-3-1_4-3-1_4-3-1 12 ranks, 5-2-1_5-2-1_4-2-1-1 12, 6-1-1_5-3_4-3-1 12, 7-1_7-1_6-1-1 21, 8_5-2-1_5-2-1 24), 7-1_4-3-1_4-3-1 (claimed 02:22) had no checkpoint and restarts its build (about 1.5 h lost). 4-3-1_4-3-1_4-3-1 and 5-2-1_5-2-1_4-2-1-1 have now been interrupted twice during long rebuilds without finishing a new rank since 18:03 and 20:15 yesterday. 496 of 514 computed, 18 left, no separators.

### 2026-12-09 06:33 UTC check-in
- 6 KWEDGE processes running (pids 545-555 since the 03:57 relaunch, checkpointing, checkpoints committed) plus the memory governor (pid 557, no event since the relaunch, no OOM kill), no separators. KWEDGE d=8 496 of 514 computed (+54 since the 2026-12-05 21:43 relaunch), ckpt 95 ranks in 6 files, sep=0, memcg 9412/13674 MiB, 0 of 6 workers paused, governor events 26, oom 0, load 6.04 6.01 6.00, up 2 hours, 35 minutes. Finished since the last check-in: none (the 03:56 replacement forced every worker to rebuild its tensor). In progress: 4-3-1_4-3-1_4-3-1 (12 ranks @18:03), 5-2-1_5-2-1_4-2-1-1 (12 ranks @20:15), 6-1-1_5-3_4-3-1 (12 ranks @03:47), 7-1_4-3-1_4-3-1 (1 ranks @06:32), 7-1_7-1_6-1-1 (33 ranks @06:32), 8_5-2-1_5-2-1 (25 ranks @06:32).

### 2026-12-09 09:31 UTC check-in
- 6 KWEDGE processes running (pids 545-555 since the 03:57 relaunch, checkpointing, checkpoints committed) plus the memory governor (pid 557, no event since the relaunch, no OOM kill), no separators. KWEDGE d=8 498 of 514 computed (+56 since the 2026-12-05 21:43 relaunch), ckpt 72 ranks in 5 files, sep=0, memcg 3536/13674 MiB, 0 of 6 workers paused, governor events 26, oom 0, load 6.03 6.01 6.00, up 5 hours, 34 minutes. Finished since the last check-in: 7-1_7-1_6-1-1 (g=1), 8_5-2-1_5-2-1 (g=1), all negative. In progress: 4-3-1_4-3-1_4-3-1 (12 ranks @18:03), 5-2-1_5-2-1_4-2-1-1 (12 ranks @20:15), 6-1-1_5-3_4-3-1 (24 ranks @07:58), 6-1-1_6-1-1_5-2-1 (building, claimed 07:26), 6-2_5-2-1_4-4 (12 ranks @09:01), 7-1_4-3-1_4-3-1 (12 ranks @07:49).

### 2026-12-09 12:31 UTC check-in
- 6 KWEDGE processes running (pids 545-555 since the 03:57 relaunch, checkpointing, checkpoints committed) plus the memory governor (pid 557; one short squeeze 11:16-11:19 with four pauses and four resumes, peak 12367 MiB, no OOM kill), no separators. KWEDGE d=8 498 of 514 computed (+56 since the 2026-12-05 21:43 relaunch), ckpt 134 ranks in 6 files, sep=0, memcg 8193/13674 MiB, 0 of 6 workers paused, governor events 34, oom 0, load 6.01 6.04 6.00, up 8 hours, 33 minutes. Finished since the last check-in: none. In progress: 4-3-1_4-3-1_4-3-1 (12 ranks @18:03), 5-2-1_5-2-1_4-2-1-1 (21 ranks @12:08), 6-1-1_5-3_4-3-1 (35 ranks @12:20), 6-1-1_6-1-1_5-2-1 (12 ranks @12:12), 6-2_5-2-1_4-4 (30 ranks @12:30), 7-1_4-3-1_4-3-1 (24 ranks @12:00).

### 2026-12-09 15:30 UTC check-in
- 6 KWEDGE processes running (pids 545-555 since the 03:57 relaunch, checkpointing, checkpoints committed) plus the memory governor (pid 557, no event since the 11:16-11:19 squeeze, no OOM kill), no separators. KWEDGE d=8 500 of 514 computed (+58 since the 2026-12-05 21:43 relaunch), ckpt 93 ranks in 5 files, sep=0, memcg 9647/13674 MiB, 0 of 6 workers paused, governor events 34, oom 0, load 6.02 6.02 6.00, up 11 hours, 32 minutes. Finished since the last check-in: 6-1-1_5-3_4-3-1 (g=2), 6-2_5-2-1_4-4 (g=1), all negative. In progress: 4-3-1_4-3-1_4-3-1 (19 ranks @15:29), 5-2-1_5-2-1_4-2-1-1 (24 ranks @13:00), 5-2-1_5-2-1_4-2-2 (building, claimed 12:31), 6-1-1_6-1-1_5-2-1 (12 ranks @12:31), 6-2_6-2_4-4 (9 ranks @15:05), 7-1_4-3-1_4-3-1 (29 ranks @15:26).

### 2026-12-09 18:36 UTC check-in
- 6 KWEDGE processes running (pids 545-555 since the 03:57 relaunch, checkpointing, checkpoints committed) plus the memory governor (pid 557, no event since 11:19, no OOM kill), no separators. A session-only restart at ~16:53 (uptime unbroken, workers alive) killed only the keep-alive and the monitor, both re-armed at 16:54. KWEDGE d=8 501 of 514 computed (+59 since the 2026-12-05 21:43 relaunch), ckpt 97 ranks in 5 files, sep=0, memcg 4429/13674 MiB, 0 of 6 workers paused, governor events 34, oom 0, load 6.12 6.06 6.01, up 14 hours, 39 minutes. Finished since the last check-in: 7-1_4-3-1_4-3-1 (g=2), all negative. In progress: 4-3-1_4-3-1_4-3-1 (24 ranks @16:38), 5-2-1_5-2-1_4-2-1-1 (24 ranks @13:00), 5-2-1_5-2-1_4-2-2 (1 ranks @18:31), 6-1-1_6-1-1_5-2-1 (24 ranks @17:02), 6-2_6-1-1_6-1-1 (building, claimed 16:26), 6-2_6-2_4-4 (24 ranks @18:30).

### 2026-12-12 21:43 UTC: outage 2026-12-09 ~20:46 .. 2026-12-12 21:36 (session offline about 3 days; container replaced with the disk intact)
- The six workers died at about 20:46 on 2026-12-09 (last checkpoint write 20:46, last log line 20:45) and the session itself was offline until 2026-12-12 21:36, when the 24 queued check-ins (2026-12-09 21:36 .. 2026-12-12 18:36) were delivered at once: about 73 h without computation. The new container (kernel 6.18.44-fc-v1607, uptime 3 min at 21:39) has the disk intact: live/, claims5_kw8, ckpt5_kw8 and the libraries are present, no OOM kill.
- State at the loss: 502 of 514 computed (6-2_6-2_4-4 (g=1) finished at 20:45 after the 20:19 commit, negative), 12 left: 6 claimed (4-3-1_4-3-1_4-3-1 24 ranks checkpointed, 5-2-1_5-2-1_4-2-1-1 32, 5-2-1_5-2-1_4-2-2 12, 6-1-1_6-1-1_5-2-1 29, 6-2_6-1-1_6-1-1 12, 8_6-2_6-2 claimed at 20:45 without a checkpoint yet) and 6 unclaimed. The checkpoints written after the last commit (5-2-1_5-2-1_4-2-1-1 26 to 32 ranks, 5-2-1_5-2-1_4-2-2 11 to 12, 6-1-1_6-1-1_5-2-1 25 to 29) survived on disk and are committed with this note.
- 21:40: stale pid claims deleted, 6 workers relaunched (pids 781, 783, 785, 787, 789, 791; `# 12 components to do`, no tracebacks) and the memory governor (pid 795). The 5 checkpointed components were re-claimed at once and resume after their rebuild phases (0.5-9.5 h before a new rank), 8_6-2_6-2 restarts from scratch. Lost besides the 73 h: the rebuild phases and the unfinished ranks since the last checkpoints (about 0.5-4 h of work per worker).
- Status: KWEDGE d=8 502 of 514 computed (+60 since the 2026-12-05 21:43 relaunch), sep=0, 36 governor events so far, oom 0, memcg 4623/13674 MiB right after the relaunch. No separator anywhere.

### 2026-12-13 00:36 UTC check-in
- 6 KWEDGE processes running (pids 781-791, relaunched 2026-12-12 21:40 after the 3-day outage) plus the memory governor (pid 795), no separators. KWEDGE d=8 504 of 514 computed (+62 since the 2026-12-05 21:43 relaunch), ckpt 58 ranks in 4 files, sep=0, memcg 8381/13674 MiB, 0 of 6 workers paused, governor events 36, oom 0, load 5.99 5.99 6.00, up 3 hours, 0 minutes. Finished since the last check-in: 5-2-1_5-2-1_4-2-1-1 (g=9), 6-1-1_6-1-1_5-2-1 (g=2), all negative. In progress: 4-3-1_4-3-1_4-3-1 (24 ranks), 5-2-1_5-2-1_4-2-2 (12 ranks), 5-3_4-3-1_4-3-1 (rebuilding), 6-2_5-2-1_4-2-2 (rebuilding), 6-2_6-1-1_6-1-1 (21 ranks), 8_6-2_6-2 (1 ranks).

### 2026-12-13 03:37 UTC check-in
- 6 KWEDGE processes running (pids 781-791) plus the memory governor (pid 795), no separators. KWEDGE d=8 504 of 514 computed (+62 since the 2026-12-05 21:43 relaunch), ckpt 105 ranks in 6 files, sep=0, memcg 10475/13674 MiB, 0 of 6 workers paused, governor events 36, oom 0, load 6.00 6.00 6.00, up 6 hours, 0 minutes. Finished since the last check-in: none. In progress: 4-3-1_4-3-1_4-3-1 (24 ranks), 5-2-1_5-2-1_4-2-2 (21 ranks), 5-3_4-3-1_4-3-1 (5 ranks), 6-2_5-2-1_4-2-2 (12 ranks), 6-2_6-1-1_6-1-1 (31 ranks), 8_6-2_6-2 (12 ranks).

### 2026-12-13 06:37 UTC check-in
- 6 KWEDGE processes running (pids 781-791) plus the memory governor (pid 795), no separators. KWEDGE d=8 505 of 514 computed (+63 since the 2026-12-05 21:43 relaunch), ckpt 108 ranks in 5 files, sep=0, memcg 4265/13674 MiB, 0 of 6 workers paused, governor events 44, oom 0, load 6.00 6.00 6.00, up 9 hours, 0 minutes. Finished since the last check-in: 6-2_6-1-1_6-1-1 (g=2), all negative. In progress: 4-3-1_4-3-1_4-3-1 (24 ranks), 5-2-1_5-2-1_4-2-2 (24 ranks), 5-3_4-3-1_4-3-1 (12 ranks), 6-1-1_5-2-1_4-3-1 (rebuilding), 6-2_5-2-1_4-2-2 (24 ranks), 8_6-2_6-2 (24 ranks). Memory squeeze 03:48-04:17: the governor paused 783, 781, 785, 789 at 13133-13167 MiB (peak 13345 MiB, the closest approach to the 13674 MiB limit so far, no allocation failure, no OOM kill) while 787 and 791 held 3.4 and 3.8 GB flattenings; both finished their ranks, usage fell to 7047 MiB at 04:04 and all four were resumed by 04:17; 8 governor events, about 1.5 worker-hours of pause.

### 2026-12-13 09:36 UTC check-in
- 6 KWEDGE processes running (pids 781-791) plus the memory governor (pid 795), no separators. KWEDGE d=8 508 of 514 computed (+66 since the 2026-12-05 21:43 relaunch), ckpt 53 ranks in 4 files, sep=0, memcg 8120/13674 MiB, 0 of 6 workers paused, governor events 44, oom 0, load 6.13 6.03 6.01, up 12 hours, 0 minutes. Finished since the last check-in: 4-3-1_4-3-1_4-3-1 (g=8), 6-2_5-2-1_4-2-2 (g=2), 8_6-2_6-2 (g=1), all negative. In progress: 5-2-1_5-2-1_4-2-2 (31 ranks), 5-3_4-3-1_4-3-1 (15 ranks), 6-1-1_5-2-1_4-3-1 (1 ranks), 6-1-1_5-3_5-3 (rebuilding), 6-2_6-1-1_4-3-1 (rebuilding), 6-2_6-2_4-2-2 (6 ranks). Since 09:02 every remaining component is claimed (nothing left in the queue), so the workers will exit one by one as they finish; the monitor now compares the worker count with the number of open claims.

### 2026-12-13 12:37 UTC check-in
- 5 KWEDGE processes running (one per open claim; pid 787 exited at 10:55 after finishing 5-2-1_5-2-1_4-2-2 with nothing left to claim) plus the memory governor (pid 795), no separators. KWEDGE d=8 509 of 514 computed (+67 since the 2026-12-05 21:43 relaunch), ckpt 89 ranks in 5 files, sep=0, memcg 10689/13674 MiB, 0 of 5 workers paused, governor events 56, oom 0, load 5.00 5.00 5.00, up 15 hours, 0 minutes. Finished since the last check-in: 5-2-1_5-2-1_4-2-2 (g=6), all negative. In progress: 5-3_4-3-1_4-3-1 (24 ranks), 6-1-1_5-2-1_4-3-1 (12 ranks), 6-1-1_5-3_5-3 (13 ranks), 6-2_6-1-1_4-3-1 (17 ranks), 6-2_6-2_4-2-2 (23 ranks). Second memory squeeze 10:09-10:55 (peak 13551 MiB, the closest approach to the limit so far, no OOM kill; governor PAUSE 787, 781, 789, 785 at 10:09-10:10, RESUME/PAUSE churn 10:25-10:41, all resumed by 10:55; 12 events). Session-only restart at ~10:05 (watchers re-armed, workers unaffected).

### 2026-12-13 15:37 UTC check-in
- 4 KWEDGE processes running (one per open claim; pid 783 exited at 14:55 after finishing 6-2_6-2_4-2-2) plus the memory governor (pid 795), no separators. KWEDGE d=8 510 of 514 computed (+68 since the 2026-12-05 21:43 relaunch), ckpt 101 ranks in 4 files, sep=0, memcg 8019/13674 MiB, 0 of 4 workers paused, governor events 56, oom 0, load 4.00 4.01 4.06, up 18 hours, 0 minutes. Finished since the last check-in: 6-2_6-2_4-2-2 (g=1), all negative. In progress: 5-3_4-3-1_4-3-1 (27 ranks), 6-1-1_5-2-1_4-3-1 (12 ranks), 6-1-1_5-3_5-3 (27 ranks), 6-2_6-1-1_4-3-1 (35 ranks).

### 2026-12-13 18:37 UTC check-in
- 1 KWEDGE process running (one per open claim; pids 781, 785, 791 exited at 15:38, 16:59 and 16:18 after finishing their components) plus the memory governor (pid 795), no separators. KWEDGE d=8 513 of 514 computed (+71 since the 2026-12-05 21:43 relaunch), ckpt 24 ranks in 1 files, sep=0, memcg 958/13674 MiB, 0 of 1 workers paused, governor events 56, oom 0, load 1.01 1.01 1.00, up 21 hours, 0 minutes. Finished since the last check-in: 5-3_4-3-1_4-3-1 (g=4), 6-1-1_5-3_5-3 (g=1), 6-2_6-1-1_4-3-1 (g=1), all negative. In progress: 6-1-1_5-2-1_4-3-1 (24 ranks, pid 789, cpu 14:49:27) (its third tensor rebuild since 16:48; its second one took about 5.5 h).

### 2026-12-13 21:38 UTC check-in (daily throughput)
- 1 KWEDGE process running (one per open claim) plus the memory governor (pid 795), no separators. KWEDGE d=8 513 of 514 computed (+71 since the 2026-12-05 21:43 relaunch), ckpt 31 ranks in 1 files, sep=0, memcg 1868/13674 MiB, 0 of 1 workers paused, governor events 56, oom 0, load 1.00 1.00 1.00, up 1 day, 2 minutes. Finished since the last check-in: none. In progress: 6-1-1_5-2-1_4-3-1 (31 ranks, pid 789, cpu 17:49:57) (its final tensor rebuild took 16:48-21:00, the last 12 ranks are under way). Daily throughput: 11 components in the 24 h since the 2026-12-12 21:40 relaunch (two memory squeezes and one session-only restart included), versus 9 in the last full day before the outage.

### 2026-12-13 22:13 UTC: KWEDGE Koszul C^5 d=8 pass COMPLETE
- The last component, 6-1-1_5-2-1_4-3-1 (g=3), finished at 22:13: no separation. All 514 computable components of the 549 large d=8 components that the generic pass size-skipped are now computed (72 non-SKIPPED `lam=` lines in the live kw8 logs plus the 442 earlier ones in the snapshot); the remaining 35 components lie above the 2e7 grid-cost cap and stay SKIPPED (size). Together with the 180 small components of the generic pass, 694 of the 729 C^5 d=8 components with g>=1 have been checked by Koszul flattenings of the isotypic tensor (exact mod p=524287, KBUDGET=5e7, MINPROD=3e6; tensors low/low2/high, factor 0..2, swap 0/1, p=1,2: 36 ranks per component). Result: NONE separates rank 9 from rank 10. Snapshot koszul5_d8_done.log: 694 computed lines, 477 SKIPPED lines, 0 separators.
- The last worker (pid 789) exited normally, no Traceback in any log, no open claims, no checkpoint files left; the memory governor (pid 795) was stopped; 56 governor events in the whole pass, one OOM kill (2026-12-06). The KWEDGE d=8 pass ran from 2026-11-17 to 2026-12-13 with about 13 days lost to container replacements and session outages.
- Overall status for C^5 rank 9 vs 10: classical isotypic flattenings complete and negative for d<=8; Koszul flattenings of the isotypic tensor complete and negative for d<=7 and for 694 of 729 components at d=8 (35 above the cap untested); stacked-U Koszul negative where computable (d=5 1/2, d=6 6/24, d=7 32/121); d13/d10 agents still running without hits. Open: the 35 above-cap d=8 components (need a larger budget or a sampled-grid approach), d=9.
