# Agent `partial`: PARTIAL multiplicity stacks (generic U of dim k = 1..g)

## Scope
The sweeps (sweep_fast.py) computed per component only gN (k = 1, generic functional) and HN / VN (k = g, U = M).
Here: generic k-dim U for all k = 1..g, both stack sides (H: U on the target side, V: U on the source side),
all 3 directions, for 455 (rank 8 vs 9) d = 6..9 and 555 (rank 9 vs 10) d = 6..8, components with g >= 3.

## Method (partial_sweep.py)
g independent fillings F_1..F_g (selected exactly as in sweep_fast), mixed by a random g x g matrix A:
G_i = sum_j A_ij F_j, so span(G_1..G_k) = generic k-dim U. H_k = [G_1|..|G_k], V_k = [G_1;..;G_k].
All k-prefix ranks from ONE left-to-right row-pivoted elimination (pivot columns = greedy leftmost independent
columns; rank of first m columns = #pivots < m). N1 = min(n_t, g n_ij)+8 source points, K = min(g n_t, n_ij)+8
target pairs; each block uses min(n_t, n_ij)+8 rows/cols on the non-stacked side (block rank <= min(n_t, n_ij)).
Output 'H2:a_1,..,a_g/b_1,..,b_g' = k-profile at r_low / r_high, direction 2.

Validation (444, r 6|7, d=8, ((6,2),(3,2,2,1),(3,2,2,1)), g=4): H1:225,304,304,304/225,309,309,309 (k=1 225/225,
k>=2 304/309) as expected; V1 225 flat, H2/H3 15 flat, V2/V3 15,30,45,60 flat. Command:
  PYTHONPATH=../../isotypic_flattenings OPENBLAS_NUM_THREADS=1 CLAIMDIR=/tmp/cv ONLY=val444.txt python3 partial_sweep.py 4 8 6,7 5

## Pruning (parse_logs.py, make_queues.py; from the existing sweep logs, nothing recomputed)
rank_k(T) is nondecreasing in k, rank_1 = gN, rank_g = HN/VN, and rank_k(r) <= rank_k(r+1). So a (component,
direction, side) can separate at an intermediate k only if gN != stack, and NOT if the full stack has full rank in
the stacking dimension (VN = g n_t resp. HN = g n_ij) on the rank-r tensor (then every prefix has full rank).
Remaining (component, direction, side) items:
 455 d6: 0 (all flat) | 455 d7: 25 | 455 d8: 274 (H 31, V 243) | 455 d9: H 113, V all 5241 (VN d9 never computed)
 555 d6: 0 | 555 d7: 0 | 555 d8: 32 (+ 6 with missing VN)
Queues (stages.txt order): saturated full stack first (stack rank = min(rows, cols) on both tensors), cheapest first.

## Results (final, 2026-12-23 19:35Z; ~11 h, 2 workers)
NO SEPARATION. 662 k-profiles (515 V, 147 H) on 604 (component, queue) entries; for every one the profile at
r_low equals the profile at r_high for ALL k = 1..g (summary.txt; per-profile lines in logs/*.log).
Coverage (python3 coverage.py; items = components after pruning, each with its list of directions/sides):
| queue | done |
|---|---|
| 455 d6, 555 d6, 555 d7 | nothing to do (all g>=3 items pruned: gN = stack, or full stacked rank) |
| 455 d7 sat / rest | 4/4, 18/18 |
| 455 d8 sat / rest | 57/57, 167/190 (remaining 23 = most expensive, log estimate > 1200 s) |
| 455 d9 H (sat / rest) | 73/73, 40/40 (4 single directions skipped by MAXELEM 6e7, below) |
| 455 d9 V (VN from v455a/b/c logs, pruned) | sat 63/92, rest 161/272 (queue grows with v455* progress) |
| 555 d8 sat / rest | 5/5, 16/16; 2 with missing VN (q_555_d8_rest_Vmiss) not run |
Skipped by MAXELEM (H2 of 455 d9): ((4,2,2,1),(5,3,1),(3,2,2,1,1)), ((4,3,1,1),(6,2,1),(3,2,2,1,1)),
((3,3,2,1),(5,3,1),(4,2,1,1,1)), ((4,2,2,1),(6,2,1),(4,2,1,1,1)) (rerun with MAXELEM=1e8 in a new stage).
Shape of the profiles: mostly rank_k = min(k rank_1, rank_g); 122 profiles have a non-trivial shape (e.g. 455 d8
((3,2,2,1),(6,1,1),(3,2,2,1)) V2 945,1720,1915,1915; 455 d9 ((3,2,2,2),(5,1,1,1,1),(4,3,1,1)) H3 280,455,630,720)
but always identical on the rank-8 and rank-9 (rank-9 / rank-10) tensors: the deficiencies are structural.
No near-miss: there is no k with a_k < b_k anywhere.

## Restart
  cd separator_search/partial && bash launch.sh       (drops claims without a result line, starts 2 workers run2.sh)
Live logs/claims in /home/user/partial_run (outside git: an autostash during git pull replaced tracked live logs at
08:43 and ~1 h of output went to unlinked files; those components were recomputed). sync.sh copies them to logs/,
writes summary.txt, commits and pushes. Stages: stages.txt (first pass), then stages2.txt = cost chunks
<queue>.c1..c4 (log-based estimate <300 s, <1200, <3600, more), cheap chunks of all queues before expensive ones.
d9 V queues (q_455_d9_*_V9) are regenerated from the v455a/b/c VN logs (python3 parse_logs.py; python3 make_queues.py).
