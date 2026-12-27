# c555d9: combine DEFICIENT 555 d=9 isotypic components (rank 9 vs 10) -- wave 5

Status: RUNNING (started 2026-12-27 08:13Z). No separator so far: every combined flattening has equal rank on the random
rank-9 and rank-10 tensors (seed 5, p = 524287).

## Method
- Deficient lines: `parse_def.py` over all 555 d=9 sweep logs (s555a, s555b, isotypic_flattenings/hwv5_d9_*): 1415 components,
  7324 flattenings, 514 deficient (rank on r=10 below min(rows, cols)), none separating. `planA.txt` (per source), `planB.txt` (per target).
- Family A (fixed source lam, sum of the column spaces of several targets (mu,nu), Kronecker spaces at level 1 and g) and family B
  (fixed target, sum of row spaces of several sources), same Context/LatticeFamily/tensors as combined/combflat.py
  (branch claude/project-thread-xi7m9v).
- New driver `kcs.py`: dim(sum V_s) = ncols - dim(cap Ann V_s). Deficient members have small annihilators, so a subset costs a few
  small products; depth-first walk over ALL subsets (levels 1 and g, one level per member), pruning (a) branches saturated on both
  ranks, (b) members already inside the current sum on both ranks (the branch repeats the one without them). So "complete" in a
  summary line = every subset was covered. Family A uses kcap = n1 (target samples K = min(n23, n1)+8, exact by Context.exact).
- Calibration: 444 d=6 family B (321|222) sources {51,42,411}: 196/316/320 (comb_search and kcs.py); 445 d=8 single 62 (332|3221) 663/675.

## Results (summary lines `famA ...` / `famB ...` in logs/)
| lattice | members | result |
|---|---|---|
| A: 9, 6111, 441, 522, 432, 4311, 5211, 51111 (deficient targets, both orientations) | 2-20 | complete, maxgap 0 (all deficient targets of 6111 span the same 360 of 560; of 9: 665 of 715) |
| A2: 711 (deficient + all target-capped g*n23<n1 targets) | 56 (76 items) | complete, 12145 subsets, maxgap 0 |
| B: 32211|32211, 33111|32211, 3321|22221, 42111|22221, 51111|22221, 6111|22221, 5211|3222, 51111|3222, 42111|333, 432|22221, 441|32211, 51111|432 | 2-8 | complete, maxgap 0 |
| running: A2 621, 531, 81; B 51111|51111; queued: B near-capped targets, B2 (31 small targets n23<=8000 with every non-saturating source incl. lam_1<=5), A2 54, 72, 63 | | |

`dropped_B.txt`: 30 family-B groups with n23 > 4 x (sum of single ranks) skipped (two or three row spaces far from filling the target:
the done ones, e.g. 63+54 in 441|32211, are direct sums 2200+1370 = 3570 on both ranks).

## Restart
    git worktree add --detach /home/user/xi origin/claude/project-thread-xi7m9v; pip install numpy sympy opt_einsum
    mkdir -p /home/user/c555d9 /home/user/work/logs; cp separator_search/c555d9/* /home/user/c555d9/; cp separator_search/c555d9/logs/* /home/user/work/logs/
    cd /home/user/work && setsid nohup python3 /home/user/c555d9/runner.py 4 /home/user/c555d9/jobs_k.txt > runner.out 2>&1 &
    # finished jobs (log has 'FOUND (printed lines)') are skipped; delete unfinished part logs first. Keep the session busy with
    # foreground waits (/home/user/c555d9/w.sh 570).
