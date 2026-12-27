# c455d9: combined flattenings of DEFICIENT 455 degree-9 components (rank 8 vs 9)

Wave 5 worker. Status: RUNNING (started 2026-12-27 08:30Z).

## Scope
- Inputs: all d=9 455 sweep lines (isotypic_flattenings/hwv455_d9_*.log, gN/HN) and V-stack lines
  (separator_search/v455a,b,c/logs): 20235 lines on 3339 components (span<g lines dropped). Rank pairs 8/9 all equal.
- Deficient = rank(r=9) < min(rows, cols) of that flattening: 992 lines.
- Direction 2 (source C) mapped to direction 1 (source B) by the B<->C symmetry: (a,b,c) dir 2 == (a,c,b) dir 1.
- Family B (shared target (mu,nu), sum over sources lam, Kronecker spaces on the source side, levels 1 and g):
  group = all sources whose gN or VN line at that target is deficient; 140 groups with >= 2 sources, 15 already
  covered by the earlier d=9 combined runs (pattern:2/3 lattices exhaustively done, /mnt/project-files/deg9_combined/jobs),
  125 new. Exhaustive over all subsets (--exhaust 14) and both levels.
- Family A (shared source lam, sum over targets, Kronecker spaces on the target side): group = targets whose gN or HN line
  for that source is deficient; 23 groups. Exhaustive if <= 14 members, else 500 random + pairs/triples + 4 greedy runs.
- Code: comb_search.py / combflat.py of branch claude/project-thread-xi7m9v (low-memory) plus one option
  `--restrict-targets 1` (Context keeps only the --only-mn targets, so family A runs on a chosen target set);
  copies in code/. Group building: code/parse.py, groups.py, covered.py, newgroups.py, mkjobs.py -> code/jobs1.txt.

## Calibration (reproduced, p = 524287, seed 5)
- 444 d=6 family B target (321|222), sources {51,42,411}: 316/320 (logs/calib444.log)
- 445 d=8 dir 2 source 62 target (332|3221): 663/675 (logs/calib445.log)

## Results
(filled in as the jobs finish)

## Restart
git worktree add --detach /home/user/comb origin/claude/project-thread-xi7m9v; copy code/combflat.py and code/comb_search.py
into /home/user/comb/isotypic_flattenings/combined/; mkdir -p /home/user/work/logs; copy code/* to /home/user/work;
cd /home/user/work && setsid nohup ./runner.sh jobs1.txt 4 &   (jobs whose log ends with 'FOUND (printed lines)' are skipped;
copy logs/ back to /home/user/work/logs first)
