# c455d9: combined flattenings of DEFICIENT 455 degree-9 components (rank 8 vs 9)

Wave 5 worker. Status: FINISHED 2026-12-27 ~20:00Z (12 h window), NO SEPARATOR.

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

## Results (all exact mod p = 524287, seed 5, ranks 8/9)
NO SEPARATOR, NO NEAR-MISS: in every lattice every tested subset has equal rank on rank 8 and rank 9 (maxdrop 0
everywhere, 0 '*** SEPARATES' lines).

Phase 1 (deficient groups, code/jobs1.txt): 92 of 148 groups finished (76 family B, 16 family A), 36354 subsets.
- Pattern: the deficient blocks at one target have NESTED or EQUAL row spaces, or their sum hits a structural cap
  that is the same on rank 8 and 9. Examples (singles -> all, at r=8 = r=9):
  dir 0 (51111|22221): 6111 1, 531 85, 522 85, 5211 48 -> all 85;  dir 1 (3222|42111): nine sources 70..375 -> all 375;
  dir 1 (3222|51111): nine sources -> all 220 (< 280); dir 1 (6111|22221): seven sources -> 275 (< 280);
  dir 0 (42111|22221): seven sources up to 519 -> all 519 (< 525). Family A: dir 0 source 6111, 11 targets all 52/56 -> sum 52
  (one common 4-dim kernel in S^{6111}A^*). Other groups simply fill the target or the source.
- Not finished: 4 running when stopped (dir0 32211|32211 13 sources, dir1 3222|5211, 4221|51111, 4311|33111),
  29 more of size <= 10000 and the 23 largest (compressed size > 10000, code/defer.txt, ~1-3 h each).
  List: code/notdone_jobs1.txt.

Phase 2 (code/jobs2.txt): family B over ALL sources (lam_1 <= 5 included; the Nov runs combined only lam_1 >= 6)
for the 220 targets with compressed size <= 6000 and >= 3 sources, exhaustive up to 14 non-saturated members,
otherwise all / all:1 / all-but-one / pairs / triples / 300 random / 3 greedy. 86 of 220 finished, 109712 subsets,
nothing. Not finished: code/notdone_jobs2.txt (134 targets, larger ones).

Fix made to comb_search.py: with --exhaust, lattices whose saturated members were pruned still passed the full
member list to enumerate() and crashed when it had > 14 members; now the pruned list is used (code/comb_search.py).

## What remains
- 56 phase-1 groups (largest ones; several core-hours each) and 134 phase-2 targets.
- Given the pattern (deficiencies are structural, shared by all blocks at a target, equal on r=8, 9), finishing them
  is unlikely to change the picture; a separator would need blocks whose kernels are tied to the rank of T.

## Restart
git worktree add --detach /home/user/comb origin/claude/project-thread-xi7m9v; copy code/combflat.py and code/comb_search.py
into /home/user/comb/isotypic_flattenings/combined/; mkdir -p /home/user/work/logs; copy code/* to /home/user/work;
cd /home/user/work && setsid nohup ./runner.sh jobs1.txt 4 &   (jobs whose log ends with 'FOUND (printed lines)' are skipped;
copy logs/ back to /home/user/work/logs first)
Phase 2: ./runner.sh jobs2.txt 4; deferred: NODEFER=1 ./runner.sh jobs3.txt 2. Runner uses locks/<name> dirs (rm -rf locks after a restart).
