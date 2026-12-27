# c455d11: combined deficient isotypic flattenings, 455 (C^4 x C^5 x C^5), rank 8 vs 9, degree d = 11

Wave 5 worker (prompt ../prompts/c455d11.md). Started 2026-12-27 08:13 UTC.

## Method
* `defi.py` collects from the w455d11a / w455d11b logs every flattening whose rank on the random rank-9 tensor is below
  its bound (min of source / target dims): 418 deficient lines (`deficient.tsv`: dir, mode, lam, g, dims, r8, r9, bound,
  table cost, sweep secs). All of them have r8 = r9.
* Groups: family B = same direction, same target (the two other partitions), several sources (86 groups with >= 2
  members incl. family A); family A = same direction, same source, several targets. `jobs.txt` (cheapest first, columns
  fam dir shared members cost-proxy est-GB), `jobs_D.txt` = family D (shared target, Kronecker spaces on the target
  side through one shared Y = C^{max g}: combines the H-stacks of different sources).
* combflat.py (branch claude/project-thread-xi7m9v) is unusable here: its fillings for these d = 11 blocks need
  1e12..6e13 flops each (5222|32222 group). `combo.py` = new evaluator built from sweep_fast.py's scheme (hwv_fast
  networks, independent fillings by probe, cheapest path, block splitting above MEMCAP) with SHARED sample points: one
  set of K target pairs for all blocks of a family-B/D group, one set of N1 source points for a family-A group, sample
  sizes above the rank bounds (+8), each block compressed by a random matrix to bound + 8 vectors; a subset's rank is the
  rank of the stacked compressed blocks. Levels: g (generic functional), V (full multiplicity space, source side, B),
  H (full, target side, A), Y (shared C^aux, D). Subsets: singles, all, all-but-one, pairs, triples, random, greedy.

## Calibration (combo.py, seed 5, p = 524287)
* 444 d=6 family B target (321|222), sources {51, 42, 411}: all 316/320 SEPARATES (README value).
* 445 d=8 family B dir 2 target (332|3221), source 62: g 663/675, V 663/675 SEPARATES.
* 555 d=5 family A source 32, targets (11111|221) + (221|11111): 105/150 (r 7|8; README value).
* C^3 d=4 family D (= B, all g = 1) target (211|211): {22, 31} 6/9 (README value).

## Run
`RUN=/home/user/run setsid nohup bash separator_search/c455d11/runner.sh 4 2.5 [jobs file] > /home/user/run/runner.out 2>&1 &`
(4 workers, skips jobs whose estimated block storage > 2.5 GB, MAXFLOPS 1e12 per flattening, 3 h per job; resumes by
skipping groups whose log has a GROUP line). Status `st.sh`. Logs in logs/ (copied from /home/user/run/logs).

## Progress
