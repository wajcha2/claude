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

## FINAL (2026-12-27 19:47 UTC, end of the 12 h window)
**No separator.** In every combined flattening tested, the rank at the random rank-8 tensor equals the rank at the random
rank-9 tensor (summ.py: 0 SEPARATES lines; no near-miss, the largest r9 - r8 difference anywhere is 0).

| family | meaning | groups done |
|---|---|---|
| B | shared target, several sources, generic functional and full V-stack per source | 45 |
| A | shared source, several targets, generic and full H-stack per target | 32 |
| D | shared target, H-stacks of several sources through one shared Y = C^max g | 40 |
| C | shared source, V-stacks of several targets through one shared X = C^max g | 6 |
| total | of 187 queued groups (116 A/B incl. split big-source chunks, 62 D, 9 C) | 123 |

Per group: singles, all, all-but-one, all pairs, triples, random mixtures of levels and greedy growth (20 min budget).
Structure: in 80 of 114 groups the sum of all blocks stays below the available target (B/D) or source (A/C) dimension,
and the combined rank is the same structural number at r = 8 and r = 9 (e.g. B dir1 (542|32222): 3 sources, singles
560..630, all 630 of 1800; B dir1 (6221|32222): 5 sources, all 350 of 600; A dir1 source 722: 8 targets, all 1700 of
3850). Several groups have identical images for all their members (B dir1 (7211|32222): 443 and 632 both 700, sum 700).
So the deficient blocks of one target (source) have images in one common structural subspace, which does not shrink
on sigma_8: combining them adds no rank-sensitive information.

Not finished: 52 groups never started and 12 started but not finished (OOM kill in the subset tests of very large
C/D groups, the 3 h job limit, or the end of the window), plus 3 groups whose members all need > 1e12 flops per
flattening in combo's sample sizes (B dir1 (5321|33311), (6221|33221), A dir1 74 (6221|*) chunk). The unfinished ones
are the most expensive (source dimension 3360..6600, 2..10 members); `summary.txt` (= `python3 summ.py`) lists them.
A memory fix for large subset tests (random compression of the stack, stackrank in combo.py) went in at 16:15;
groups started earlier with huge spaces may still run out of memory with 4 workers: run them with 2 workers.

Restart (resumes: groups with a GROUP line in $RUN/logs are skipped; copy logs/*.log there first on a new container):
`cd <repo> && RUN=/home/user/run setsid nohup bash separator_search/c455d11/runner.sh 2 9 separator_search/c455d11/jobs_all.txt > /home/user/run/runner.out 2>&1 &`
(same for jobs_C.txt; MAXFLOPS=1e13 for the skipped groups; remove the claims dir of unfinished groups first).
