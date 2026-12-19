# Combined isotypic flattenings at degree 9 (4x5x5 rank 8 vs 9, 5x5x5 rank 9 vs 10)

Session https://claude.ai/code/session_019u9z1y8ZKPYSUqwLbW8dbV, branch `claude/charming-heisenberg-f66sy8`, started 2026-10-22.
This continues the combined-flattening search of the 455/555 agent (branch `claude/tender-ride-7mz2gl`, `combined/`, degrees
5..7, no separation) one degree beyond the degree-8 runs of the project thread (branch `claude/project-thread-uj02nh`).
Kronecker-subspace projections (branch `claude/zealous-mendel-i9qpdu`, `kronproj/`) are not repeated here.

Code: `../combined/` copied unchanged from `claude/tender-ride-7mz2gl` at 4c2baa0 (combflat.py, comb_search.py, comb_jobs.py,
test_comb.py, brute.py; see `../combined/README.md` for the construction and its validation).  Additions to
`comb_search.py`: `--allsub M` (below), transposed pairs {(μ,ν), (ν,μ)} as named groups of family A, and members whose
level-1 subspace alone already has the lattice's maximal dimension on the lowest rank are dropped from the subsets (every sum
containing one is saturated on every rank; at d=9 every target of the source (7,1,1) has rank n1 = 280 on rank 8).  Check:
C^5 d=5 family A, source (3,2): 25 of 27 members dropped, the known hit [1^5,221 + 221,1^5] 105/150 still found (19 s).  `combflat.LatticeFamily.dims`: once a
sum is saturated (rankcap) on a lower rank, the higher ranks are not computed (dims are nondecreasing in r and <= rankcap);
`test_comb.py quick` 0 failures (`logs/test_quick_dims_earlyexit.log`).  Here: `d9_jobs.py` (the same
resumable runner, logs in `logs/jobs/`, cache in `live/cache/`), `jobs_d9.txt` (job list), `memlog.sh` (memory log).

## Changes to the shared library

**Fast low-memory `combflat.py`** (2026-10-23 18:00 UTC, from branch `claude/project-thread-ttahoa`, commit e3b58d6: filling
pool + DP contraction paths, blocked rref, thin lattices with reused contraction blocks; see `../combined/SWITCH.md`,
`GUIDE.md`, `GUIDE_MEMORY.md`), with this thread's two edits ported onto it (`dims` early exit at `rankcap`,
`enumerate(members=)`).  The disk cache stays valid (bit-identical flattenings).  Checks: `test_comb.py quick` 0 failures
(`logs/test_quick_fastcombflat.log`); C^5 d=5 family A 105/150; C^4 d=6 family B 196/316/320 and 392/512/516; d=9
lattices re-run with the job arguments and compared with the logs: 455 dir 0 54|54 (aux 1, 2), 455 dir 1 3321|33111
(3 members, 17 subsets), 5x5x5 42111|22221: summary lines identical; peak memory 125-160 MB per process (old workers
1-5 GB).  Family-B workers restarted at 18:03 UTC; the family-A worker after its (7,2) lattice.

`isoflat.MODRANK_BLOCK` = 32 instead of 256 (2026-10-23, suggested by the user): same ranks (200 small / degenerate matrices
against `modrank_ref`, block 32 = block 256 on full and rank-deficient matrices of size 576..3000), 4x faster at n = 576..1100
(the family-A lattices), 2x at n = 2500..3000; `test_comb.py quick` 0 failures (`logs/test_quick_modrank32.log`).  Family-B
workers restarted at 16:15 UTC; the family-A worker after its (8,1) aux-2 lattice.

Memory (2026-10-23): family A kept the flattenings of all targets of a source in memory during the whole search (3.9 GB for
(7,2)) besides the compressed matrices (~5 GB at aux 2); `comb_search.py` now frees the flattenings once a lattice is built
(the next lattice reloads them from the disk cache) and the matrices of dropped saturated members.  Fixed with it: the
`--exhaust` walk (`LatticeFamily.enumerate(members=...)`) now runs over the kept members only (before, a lattice that the
saturation drop brought below the --exhaust limit raised ValueError).  Checks: `test_comb.py quick` 0 failures
(`logs/test_quick_memfix.log`); C^5 d=5 family A source 32 with --exhaust 3 finds 105/150 (25 of 27 dropped); C^4 d=6
family B target (321, 222) with --exhaust 14 finds [411 + 42 + 51] 316/320.

### `hwv_fast.minors_of_points`

At degree 9 the targets need up to K = 4716 sample points, and computing the minors of the sample points took 2 minutes per
target (`hwv.col_dets` builds all n^l ordered row tuples over all l! permutations; profiled on ((7,1,1),(4,3,1,1),(4,3,1,1))).
For the 304 targets of 4x5x5 dir 0 that was about as much as the flattening evaluations themselves.  `minors_of_points` now
evaluates only the C(n, l) row subsets (Leibniz expansion, int64 exact); the old function is kept as `minors_of_points_ref`.
Output identical on n = 2..5, all l, random and degenerate points (`np.array_equal`), 0.04 s instead of 61 s for 4716 points
of 5x5.  `combined/test_comb.py quick` rerun with it: `logs/test_quick_fastminors.log`.

**Memory budget in the runner** (2026-11-02 22:28 UTC).  The container's memory cgroup limit is 14.3 GB.  The 74th lattice
of d9_455_dir1_B_big (target ((6,2,1),(6,2,1)) of C^4 (x) C^5, compressed size 19588) needs more than 6.3 GB for its
thin lattice matrices; next to the three other workers (about 8-9 GB) it was OOM-killed five times between 20:54 and
22:23 (parts 8-12), and one of those OOM events killed the 5x5x5 worker (d9_555_B_big) in the middle of a lattice.  `d9_jobs.py` now takes
memory hints (`name @GB | args`, expected peak) and launches a job only when the sum over running jobs of max(hint,
current RSS) plus its hint fits in 13.5 GB (a blocked job lets only jobs with hint <= 2 GB pass it; a job of the runner
killed by SIGKILL gets its hint raised to 1.25 x its peak RSS, `logs/jobs/memhints.json`).  d9_455_dir1_B_big (@8, 5 of
78 lattices left) waits until the other large jobs leave room; nothing of it is lost (flattenings cached, `--resume`).
After the container restart of 2026-11-03 00:40 the queue order is: d9_455_dir1_B_big next to the small λ1 >= 5 jobs and
d9_455_dir1_B_p3 (4 workers, 12.5 of 13.5 GB reserved); d9_555_B_big and d9_455_dir0_B_p3_big after them.
At 02:38 UTC d9_455_dir1_B_p3 (hint 1.5 GB) had grown to 4 GB next to d9_455_dir1_B_big (7.6 GB): 13.4 GB used of 14.3,
and the OOM killer would have chosen the largest process, i.e. the 8 GB job in the middle of its lattice.  The runner now
raises each job's `oom_score_adj` to (largest hint - its hint) / 14.34 GB x 1000 (it cannot be lowered in this container),
so an OOM kill hits the job furthest above its own hint (here d9_455_dir1_B_p3: oom_score 1124 against 979).
It did at 05:52 UTC: d9_455_dir1_B_p3 (3.5 GB, hint 1.5) was killed, d9_455_dir1_B_big (8.6 GB) kept its lattice.  Its hint is
now 4.5 GB, so it waits until the large job is done (lattice 129 is redone from the cached flattenings).
The container stopped at about 08:00 UTC on 2026-11-03 and was started again on 2026-11-08 13:50 (no work in between); the
runner was restarted with d9_455_dir1_B_p3 after the small jobs (4 workers: the 8 GB job and three small ones).
2026-11-08 18:28 UTC: d9_455_dir1_B_big was OOM-killed at 9.9 GB on its lattice 76 (hint 8; the job furthest above its hint);
the runner raised its hint to 12.1 GB (`logs/jobs/memhints.json`), and the job (3 lattices left) now runs last, alone.
2026-11-09 14:53 UTC: d9_555_B_big (hint 5) was OOM-killed at 6.3 GB on its lattice 94 (the job furthest above its hint);
learned hint 7.64 GB, it waits for memory (13 lattices left); d9_555_B_p5_mid fills the core.
2026-11-09 19:36 UTC: d9_455_dir1_A1 finished (family A of the C^5 source, (7,1,1), (8,1), (7,2): no separation, peak about
3 GB).  d9_555_B_big's learned hint set to 7.4 GB (killed at 6.3 GB) so that it fits next to the three small jobs.
2026-11-10 01:22 UTC: container restart (up 1 day 11 h); runner and memlog restarted at 01:24, the same four jobs resumed from
their logs (13.4 of 13.5 GB reserved).
2026-11-10 08:37 UTC: d9_555_B_p5_mid2 (hint 2) OOM-killed at 3.3 GB (the job furthest above its hint; d9_555_B_big at 6.6 GB
kept its lattice); learned hint 4.5 GB, it waits.  The lam_1 >= 4 passes on sizes 3000..4000 reach 3-4 GB, so no further filler
is queued next to d9_555_B_big (3 workers until it finishes).
2026-11-10 11:26 UTC: d9_555_B_big at 8.9 GB (hint 7.4) with 13.4 of 14.3 GB used; d9_455_dir1_B_p5_mid2 (2.9 GB, 3 lattices in
9 h) stopped and its hint raised to 4 GB, so the large job (7 lattices left) is not the next OOM victim; 2 workers for now.
2026-11-10 12:48 UTC: d9_555_B_big OOM-killed at 10.1 GB on its lattice 100 (after d9_455_dir1_B_p5_mid2 was relaunched next to
it); learned hint 12.0 GB: its last lattices (the largest 5x5x5 targets) need > 10 GB, so it runs at the end, alone, like
d9_455_dir1_B_big.  d9_555_A1 (family A of the C^5 source for 5x5x5) moved ahead of the small passes and started at 12:51
(the two lam_1 >= 4 passes on sizes 3000..4000 stopped, they resume later): exclusions from 297 of 304 targets of the 5x5x5 B
logs, e.g. (7,1,1): 206 of 269 members left out, 63 kept.
2026-11-10 15:45 UTC: disk at 9.8 GB free; the flattening caches of the finished first dir-0 jobs (sources lam_1 >= 7, aux 1 and
aux 2: 9.1 GB, used by no queued job) deleted, 19 GB free.
2026-11-11 01:46 UTC: container restart; runner and memlog restarted at 01:48 with the same three jobs (d9_555_A1 resumes at
source (8,1), (7,1,1) being done; d9_455_dir0_B_p5_mid5/_mid6); the two stopped lam_1 >= 4 passes on sizes 3000..4000 moved
after them in the queue.
The container stopped at about 23:03 UTC on 2026-11-11 (d9_555_A1 had built all 97 members of source (7,2) and had just
started its ~5000 subset tests) and was started again on 2026-11-17 20:07; runner and memlog restarted at 20:07 with the same
three jobs.  d9_555_A1 runs without a flattening cache, so it rebuilds the (7,2) members (~7 h) before the subset tests.
2026-11-17 23:52 UTC: container restart (up 3 h 45 min; 21 of the 97 (7,2) members rebuilt, lost again); runner and memlog
restarted at 23:52.
**Per-member checkpoints for the single-pass build** (2026-11-17): with `--single-pass`, `LatticeFamily._build_single` now
saves each member's single dims and (if kept) its thin matrices to `<cache>/<tag>/ckpt_single/<kind>_<hash>.npz` (written
via a temporary file and `os.replace`), and a relaunch loads the members found there instead of rebuilding them; `--no-ckpt`
turns it off.  The file name hashes everything a member's output depends on (Context tag, format, d, seed, dir, ranks, p,
EXTRA, the lattice's kind/key/aux/tag/size/ncols/skip_saturated/rankcap, the member and its levels).  Validated on
`comb_search.py 3 6 4,5 --fam A --aux 1 --single-pass` (rank 4 vs 5, 8 separating singles, 31 hits containing one): the
output with checkpoints written, with all 159 loaded (1 s instead of 44 s) and with every second one deleted is line for
line that of `--no-ckpt` (timings aside).  d9_555_A1 was restarted on it at 23:57 (part 5); expected disk use ~5 GB (the
thin matrices of the 90 kept (7,2) members, float32), to be deleted once the job is done.
2026-11-18 00:50 UTC: container restart (up 58 min); runner and memlog restarted at 00:51; d9_555_A1 (part 6) reloads the 9
(7,2) member checkpoints written since 23:57 (all 9 loaded within a minute, then the build went on).
2026-11-18 05:03 UTC: container restart (up 4 h 12 min); runner and memlog restarted at 05:04; d9_555_A1 (part 7) reloads
58 member checkpoints (2.4 GB).
2026-11-18 09:00 UTC: all 97 (7,2) members built (3.8 GB of checkpoints), 7 saturated, the subset tests on 90 members
started.  **Subset dims checkpoint**: with checkpoints on, `LatticeFamily.dims()` now also saves the lattice's computed
subset dims (`_dims`) to `ckpt_single/dims_<kind>_<hash>.pkl` at most every `DIMS_SAVE` seconds (default 300; temporary
file + `os.replace`), and `_build_single` preloads it, so a relaunch resumes the subset tests (they ask for the same
subsets in the same order: named groups and pairs, then triples and random subsets from the lattice's seeded generator;
every dim is exact or seeded by its subset).  Validated on the 3x3x3 d=6 case above: `DIMS_SAVE=0` fresh and reloaded runs,
and a run with half of every dims file dropped, give line for line the `--no-ckpt` output.  d9_555_A1 restarted on it at
09:02 (part 8: reloads the 97 member checkpoints, then the subset tests from the start).
2026-11-18 14:58 UTC: d9_455_dir0_B_p5_mid5 done (no separation).  d9_555_A1's memory hint lowered from 9 to 6 GB (its build is
over; RSS ~4.1 GB in the subset tests, the big sums done first) so that d9_455_dir1_B_p5_mid2 (@4) fits the 13.5 GB budget
next to it and d9_455_dir0_B_p5_mid6; started 14:59.
2026-11-19 01:15 UTC: container restart (up 19 h 26 min; d9_555_A1 in the (7,2) triples, ~4000 pairs done); runner and memlog
restarted at 01:16; d9_555_A1 (part 9) reloads the member checkpoints and the saved subset dims (97 members and 4594 subset
dims loaded within minutes, the triples went on).
2026-11-19 04:38 UTC: d9_555_A1 done (source (7,2): 5481 subsets, no separation); ckpt_single (3.8 GB) deleted; the runner
started d9_555_B_p5_mid2 in its place.  04:47: d9_455_dir0_B_p4_mid's hint lowered from 3 to 2 GB (dir 0, sources lam_1 >= 5
(10), size 3000..6000: smaller than the lam_1 >= 4 bands of the same sizes, which ran at @2), so it fills the fourth core
next to the three jobs (12.8 of 13.5 GB reserved).
2026-11-19 06:36 UTC: d9_455_dir0_B_p5_mid6 done (no separation).  d9_455_dir0_B_p3_big's hint lowered from 4.5 to 3 GB (dir 0,
sources lam_1 >= 6 (6), at most 6 members per target against 14 in the lam_1 >= 4 band of size 8000..11000, which stayed
below ~3 GB) so that it fits next to the three running jobs (13.5 of 13.5 GB reserved, ~5.3 GB used); started 06:38, resumes
after the 8 targets of its first part (2026-11-02).  If it is OOM-killed, the runner learns a larger hint.
2026-11-19 11:40 UTC: cache_gc.py had no entry for d9_455_dir0_B_p4_mid, so the flattenings of its finished targets stayed on
disk (cache src96259e42 at 6.2 GB, 14 GB free); entry added, 5.96 GB freed (20 GB free).
2026-11-19 17:06 UTC: memory at 13.0 of 14.34 GB (d9_455_dir0_B_p3_big at 4.6 GB, above its hint of 3; d9_555_B_p5_mid2 at 3.5
GB).  The OOM killer would likely have picked d9_455_dir0_B_p3_big (largest RSS plus its oom_score_adj) and lost its current
target, so d9_455_dir0_B_p4_mid (1.7 GB, resumes per target) was stopped instead and its hint raised from 2 to 3 GB, so the
runner restarts it only once a job finishes; 11.3 GB used afterwards.  The Monitor now also reports MEMORY HIGH above 13 GB.
2026-11-20 00:55 UTC: container restart (up 23 h 40 min); runner and memlog restarted at 00:56 with the same three jobs
(d9_455_dir0_B_p3_big, d9_455_dir1_B_p5_mid2, d9_555_B_p5_mid2), each resuming after its finished targets.
2026-11-20 05:52 UTC: d9_555_B_p5_mid2 done (no separation); the runner restarted d9_455_dir0_B_p4_mid in its place.
**lam_1 >= 5 passes with --maxsub 3 are subsumed by the lam_1 >= 4 passes**: a family-B lattice's members are its sources, so
the lam_1 >= 5 lattice of a target has a subset of the members of its lam_1 >= 4 lattice, and the dims of a sum do not depend
on the other members (exact ranks), so "every subset of at most 3 members at levels 1 and g" of the former is part of the
latter.  The band filter uses the compressed size min(K - 8, capB) + 8, which grows with the sources, so the check is that
every target of the lam_1 >= 5 band lies in a finished lam_1 >= 4 band: for d9_455_dir0_B_p4_mid's 117 targets (lam_1 >= 5 size
3000..6000) the lam_1 >= 4 sizes are at most 8252, inside d9_455_dir0_B_p5_mid2..mid5 (all 71 targets it had finished were
in their logs).  So d9_455_dir0_B_p4_mid was stopped at 05:55 and taken out of the queue (its cache, 145 MB, deleted).  In its
place the next lam_1 >= 4 bands: d9_455_dir0_B_p5_mid7 (dir 0, size 11000..15000, 42 targets; started 05:56),
d9_555_B_p5_mid3 and d9_455_dir1_B_p5_mid3 (size 4000..5000, 16 and 11 targets), ahead of the two big lam_1 >= 7 jobs.
Target counts per band (lam_1 >= 4): dir 0 510 targets, 77 above 15000 (largest 35124); dir 1 403, 217 above 15000;
5x5x5 514, 322 above 15000.  The dir-0 lam_1 >= 6 targets end at 14340, so d9_455_dir0_B_p3_big completes lam_1 >= 6.
2026-11-20 06:13 UTC: container restart (up 5 h 17 min); runner and memlog restarted at 06:13 with the same three jobs
(d9_455_dir0_B_p3_big, d9_455_dir0_B_p5_mid7, d9_455_dir1_B_p5_mid2).
2026-11-20 06:50 UTC: container restart again (up 37 min); runner and memlog restarted at 06:51.
**Checkpoints for the two-pass (family B) lattices** (2026-11-20).  The family-B jobs resume only per target, and a target
takes 1.5 h (d9_455_dir0_B_p3_big, size ~10000) to 18 h (d9_455_dir1_B_p5_mid2, 5211|32211, size 3788) -- with restarts
every few hours the long targets kept starting over.  Now, unless `--no-ckpt`, comb_search.py keeps in
`<cache>/<tag>/ckpt_lattice/`: (1) `build_<kind>_<hash>.pkl`, the built lattice (ncols, kept members, single dims, all thin
matrices; `LatticeFamily._build_file`, written once after the two-pass build, loaded instead of rebuilding); (2)
`enum_<kind>_<hash>_<h>.pkl`, the progress of the exhaustive enumeration: after each complete top-level branch of the
depth-first walk (the subsets whose first member is the j-th; `LatticeFamily.enumerate(skip=, on_branch=)`) the done
branches, the number of tests since the enumeration began, the best drop, the named dims and the lattice's hit bookkeeping
(NHITS, SEEN), so a relaunch skips those branches and prints the same summary line; (3) the subset-dims file of the
dims() path (`--allsub`, sampled subsets), now also for two-pass lattices.  All three are removed once the lattice's summary
line is printed (`LatticeFamily.ckpt_cleanup`).  Validated on `comb_search.py 3 6 4,5 --fam B --exhaust 14 --maxsub 3`
(49 targets, 41 new combined hits): with checkpoints, and killed after 3 then 5, 1 then 2, and 4 then 9 top-level branches
(test hook `COMB_TEST_ABORT_AFTER`) and resumed with --resume, the famB lines are those of `--no-ckpt` (timings aside), and
no checkpoint is left.  (A first version restored only the callback count and missed the direct re-checks of hits in the
done branches: tested=17 instead of 21 on one target; fixed by saving the test count since the enumeration began.)
The three running jobs were restarted on the new code at 07:01 (d9_455_dir0_B_p3_big, d9_455_dir0_B_p5_mid7,
d9_455_dir1_B_p5_mid2; ~10 min of progress each since the 06:51 relaunch).
2026-11-20 23:40 UTC: OOM kill of d9_455_dir0_B_p3_big (6.8 GB anon RSS while building target (4,3,2)|(4,3,2), multiplicity
10, size ~11000; 13.4 GB used in total); the runner learned its hint 7.44 GB, which no longer fits next to both other jobs.  As
it is the closest to done (32 of 44 targets; it completes lam_1 >= 6) d9_455_dir0_B_p5_mid7 was stopped at 23:42 (its
checkpoints keep its progress; it waits in the queue behind d9_455_dir0_B_p3_big), and the runner relaunched
d9_455_dir0_B_p3_big next to d9_455_dir1_B_p5_mid2.
2026-11-21 00:13 UTC: container restart (up 17 h 22 min); runner and memlog restarted at 00:14 with the same two jobs, which
reload their checkpoints (build, enumeration branches, subset dims).
2026-11-21 16:40 UTC: d9_455_dir1_B_p5_mid2 done (no separation; 11 targets, 7728 subsets, 59151 s over 10 parts); the runner
resumed d9_455_dir0_B_p5_mid7 in its place, which reloaded its build checkpoint and 6 of 26 enumeration branches.
2026-11-21 18:35 UTC: second OOM kill of d9_455_dir0_B_p3_big (9.85 GB anon RSS in the enumeration of target 41 of 44,
(5,3,1)|(5,3,1)-type, size 13384, all subsets of 6 members; 13.0 GB used next to d9_455_dir0_B_p5_mid7 at 3.9 GB).  Learned
hint 11.76 GB, so it can only run alone; as the first waiting job it would also hold back the @5 jobs behind it.  As before it
goes first (4 targets left, then lam_1 >= 6 is complete for dir 0): d9_455_dir0_B_p5_mid7 (target 7: build and 1+ enumeration
branches checkpointed) was stopped at 18:38 and the runner relaunched d9_455_dir0_B_p3_big alone (part 9: build checkpoint
and 1 of 12 enumeration branches reloaded).
2026-11-21 ~20:45 UTC: **fresh container** (not just a restart: the untracked `live/` and `logs/jobs/` were gone, and
`opt_einsum` was no longer installed).  Lost: the flattening cache and all checkpoints (d9_455_dir0_B_p3_big: target 41 build
and 2 of 12 enumeration branches; d9_455_dir0_B_p5_mid7: target 7 build), and the learned memory hints.  Restored at 20:51:
`logs/jobs/` from the committed `logs/jobs_snapshot/` of 19:58 (so every finished job and every finished target is still
known; `--resume` skips them), `memhints.json` from the values recorded here (dir1_B_big 12.1, 555_B_big 12.04,
555_B_p5_mid2 4.48, dir0_B_p3_big 11.76), `pip install opt_einsum`; the quick test `comb_search.py 3 6 4,5 --fam B
--exhaust 14 --maxsub 3` again gives 41 new combined hits.  The runner restarted d9_455_dir0_B_p3_big alone (part 10, target
41 from scratch).  `snapshot.sh` now also copies `memhints.json`.
2026-11-21 23:33 UTC: new small job d9_455_dir0_B_p5_all (@1.5) on the core left idle by d9_455_dir0_B_p3_big: the 149
lam_1 >= 4 targets of size <= 2000 of d9_455_dir0_B_p5 again, now with every subset of the members at the levels 1 and g
(`--exhaust 14` without `--maxsub`; supersets of a saturated subset are pruned, so a 5-minute sample did 31 lattices).
`cache_gc.py` got a PROTECT list: while an unfinished job re-tests targets that another job already finished, its cache
directories are left alone (otherwise the flattenings it writes would be deleted as "finished").
2026-11-22 05:05 UTC: d9_455_dir0_B_p5_all done (149 targets, 75816 subsets, 5.6 h, RSS <= 0.5 GB; no separation).  In its
place (05:08) d9_555_B_p5_all (@1.5): the 53 lam_1 >= 4 targets of size <= 2000 of d9_555_B_p5 with every subset (16 sources:
`--exhaust 16`; the four 16-member targets have size < 500), its cache protected in `cache_gc.py` as well.
2026-11-22 09:48 UTC: d9_555_B_p5_all done (53 targets, 9112 subsets, 4.7 h, RSS <= 0.7 GB; no separation).  In its place
(09:49) d9_455_dir1_B_p5_all (@1.5): the 61 lam_1 >= 4 targets of size <= 2000 of d9_455_dir1_B_p5 with every subset
(`--exhaust 16`), cache protected.
2026-11-22 14:28 UTC: d9_455_dir0_B_p3_big done (44 targets, 6036 subsets, no separation): with d9_455_dir0_B_p3 all 426 dir-0
targets of the lam_1 >= 6 sources are done with every subset.  The runner started d9_455_dir0_B_p5_mid7 (resumed at 6 of 42)
and d9_555_B_p5_mid3; d9_455_dir1_B_p5_all keeps running as a third process, reniced to 10 so it only takes spare CPU.
2026-11-22 15:51 UTC: correction: the container has 4 CPUs (`nproc` 4, no cgroup CPU limit), so memory, not cores, is what
limits the runner (4 workers).  While d9_455_dir0_B_p3_big ran alone, 3 cores were idle, not 1.  A 4th job,
d9_455_dir0_B_p5_mid_all (@1.5): the 44 lam_1 >= 4 dir-0 targets of size 2000..3000 with every subset of the members,
next to d9_455_dir0_B_p5_mid7, d9_555_B_p5_mid3 and d9_455_dir1_B_p5_all (back at nice 0); cache protected.
2026-11-23 09:57 UTC: memory peaked at 13.3 GB used (d9_555_B_p5_mid3 at 5.4 GB RSS on its sampled 16-member target 6, hint 5;
d9_455_dir0_B_p5_mid7 at 4.6 GB, hint 4).  d9_455_dir0_B_p5_mid_all (7 of 44; its first target, 32211|32211 with 14 members,
took 9.9 h for 32794 subsets) was stopped and commented out in jobs_d9.txt; it resumes from its checkpoints when re-enabled.
2026-11-23 14:48 UTC: OOM kill of d9_555_B_p5_mid3 (7.8 GB anon RSS while building its target 7, 16 members, size 4733; 6 targets
done, the build of target 7 (~4 h) lost).  The runner learned hint 8.45 GB, too low (it was still building), so jobs_d9.txt now
gives it @10 and its dir-1 twin d9_455_dir1_B_p5_mid3 (same band, 16 sources) @9: both wait until memory allows (in practice
until d9_455_dir0_B_p5_mid7 is done).  d9_455_dir0_B_p5_mid_all re-enabled (resumed at 2 of 28 branches of its target 8).
2026-11-23 15:09 UTC: with a core and ~7 GB free, a 4th job d9_555_B_p5_mid_all (@2): every subset for the 22 lam_1 >= 4
5x5x5 targets of size 2000..3000 (`--exhaust 16`), cache protected.
2026-11-23 16:55 UTC: disk fell ~2 GB/h (26 GB free) because PROTECT kept whole cache directories, including the large
flattenings of d9_455_dir0_B_p5_mid7's finished targets (size ~11900).  `cache_gc.py` PROTECT entries now carry the protecting
job's size band [bmin, bmax]; only finished targets inside an unfinished protecting job's band are kept (sizes come from the
famB summary lines).  First run freed 6.65 GB.
2026-11-23 17:13 UTC: d9_455_dir1_B_p5_all done (61 targets, 125399 subsets, 31.4 h; no separation).  In its place (17:45)
d9_455_dir1_B_p5_mid_all (@2): every subset for the 22 lam_1 >= 4 dir-1 targets of size 2000..3000 (`--exhaust 16`), cache
protected for that band.  (The monitor missed the finish: it fell between two 30-min monitor windows; the monitor now keeps
its last-seen state in logs/jobs/.monitor_seen.)
2026-11-24 00:44 UTC: container restart (up 2 d 4 h; files kept); runner and memlog restarted at 00:45 with the same four jobs,
which reloaded their checkpoints (d9_555_B_p5_mid_all at 15 of 28 branches of its first target).
2026-11-24 13:40 UTC: timing of the every-subset jobs on 15-member targets (one CPU each): the first top-level branch
(2^14 = 16384 subsets at the full level) took 8.2 h (d9_555_B_p5_mid_all target 2, built 02:48, branch saved 10:59) and
7.6 h (d9_455_dir1_B_p5_mid_all target 16, 05:45 -> 13:20), so about 16 h for the full level of one such target.  A
13-member dir-0 target (d9_455_dir0_B_p5_mid_all target 13) did its whole full level (8191 subsets) in 2.9 h.
2026-11-26 16:04 UTC: the container stopped at about 2026-11-25 00:59 (last mem.log line 00:58:44) and came back only at
16:04 on 11-26 (files kept; the session itself was down too, so the 01:12 check-in was delivered at 16:04): about 39 h with
no jobs running.  Progress at the stop: mid7 21 of 42, dir0 mid_all 24 of 44, 555 mid_all 1 of 22 (target 2: full level
done, level 1 branch 0 saved), dir1 mid_all 15 of 22 (target 16: full level done).  Runner and memlog restarted at 16:04
with the same four jobs, which reload their checkpoints.
2026-11-26 23:05 UTC: d9_455_dir0_B_p5_mid_all at 42 of 44.  The waiting jobs (@9..@12) cannot start next to
d9_455_dir0_B_p5_mid7 (hint @4, real RSS up to 9.9 GB since the restart), so `d9_455_dir0_B_p5_mid2_all` (@2) is queued
to take the freed core: every subset for the 51 lam_1 >= 4 dir-0 targets of size 3000..4000 (8..14 members), cache band
protected in `cache_gc.py`.
2026-11-26 23:14 UTC: d9_455_dir0_B_p5_mid_all done (44 targets, 210700 subsets; no separation).  d9_455_dir0_B_p5_mid2_all
started in its place at 23:15.
2026-11-27 00:23 UTC: container restart (files kept); runner and memlog restarted at 00:24.  The every-subset jobs lost the
unsaved first top-level branch of their current target: d9_555_B_p5_mid_all target 3 (15 members, enumerating since 19:10,
~5.2 h) and d9_455_dir1_B_p5_mid_all target 17 (since 22:00, ~2.4 h).  A top-level branch of a 15-member lattice is 2^14
subsets (~8 h at the full level), so finer resume points (`../combined/`): `LatticeFamily.enumerate(done_paths=, on_path=,
every=)` names a branch by the path (j1 < .. < jk) of its first members and reports completed branches, top-level ones
always and deeper ones at most every `every` seconds; `comb_search.py` saves them in the enum checkpoint
(`COMB_CKPT_EVERY`, default 600 s; a completed path replaces the done paths below it; old checkpoints with integer
branches are read as before), and on a resume the subset of a path that is a proper prefix of a done path is not tested
again (it was tested and counted before).  Validated on `comb_search.py 3 6 4,5 --fam B --exhaust 14` (49 targets, up to
7 members, 115 new combined hits) with `COMB_CKPT_EVERY=0`: killed after every 37 saves (34 launches) and after every 13
saves with the saved top-level paths rewritten to the old integer format between launches (129 launches), resumed with
--resume; the famB lines (tested, hits, drops, named dims) equal those of `--no-ckpt`, and no checkpoint is left.  The
four jobs were restarted on the new code at 00:31 (about 7 min of progress each since 00:24).
2026-11-28 12:45 UTC: container restart (files kept); runner and memlog restarted at 12:46.  All four jobs resumed inside
their current branch from the finer checkpoints: d9_455_dir1_B_p5_mid_all target 20 (15 members) at 10499 subsets with 0
of 30 top-level branches complete (+49 deeper paths), which before 11-27 would have meant restarting the ~13 h first
branch; d9_555_B_p5_mid_all target 9 at 7018, d9_455_dir0_B_p5_mid2_all target 12 at 16737, d9_455_dir0_B_p5_mid7
target 31 at 123.  Progress at the restart: mid7 30 of 42, mid2_all 11 of 51, 555 mid_all 8 of 22, dir1 mid_all 19 of 22.
2026-11-28 17:20 UTC: container restart (files kept, last mem.log line 17:19); runner and memlog restarted at 17:20, all
four jobs resumed from their checkpoints (dir1 mid_all target 20 at 16159 subsets, 555 mid_all target 18 (16 members) at
1025, mid2_all target 13 at 1024, mid7 target 32 at 129).  Progress: mid7 31 of 42, mid2_all 12 of 51, 555 mid_all 17 of
22, dir1 mid_all 19 of 22.
2026-11-29 05:20 UTC: BUG in the finer resume points of 11-27 (fixed): a save at a deeper path recorded only that path,
not the branches before it in the depth-first order, which are complete too; with saves every 10 min the recorded paths
are sparse, so a resume re-walked almost everything since the last complete top-level branch.  Nothing was ever skipped
(only re-tested), so every result stands, but the work was redone and the `tested=` counts of the targets resumed at the
11-28 12:45 and 17:20 restarts include the re-walked subsets: d9_455_dir1_B_p5_mid_all target 20 (15 members) had 32357
"tested" with 16613 distinct subsets done (~16000 re-walked, ~11 h), d9_555_B_p5_mid_all targets 9 and 18 (~1000),
d9_455_dir0_B_p5_mid2_all targets 12 and 13 and d9_455_dir0_B_p5_mid7 targets 31 and 32 (a few hundred at most).  The
11-27 validation saved at every completion (`COMB_CKPT_EVERY=0`), which hides the bug; a run with sparse saves
(`COMB_CKPT_EVERY=0.0005`, killed after every 3 saves) reproduced it (tested=380 instead of 375 on 321|321).  Fix
(`comb_search.py` save_branch): a completed path is saved together with its preceding siblings along the path (s <
j_t after each prefix), and paths below a recorded one are dropped.  Checked by a pure-Python model of the walk (every
subset visited exactly once over random save/abort sequences, 1..10 members) and on `comb_search.py 3 6 4,5 --fam B
--exhaust 14`: sparse saves (every 0.5 ms, killed after every 5 saves; 3 runs, ~239 launches each, and one with a
subset trace (`COMB_TEST_TRACE`, test hook)), every 2 ms (after every 11 saves) and every completion (after every 37)
give the famB lines of `--no-ckpt`.  (One run first differed on 411|411 because a stale checkpoint of an aborted run of
the old code was left in the test cache.)  The four jobs were stopped at about 05:18; their checkpoints were completed the
same way (each recorded path implies its preceding branches; dir1 t20 then covered 16613 subsets, 555 t18 19392 of 20391
"tested") and they resumed on the fixed code at about 05:19.
2026-11-30 16:12 UTC: d9_455_dir0_B_p5_mid7 (40 of 42 done, target 41 at ~220 of ~965 subsets) was OOM-killed: its RSS
rose from 6.5 to 8.5 GB in 3 minutes while the three every-subset jobs held 5.2 GB (cgroup 13.9 GB).  The runner learned
hint 9.54 GB (1.25 x its 30-s sampled peak 7.6 GB), below its earlier real peak of 9.9 GB, and kept it waiting (6.3 + 9.5 >
13.5).  Rather than leave it (and a core) waiting ~35 h for the every-subset jobs, `jobs_d9.txt` now gives it @11 and moves
d9_555_B_p5_mid_all and d9_455_dir1_B_p5_mid_all next to it with @3.5 (so they cannot start beside it, but resume before
the @9/@10 jobs when it is done); both were paused by SIGTERM a few seconds after a checkpoint save (dir1 16:20:58, 555
16:22:23; nothing lost), and mid7 restarted at 16:22 next to d9_455_dir0_B_p5_mid2_all (~1 GB) only, resuming target 41 at
224 subsets.  Its last two targets take ~6 h each.
2026-11-30 23:23 UTC: d9_455_dir0_B_p5_mid7 finished (42 targets, no separation; STATUS.md).  At 23:24 the runner restarted
d9_555_B_p5_mid_all and d9_455_dir1_B_p5_mid_all (part9 each) from their checkpoints as planned: 555 target 18 at 88817
"tested" (16 of 32 top-level branches), dir1 target 22 at 15775, exactly where they were paused.  The @9/@10 jobs still
cannot start next to the three every-subset jobs (real RSS ~5.3 GB + ~9-10 GB > 14.3), so a filler for the 4th core,
started 23:26: d9_455_dir0_B_p5_mid3_all (@2), every subset for the 30 lam_1 >= 4 dir-0 targets of size 4000..5000 (9..14
members), with a cache_gc.py PROTECT band 4000..5000.
2026-12-01 02:02 UTC: container restart (files kept, last mem.log line 02:00:48); runner and memlog restarted at 02:02, all
four jobs resumed from their checkpoints (mid2_all target 49 at 281 subsets, mid3_all target 3 at 1440, 555 mid_all target
18 at 98261 "tested", dir1 mid_all target 22 at 19161).
2026-12-01 03:47 UTC: d9_455_dir0_B_p5_mid2_all finished (51 targets of size 3000..4000, every subset, no separation;
STATUS.md): every subset of every lam_1 >= 4 dir-0 target of size <= 4000 is now tested.  Its core took the next band at
03:50: d9_455_dir0_B_p5_mid4_all (@2; every subset for the 24 lam_1 >= 4 dir-0 targets of size 5000..6000, 11..14
members; cache_gc.py PROTECT band 5000..6000).  cache_gc now frees ~6 GB of finished targets (the 3000..4000 band).
2026-12-01 11:43 UTC: d9_555_B_p5_mid_all finished (22 targets of size 2000..3000, every subset, no separation; STATUS.md):
every subset of every lam_1 >= 4 5x5x5 target of size <= 3000 is now tested.  Its core took the next 5x5x5 band at 11:44:
d9_555_B_p5_mid2_all (@2; every subset for the 14 lam_1 >= 4 targets of size 3000..4000, 5..16 members; cache_gc.py
PROTECT band 3000..4000; ~1 week, the two 16-member targets ~1.5 days each).
2026-12-01 21:09 UTC: d9_455_dir1_B_p5_mid_all finished (22 targets of size 2000..3000, every subset, no separation;
STATUS.md): every subset of every lam_1 >= 4 target of size <= 3000 is now tested in all three settings.  Its core went at
21:10 to d9_455_dir1_B_p5_mid2_all (queued at 20:13; @2; every subset for the 11 lam_1 >= 4 dir-1 targets of size
3000..4000, members 5, 5, 9, 10, 13, 14, 15, 16, 16, 16, 16; cache_gc.py PROTECT band 3000..4000; ~1-2 weeks).
2026-12-02 02:10 UTC: container restart (files kept, last mem.log line 02:09:37); runner and memlog restarted.  With nothing
running, the runner takes the queue in order, so the first job to start was d9_555_B_p5_mid3 (@10; maxsub 3, 5x5x5
lam_1 >= 4 targets of size 4000..5000, new targets; 6 of 16 done, resuming at its 16-member target 7, which OOM-killed it
at 7.8 GB on 11-23 next to other jobs), then d9_455_dir0_B_p5_mid3_all (@2, resumed target 11 at 3504 subsets).  The other
three every-subset fillers (d9_455_dir0_B_p5_mid4_all, d9_555_B_p5_mid2_all, d9_455_dir1_B_p5_mid2_all) now wait behind
it (10 + 2 + 2 > 13.5) and resume from their checkpoints later.  Left this way on purpose: the queue order puts the
maxsub-3 band on new targets ahead of the every-subset fillers, and it needs the memory now free (~11 GB) for target 7.
2026-12-02 ~13:20 UTC: d9_555_B_p5_mid3 target 7 (32211|42111, 16 members, size 4733) done this time: 1077 subsets of at
most 3 members (and the named sums), no separation (RSS up to ~5.6 GB in the 30-min samples, 11 h with the 2.3 GB build
checkpoint from 02:38).  7 of 16; target 8 is building.
2026-12-02 ~23:45 UTC: container restart (files kept, last mem.log line 23:45:07); runner and memlog restarted at 23:45.
The runner again took the queue in order and resumed the same two jobs: d9_555_B_p5_mid3 (10 of 16 done, target 11 of
size 4908 from the dims checkpoint of 23:42) and d9_455_dir0_B_p5_mid3_all (12 of 30 done; target 12 51111|6111, 14
members, size 4444, finished ~20:15 with 32785 tested, no separation; target 13 resumed at 4747 subsets from the
checkpoint of 23:36).  The other six jobs still wait behind them.
2026-12-03 ~00:39 UTC: d9_555_B_p5_mid3 target 11 (51111|51111, 16 members, size 4908) had finished before it (1074
tested, no separation; 11 of 16); target 12 was building flattenings.  Container restart again (files kept, last mem.log
line 00:38:46); runner and memlog restarted at 00:39, both jobs resumed (d9_555_B_p5_mid3 part4 at 11 done,
d9_455_dir0_B_p5_mid3_all part5 at 12 done, target 13 from its enum checkpoint of 00:36).
2026-12-03 18:55 UTC: d9_555_B_p5_mid3 finished (16 targets of size 4000..5000, subsets of at most 3 members, 7513
tested, no separation; STATUS.md; targets 12..16 51111|3222, 441|22221, 3222|51111, 3222|3222 (16 members, 1075 tested,
~17:30-18:00) and 22221|441).  At 18:56 the runner started the next jobs in queue order: d9_455_dir1_B_p5_mid3 (@9; maxsub 3,
the 11 dir-1 lam_1 >= 4 targets of size 4000..5000, part1) and d9_455_dir0_B_p5_mid4_all (@2; resumed at 4 of 24 from its
enum checkpoint of 12-02 02:08, part2), next to d9_455_dir0_B_p5_mid3_all (13 of 30).  d9_555_B_big and d9_455_dir1_B_big
(alone) and the fillers d9_555_B_p5_mid2_all and d9_455_dir1_B_p5_mid2_all still wait.
2026-12-03 ~23:23 UTC: d9_455_dir0_B_p5_mid3_all target 14 (441|54, 14 members, size 4584) done, 32786 tested, no
separation (14 of 30).
2026-12-04 ~01:03 UTC: container restart (files kept, last mem.log line 01:03:16); runner and memlog restarted at 01:04.
The runner resumed the same three jobs with --resume: d9_455_dir0_B_p5_mid3_all part6 (14 done; target 15 from its enum
checkpoint), d9_455_dir1_B_p5_mid3 part2 (2 done; target 3, size 4208, from its dims checkpoint) and
d9_455_dir0_B_p5_mid4_all part3 (4 done; target 5 from its enum checkpoint).
2026-12-04 ~15:12 UTC: d9_455_dir1_B_p5_mid3 target 3 (5211|33111, 15 members, size 4208) done, 951 tested, no
separation (3 of 11; 50830 s since the 01:04 resume).
2026-12-04 ~21:50 UTC: d9_455_dir0_B_p5_mid4_all target 5 (42111|33111, 14 members, size 5258) done, 32793 tested, no
separation (5 of 24; 74758 s since the 01:04 resume); target 6 (apparently the mirror 33111|42111) started.
2026-12-05 ~06:30 UTC: d9_455_dir1_B_p5_mid3 target 4 (4311|51111, 15 members, size 4208) done, 951 tested, no
separation (4 of 11; 54922 s for this target); target 5 (size 4208 again) started.
2026-12-05 ~10:21 UTC: d9_455_dir1_B_p5_mid3 target 5 (4311|3222, 15 members, size 4208) done, 951 tested, no
separation (5 of 11; 13848 s, much faster than targets 3-4); target 6 (size 4488) started.
2026-12-05 ~16:27 UTC: d9_455_dir1_B_p5_mid3 target 6 (3222|432, 15 members, size 4488) done, 951 tested, no
separation (6 of 11; 22094 s); target 7 (711|333) started.
2026-12-05 ~16:33-16:48 UTC: d9_455_dir1_B_p5_mid3 targets 7-10 done within ~20 min: 711|333 and 333|711 (5 members,
size 4508, 55 tested each), 72|333 and 333|72 (4 members, size 4758, 32 tested each), no separation (10 of 11); the
last target 11 (3222|522, size 4808) started building.
2026-12-05 ~16:55 UTC: d9_455_dir0_B_p5_mid3_all target 21 (42111|32211, 14 members, size 4733) done, 32793 tested,
no separation (21 of 30; 119562 s since it started at ~07:42 on 12-04); target 22 (the mirror 32211|42111) started.
2026-12-05 20:50 UTC: d9_455_dir1_B_p5_mid3 finished: target 11 (3222|522, 14 members, size 4808) 962 tested; all 11
targets, 5052 subsets of at most 3 members, no separation (in STATUS.md).  So every 4x5x5 dir-1 lam_1 >= 4 target up to
compressed size 5000 is covered by subsets of at most 3 members.  The runner then resumed the every-subset fillers
d9_555_B_p5_mid2_all and d9_455_dir1_B_p5_mid2_all from their checkpoints, next to the two dir-0 jobs.
2026-12-06 ~01:35 UTC: d9_455_dir0_B_p5_mid4_all target 6 (33111|42111, 14 members, size 5258) done, 32793 tested, no
separation (6 of 24; 99750 s since it started at ~21:50 on 12-04); target 7 (12 members, so 2 x 4095 subsets, at level g
and at level 1; the bases name mu|nu = 54|522) started.
2026-12-06 ~05:13 UTC: d9_455_dir0_B_p5_mid4_all target 7 (54|522, 12 members, size 5284) done, 8209 tested, no separation
(7 of 24; 13107 s); target 8 (the mirror 522|54) started.  Note: an every-subset target with m members tests every
nonempty subset twice, at level g and then at level 1, so tested ends near 2 (2^m - 1) + ~20.
2026-12-06 ~08:54 UTC: d9_455_dir0_B_p5_mid4_all target 8 (522|54, 12 members, size 5284) done, 8209 tested, no separation
(8 of 24; 13269 s); target 9 (54|4221, apparently 11 members) started.
2026-12-06 ~11:09 UTC: d9_455_dir0_B_p5_mid4_all target 9 (54|4221, 11 members, size 5360) done, 4113 tested, no separation
(9 of 24; 7993 s); target 10 (the mirror 4221|54) started.
2026-12-06 ~13:26 UTC: d9_455_dir0_B_p5_mid4_all target 10 (4221|54, 11 members, size 5360) done, 4113 tested, no separation
(10 of 24; 8251 s); target 11 (6111|6111, 13 members, so ~16400 tests) started.
2026-12-06 ~15:16 UTC: d9_555_B_p5_mid2_all target 1 (51111|32211, 14 members, size 3158) done, 32791 tested (every
subset at level g and at level 1), no separation (1 of 14; 66281 s in part 2, resumed from the part-1 checkpoint of
12-01); target 2 (3222|32211, 16 members, so ~131000 tests; build file 1.4 GB, testing from 16:39 at ~1000 per hour)
started.
2026-12-06 ~21:36 UTC: d9_455_dir0_B_p5_mid4_all target 11 (6111|6111, 13 members, size 5424) done, 16402 tested
(every subset at level g and at level 1), no separation (11 of 24; 29446 s); target 12 (621|51111) started.
2026-12-07 ~00:55 UTC: d9_455_dir0_B_p5_mid3_all target 22 (32211|42111, 14 members, size 4733) done, 32793 tested
(every subset at level g and at level 1), no separation (22 of 30; 116096 s since it started at ~16:55 on 12-05); target 23
(63|441, size 4856, 13 members, so ~16400 tests) started.
2026-12-07 ~01:49 UTC: d9_455_dir0_B_p5_mid4_all target 12 (621|51111, 12 members, size 5464) done, 8210 tested
(every subset at level g and at level 1), no separation (12 of 24; 15186 s); target 13 (the mirror 51111|621, 12 members)
started.
2026-12-07 ~05:59 UTC: d9_455_dir0_B_p5_mid4_all target 13 (51111|621, 12 members, size 5464) done, 8210 tested
(every subset at level g and at level 1), no separation (13 of 24; 15007 s); target 14 (711|5211, size 5556, 13 members,
so ~16400 tests) started.
2026-12-07 ~07:40 UTC: d9_455_dir0_B_p5_mid3_all target 23 (63|441, 13 members, size 4864) done, 16403 tested (every
subset at level g and at level 1), no separation (23 of 30; 24021 s); target 24 (the mirror 441|63) started.
2026-12-07 ~09:16 UTC: container restart (files kept, last mem.log line 09:16:04); runner and memlog restarted at 09:18.
Finding nothing running, the runner took the queue in order and started d9_555_B_big (learned hint 12.0 GB, so alone), which
would have kept the four every-subset fillers waiting in mid-target with 3 cores idle.  As the two big jobs are meant to
run at the end (jobs_d9.txt, 2026-11-10), d9_555_B_big and d9_455_dir1_B_big were moved to the end of jobs_d9.txt and
d9_555_B_big was stopped with SIGTERM ~2 min after it started (its part14 has only the header and 2 basis lines).  At 09:20
the runner resumed the four fillers from their checkpoints: d9_455_dir0_B_p5_mid3_all part7 (23 done; target 24 441|63 at
2250 subsets), d9_455_dir0_B_p5_mid4_all part4 (13 done; target 14 711|5211 at 3613), d9_555_B_p5_mid2_all part3 (1 done;
target 2 3222|32211 at 23214) and d9_455_dir1_B_p5_mid2_all part3 (target 1 at 51362).
2026-12-07 ~14:52 UTC: d9_455_dir0_B_p5_mid3_all target 24 (441|63, 13 members, size 4864) done, 16403 tested (every
subset at level g and at level 1), no separation (24 of 30; 19901 s since the 09:20 resume); target 25 (5211|333, size 4872,
11 members, so ~4100 tests) started.
2026-12-07 ~15:07 UTC: d9_455_dir0_B_p5_mid4_all target 14 (711|5211, 13 members, size 5564) done, 16403 tested (every
subset at level g and at level 1), no separation (14 of 24; 20824 s since the 09:20 resume); target 15 (the mirror 5211|711,
13 members) started.
2026-12-07 ~16:51 UTC: d9_455_dir0_B_p5_mid3_all target 25 (5211|333, 11 members, size 4880) done, 4113 tested (every
subset at level g and at level 1), no separation (25 of 30; 7129 s); target 26 (42111|333, size 4872, 11 members, so ~4100
tests) started.
2026-12-07 ~18:53 UTC: d9_455_dir0_B_p5_mid3_all target 26 (42111|333, 11 members, size 4880) done, 4113 tested (every
subset at level g and at level 1), no separation (26 of 30; 7349 s); target 27 (the mirror 333|5211 of target 25, 11
members) started.
2026-12-07 ~20:47 UTC: d9_455_dir0_B_p5_mid3_all target 27 (333|5211, 11 members, size 4880) done, 4113 tested (every
subset at level g and at level 1), no separation (27 of 30; 6837 s); target 28 (the mirror 333|42111 of target 26, 11
members) started.  d9_455_dir1_B_p5_mid2_all target 1 (16 members) finished its level-g pass (all 65535 subsets) at
~20:40 and is in the level-1 pass (69874 tested at 21:35).
2026-12-07 ~22:40 UTC: d9_455_dir0_B_p5_mid3_all target 28 (333|42111, 11 members, size 4880) done, 4113 tested (every
subset at level g and at level 1), no separation (28 of 30; 6750 s); target 29 (51111|51111, 14 members, so ~32800 tests;
its flattenings are small, ~9000 tests per hour in the level-g pass) started.
2026-12-07 ~23:51 UTC: d9_455_dir0_B_p5_mid4_all target 15 (5211|711, 13 members, size 5564) done, 16403 tested (every
subset at level g and at level 1), no separation (15 of 24; 31429 s); target 16 (522|3222, size ~5670, 12 members, so ~8200
tests) started.
2026-12-08 00:20 UTC: queued d9_455_dir0_B_p5_mid5_all (every subset for the 57 lam_1 >= 4 dir-0 targets of size 6000..8000 of
d9_455_dir0_B_p5_mid5, 11..14 members each; @3) in jobs_d9.txt ahead of the two big jobs, so that the core of
d9_455_dir0_B_p5_mid3_all (2 targets left) passes straight on to it instead of idling behind d9_555_B_big (12 GB, alone).
2026-12-08 ~01:42 UTC: container restart (files kept, last mem.log line 01:42:05, no checkpoint .tmp files left); runner and
memlog restarted at 01:43.  With the big jobs and d9_455_dir0_B_p5_mid5_all after the fillers in jobs_d9.txt, the runner
resumed the four running fillers from their checkpoints: d9_455_dir0_B_p5_mid3_all part8 (target 29 51111|51111 at 28671),
d9_455_dir0_B_p5_mid4_all part5 (target 16 522|3222 at 1568), d9_555_B_p5_mid2_all part4 (target 2 3222|32211 at 46666) and
d9_455_dir1_B_p5_mid2_all part4 (target 1 at 84796, level-1 pass).
2026-12-08 ~02:03 UTC: d9_455_dir0_B_p5_mid3_all target 29 (51111|51111, 14 members, size 4908) done, 32791 tested (every
subset at level g and at level 1), no separation (29 of 30; 1202 s since the 01:43 resume); target 30, the last of the job
(3222|3222, size 4908, 14 members, so ~32800 tests), started (build done ~02:14).
2026-12-08 ~05:02 UTC: d9_455_dir0_B_p5_mid4_all target 16 (522|3222, 12 members, size 5676) done, 8210 tested (every
subset at level g and at level 1), no separation (16 of 24; started 23:51 on 12-07, 11965 s since the 01:43 resume); target 17
(441|33111, size ~5676, 12 members, so ~8200 tests) started (build done 05:07).
2026-12-08 ~10:37 UTC: d9_455_dir0_B_p5_mid4_all target 17 (441|33111, 12 members, size 5676) done, 8210 tested (every
subset at level g and at level 1), no separation (17 of 24; 20097 s); target 18 (33111|441, building) started.
2026-12-08 ~15:26 UTC: d9_455_dir1_B_p5_mid2_all target 1 (4311|33111, 16 members, size 3008) done, 131101 tested
(every subset at level g and at level 1), no separation (1 of 11; started 12-01 ~21:10 in part1, paused while the big
jobs ran, resumed in parts 2..4; 49404 s since the 01:43 resume); target 2 (333|333, size ~3508) started.
2026-12-08 ~16:11 UTC: d9_455_dir1_B_p5_mid2_all target 2 (333|333, 9 members, size 3508) done, 1032 tested (every subset at level g and at level 1), no separation (2 of 11; 2721 s); target 3 (3321|333, 16 members, so ~131000 tests) started (build done 17:01, build checkpoint 1.2 GB).  (Corrected 17:10: at 16:16 this was misread as target 2 still building.)
2026-12-08 ~16:16 UTC: d9_455_dir0_B_p5_mid4_all target 18 (33111|441, 12 members, size 5676) done, 8210 tested (every subset at level g and at level 1), no separation (18 of 24; 20309 s, started ~10:37); target 19 (3222|522, building) started.
2026-12-08 17:10 UTC: d9_455_dir0_B_p5_mid4_all target 19 (3222|522) has 12 members (build done 16:25, ~8200 tests, ~5.6 h).
2026-12-08 18:00 UTC: d9_455_dir1_B_p5_mid2_all target 3 (3321|333, 16 members) has size ~3508 (the whole family at level g has dims 3500/3500); 1070 of ~131000 tests at 17:51 (first enum checkpoint).
2026-12-08 ~21:18 UTC: d9_455_dir0_B_p5_mid3_all target 30 (3222|3222, 14 members, size 4908) done, 32791 tested (every subset at level g and at level 1), no separation (30 of 30; 69329 s, started ~02:03), and with it the job: all 30 lam_1 >= 4 dir-0 targets of size 4000..5000 (9..14 members), every subset at levels g and 1, 389628 subsets, no separation (STATUS.md; started 2026-11-30 23:26, 8 parts).  The runner started d9_455_dir0_B_p5_mid5_all (every subset for the 57 dir-0 targets of size 6000..8000) as part1 at 21:18; target 1 is 432|333 (building; RSS 134 MB at 21:19, reserved 10.9 of 13.5 GB).
2026-12-08 ~21:56 UTC: d9_455_dir0_B_p5_mid4_all target 19 (3222|522, 12 members, size 5676) done, 8210 tested (every subset at level g and at level 1), no separation (19 of 24; 20399 s, started ~16:16); target 20 (63|4221, 11 members, so ~4100 tests) started (build done 21:59).
2026-12-08 22:07 UTC: d9_455_dir0_B_p5_mid5_all target 1 (432|333) has 14 members and size ~6024 (the whole family at level g has dims 6016/6016; build done 21:28, ~32800 tests); 340 tested at 21:58; RSS 2.4 GB at 22:06 (memory used 10.2 GB, peak 10.9 GB).
2026-12-08 22:59 UTC: d9_455_dir0_B_p5_mid4_all target 20 (63|4221, 11 members) has size ~5756 (dims 5748/5748 for the whole family at level g); 705 of ~4113 tests at 22:50 (should finish ~01:00 on 12-09).  d9_455_dir0_B_p5_mid5_all target 1 (432|333) at 1118 of ~32800 at 22:48 (~930/h in the level-g pass, so roughly a day for this target).
2026-12-09 ~00:15 UTC: container restart (the 7th; last memlog sample 00:14:44, all four jobs and memlog killed, files kept).  At 00:15 removed the checkpoint *.tmp files (none) and restarted d9_jobs.py and memlog.sh; the runner resumed the four running jobs from their checkpoints as new parts: d9_455_dir0_B_p5_mid4_all part6 (target 20 63|4221, enum at 1536 at 23:43), d9_455_dir0_B_p5_mid5_all part2 (target 1 432|333, at 2103 at 23:49), d9_555_B_p5_mid2_all part5 (target 2 3222|32211, at 95281 at 23:47) and d9_455_dir1_B_p5_mid2_all part5 (target 3 3321|333, at 9996 at 23:44); the big jobs stay queued behind them.
2026-12-09 00:46 UTC: resume verified: each new part loaded its build checkpoint and its enum checkpoint at or beyond the last values seen before the restart (mid4_all part6 at 2047 subsets, the level-g pass of target 20 complete; mid5_all part2 at 2379; 555 part5 at 96595; dir1 part5 at 10850), the tested counts grow again, and no finished target was re-tested.  Memory peak during the four reloads 7.9 GB.
2026-12-09 ~00:42 UTC: d9_455_dir0_B_p5_mid4_all target 20 (63|4221, 11 members, size 5756) done, 4113 tested (every subset at level g and at level 1), no separation (20 of 24; started ~21:56 on 12-08, 1586 s since the 00:15 resume); target 21 (4221|63, building) started.
2026-12-09 01:38 UTC: d9_455_dir0_B_p5_mid4_all target 21 (4221|63) has 11 members and size ~5756 (build done 00:46, ~4113 tests); 715 tested at 01:36 (should finish ~03:40).
2026-12-09 ~03:18 UTC: d9_455_dir0_B_p5_mid4_all target 21 (4221|63, 11 members, size 5756) done, 4113 tested (every subset at level g and at level 1), no separation (21 of 24; 9375 s, started ~00:42); target 22 (63|63, building, 14 basis lines by 03:21) started.
2026-12-09 ~03:26 UTC: container restart (the 8th, 3 h after the previous one; last memlog sample 03:25:43, memory used 9.1 GB; all four jobs and memlog killed, files kept).  At 03:26 removed the checkpoint *.tmp files (none) and restarted d9_jobs.py and memlog.sh; the runner resumed the four jobs as new parts: d9_455_dir0_B_p5_mid4_all part7 (target 22 63|63: build checkpoint build_B_5f1b1b91fa74bef0.pkl written 03:21, no enum checkpoint yet, so its enumeration restarts from 0, losing ~5 min), d9_455_dir0_B_p5_mid5_all part3 (target 1 432|333, enum at 5577), d9_555_B_p5_mid2_all part6 (target 2 3222|32211, enum at 108043) and d9_455_dir1_B_p5_mid2_all part6 (target 3 3321|333, enum at 15690).
2026-12-09 03:58 UTC: resume verified: the new parts loaded their build checkpoints and their enum checkpoints exactly at the saved values (555 part6 at 108043, dir1 part6 at 15690, mid5_all part3 at 5577; mid4_all part7 '# resume: 21 lattices / components already done', target 22 enumeration from 0), the tested counts grow again and no finished target was re-tested.  d9_455_dir0_B_p5_mid4_all target 22 (63|63) has 14 members and size ~5944 (dims 5936/5936 for the whole family at level g), so ~32800 tests (8-33 h); 288 tested at 03:57.  Memory peak during the reloads 9.0 GB.
2026-12-09 ~12:24 UTC: d9_555_B_p5_mid2_all target 2 (3222|32211, 16 members, size 3158) done, 131101 tested (every subset at level g and at level 1), no separation (2 of 14; 32278 s in part 6, resumed from the part-5 checkpoint; the target ran from 12-06 15:16 over parts 2-6, five container restarts in between); its build and enum checkpoints were deleted.  Target 3 (32211|51111, the transpose of target 1, which had 14 members, so probably ~32800 tests) started building at 12:24.
2026-12-10 ~00:08 UTC: container restart (the 9th, ~20.7 h after the previous one; last memlog sample 00:07:41, memory used 7.6 GB; all four jobs and memlog killed, files kept).  No target had finished since the 12:24 one.  At 00:08 removed the checkpoint *.tmp files (none) and restarted d9_jobs.py and memlog.sh; the runner resumed the four jobs as new parts: d9_455_dir0_B_p5_mid4_all part8 (target 22 63|63, enum at 19486, level-1 pass), d9_455_dir0_B_p5_mid5_all part4 (target 1 432|333, enum at 27994, level-1 pass), d9_555_B_p5_mid2_all part7 (target 3 32211|51111, 14 members, enum at 6111) and d9_455_dir1_B_p5_mid2_all part7 (target 3 3321|333, enum at 39492).
2026-12-10 00:46 UTC: resume verified: the new parts loaded their build checkpoints and their enum checkpoints exactly at the saved values (mid4_all part8 at 19486, 555 part7 at 6111, dir1 part7 at 39492, mid5_all part4 at 27994), the tested counts grow again (at 00:39-00:41: 20538, 6418, 40034, 29449) and no finished target was re-tested.  Memory 6.6 GB, peak 7.9 GB.
2026-12-10 ~01:39 UTC: d9_455_dir0_B_p5_mid5_all target 1 (432|333, 14 members, size 6024) done, 32787 tested (every subset at level g and at level 1), no separation (1 of 57; 5430 s in part 4, resumed from the part-3 checkpoint; the target ran from 12-08 21:18 over parts 1-4, three container restarts in between); its build and enum checkpoints were deleted.  Target 2 (333|432, the transpose, 14 members, size ~6024, ~32800 tests) build done 01:47, 77 tested at 01:57.
2026-12-10 ~05:44 UTC: d9_455_dir0_B_p5_mid4_all target 22 (63|63, 14 members, size 5944) done, 32786 tested (every subset at level g and at level 1), no separation (22 of 24; 20151 s in part 8, resumed from the part-7 checkpoint; the target ran from 12-09 ~03:18 over parts 7-8, one container restart in between); its checkpoints were deleted.  Target 23 (522|51111, 12 members, size ~6000, so ~8200 tests) build done 05:49, 75 tested at 05:59.
2026-12-10 ~13:15 UTC: d9_455_dir0_B_p5_mid4_all target 23 (522|51111, 12 members, size 6000) done, 8210 tested (every subset at level g and at level 1), no separation (23 of 24; 27061 s, started 05:44 in part 8); its checkpoints were deleted.  Target 24, the last (51111|522, 12 members, ~8200 tests), build done 13:20, 170 tested at 13:40.
2026-12-10 ~18:55 UTC: container restart (the 10th, ~18.8 h after the previous one; last memlog sample 18:54:39, memory used 8.1 GB; all four jobs and memlog killed, files kept).  No target had finished since the ~13:15 one.  At 18:56 removed the checkpoint *.tmp files (none) and restarted d9_jobs.py and memlog.sh; the runner resumed the four jobs as new parts: d9_455_dir0_B_p5_mid4_all part9 (target 24 51111|522, size 5992, enum at 4095, level-g pass just done), d9_455_dir0_B_p5_mid5_all part5 (target 2 333|432, size 6016, enum at 12770, level-g pass), d9_555_B_p5_mid2_all part8 (target 3 32211|51111, enum at 18354, level-1 pass) and d9_455_dir1_B_p5_mid2_all part8 (target 3 3321|333, enum at 61383).
2026-12-10 19:33 UTC: resume verified: each new part loaded its build and enum checkpoints (mid4_all part9 at 4095, mid5_all part5 at 12770, 555 part8 at 18354, dir1 part8 at 61383) and the enum counters moved on (to 5351, 13427, 19383 and 61904 at 19:23-19:27).  Memory 6.2 GB, peak 8.4 GB, 0 OOM kills.
2026-12-10 ~20:08 UTC: d9_455_dir0_B_p5_mid4_all target 24 (51111|522, 12 members, size 6000) done, 8210 tested (every subset at level g and at level 1), no separation (24 of 24; 4310 s in part 9, resumed from the part-8 checkpoint at 4095; the target ran from 13:20 over parts 8-9), and with it the job: all 24 lam_1 >= 4 dir-0 targets of size 5000..6000 (sizes 5100..6000; 4 with 11 members, 14 with 12, 3 with 13, 3 with 14), every subset at levels g and 1, 278970 subsets ("tested", summed over the 24 famB lines), no separation, final line 'n=4,5,5 d=9 rank 8 vs 9 total 4310s: separating singles 0, NEW combined hits 0' (STATUS.md; started 2026-12-01 03:50, 9 parts across the container restarts and the pauses for the big jobs).  The runner then had three jobs running (555 mid2_all, dir1 mid2_all, dir0 mid5_all, 7.2 of 13.5 GB reserved) and the two queued big jobs blocked by memory (~12 GB each), so one core idle.
2026-12-10 20:10 UTC: queued d9_455_dir0_B_p5_mid6_all (@3; every subset for the 36 lam_1 >= 4 dir-0 targets of size 8000..11000 of d9_455_dir0_B_p5_mid6, 11..14 members each) ahead of the big jobs for the idle core, with a cache_gc.py PROTECT band 8000..11000; the runner started it at 20:10 (part1).  dir 0 rather than the 5x5x5 / dir-1 bands of size 4000..5000 because those built their 16-member targets at 5.4-7.8 GB RSS (the OOM kill of d9_555_B_p5_mid3 on 11-23), too much next to three running jobs, while d9_455_dir0_B_p5_mid6 ran at @2.  cache_gc now frees the 5000..6000 band of mid4_all (~6 GB).
2026-12-11 ~00:57 UTC: container restart (the 11th, ~6 h after the previous one; last memlog sample 00:56:31, memory used 8.0 GB; all four jobs and memlog killed, files kept).  No target had finished since 20:08.  At 00:57 removed the checkpoint *.tmp files (none) and restarted d9_jobs.py and memlog.sh; the runner resumed the four jobs as new parts, each loading its build and enum checkpoints by 00:58: d9_455_dir0_B_p5_mid6_all part2 (target 1 621|3321, size 8124, enum at 1536, level-g pass), d9_455_dir0_B_p5_mid5_all part6 (target 2 333|432, enum at 23887, level-1 pass), d9_555_B_p5_mid2_all part9 (target 3 32211|51111, enum at 30719, level-1 pass) and d9_455_dir1_B_p5_mid2_all part9 (target 3 3321|333, enum at 74986).
2026-12-11 01:34 UTC: resume verified: the enum counters moved on from the loaded checkpoints (mid6_all 1536 -> 1697, mid5_all 23887 -> 25140, 555 30719 -> 31743, dir1 74986 -> 76203 at 01:28-01:32).  Memory 6.6 GB, peak 8.6 GB, 0 OOM kills.
2026-12-11 ~02:03 UTC: d9_555_B_p5_mid2_all target 3 (32211|51111, 14 members, size 3158) done, 32791 tested (every subset at level g and at level 1), no separation (3 of 14; 3985 s in part 9, resumed from the part-8 checkpoint at 30719; the target ran from 12-09 13:01 over parts 7-9, two container restarts in between); its build and enum checkpoints were deleted.  Target 4 (32211|3222, 16 members, size 3158, so ~131100 tests, ~4-6 days; its d9_555_B_p5_mid2 line had 1077 subsets of at most 3 members, maxdrop 0) building since 02:03.
2026-12-11 ~03:06 UTC: d9_455_dir0_B_p5_mid6_all target 1 (621|3321, 11 members, size 8124) done, 4113 tested (every subset at level g and at level 1), no separation (1 of 36; 7715 s in part 2, resumed from the part-1 checkpoint at 1536; started 12-10 20:10, the build took 13 min, level-g pass ~290-370/h, level-1 pass ~4000/h); its checkpoints were deleted.  Target 2 (3321|621, the transpose) building since ~03:06.  The 5x5x5 target 4 (32211|3222) is computing its flattenings (not cached: 13 of 16 basis lines at 03:10, each r=9/10 flattening 1-4 min).
2026-12-11 ~04:05 UTC: d9_455_dir0_B_p5_mid5_all target 2 (333|432, 14 members, size 6024) done, 32787 tested (every subset at level g and at level 1), no separation (2 of 57; 11299 s in part 6, resumed from the part-5 checkpoint at 23887; the target ran from 12-10 01:47 over parts 4-6, two container restarts in between); its checkpoints were deleted.  Target 3 (333|3321, 14 members, size 6024, ~32800 tests) building since ~04:05.  Also: d9_455_dir0_B_p5_mid6_all target 2 (3321|621, 11 members) build done 03:16, 177 tested at 03:59; d9_555_B_p5_mid2_all target 4 (32211|3222, 16 members) build done 03:33 (1.4 GB build checkpoint, 90 min from scratch), 464 tested at 04:03.  Memory peak 10.7 GB used during these builds, 0 OOM kills.
2026-12-11 05:00 UTC: d9_455_dir0_B_p5_mid5_all target 3 (333|3321) build done 04:14 (359 MB build pkl), 385 tested at 04:55.  Memory peak 12.5 GB used at 04:18 (RSS 3.0/2.1/2.7/4.3 GB, right after that build), back to 10.4 GB at 04:57; 0 OOM kills.  Others: 555 target 4 at 1515 (04:53), dir1 target 3 at 85375 (04:49), mid6 target 2 at 408 (04:52); no separation.
2026-12-11 ~11:12 UTC: d9_455_dir0_B_p5_mid6_all target 2 (3321|621, 11 members, size 8124) done, 4113 tested (every subset at level g and at level 1), no separation (maxdrop 0), 29179 s (level-g pass 03:16..~10:30, level-1 pass ~10:30..11:12).  2 of 36.  Next: target 3 5211|3222 (size 8252), flattenings being computed since ~11:12.
2026-12-11 12:00 UTC: d9_455_dir0_B_p5_mid6_all target 3 5211|3222 has 12 members (as in d9_455_dir0_B_p5_mid6, which sampled 617 of its subsets), size 8252, ~8210 tests; build done 11:40 (648 MB build pkl), 34 tested at 11:51; memory peak 11.2 GB used at 11:45 (its RSS 4.3 GB).  At the level-g rate of target 2 (~280/h for 11 members) its 4095 level-g subsets take ~15 h, so done ~04:00..06:00 on 12-12.
2026-12-11 ~23:24 UTC: d9_455_dir1_B_p5_mid2_all target 3 (3321|333, 16 members, size 3508) done, 131095 tested (every subset at level g and at level 1), no separation (maxdrop 0); started ~16:11 on 12-10, 80798 s in part 9 (resumed 00:57), ~31 h in all.  3 of 11.  Next: target 4 5211|32211 (size 3788, 15 members as in the sampling job d9_455_dir1_B_p5_mid2, ~65550 tests), flattenings being computed since ~23:24.  Also d9_455_dir0_B_p5_mid5_all target 3 finished its level-g pass (16383 subsets) at ~23:12 and is in its level-1 pass.
2026-12-12 00:52 UTC: d9_455_dir1_B_p5_mid2_all target 4 5211|32211 (15 members, size 3788) build done 00:40 (1.35 GB build pkl, 76 min), 22 tested at 00:50; memory peak during the build 11.1 GB used (23:33), no process above 3.8 GB RSS, so this 15-member build stayed well below the 5.4-7.8 GB of the 16-member ones.  d9_455_dir0_B_p5_mid6_all target 3 finished its level-g pass (4095) at ~00:30 and is in its level-1 pass (4637 at 00:49).
2026-12-12 ~01:42 UTC: container restart (the 12th, ~24.8 h after the previous one; last memlog sample 01:41:56, memory used 10.1 GB; all four jobs and memlog killed, files kept).  No target had finished since 23:24 (dir1 target 3).  At 01:43 removed the checkpoint *.tmp files (none) and restarted d9_jobs.py and memlog.sh; the runner resumed the four jobs as new parts, each loading its build and enum checkpoints at 01:43-01:45: d9_455_dir0_B_p5_mid6_all part3 (target 3 5211|3222, enum at 6466, level-1 pass), d9_455_dir0_B_p5_mid5_all part7 (target 3 333|3321, enum at 20168, level-1 pass), d9_555_B_p5_mid2_all part10 (target 4 32211|3222, enum at 26576) and d9_455_dir1_B_p5_mid2_all part10 (target 4 5211|32211, enum at 482).
2026-12-12 ~02:19 UTC: d9_455_dir0_B_p5_mid6_all target 3 (5211|3222, 12 members, size 8252) done, 8211 tested (every subset at level g and at level 1), no separation (maxdrop 0); started ~11:12 on 12-11 (build done 11:40, level-g pass done ~00:30), 2144 s in part 3 after the restart, ~15 h in all.  3 of 36.  Next: target 4 441|42111 (size 8252, 12 members as in d9_455_dir0_B_p5_mid6, ~8210 tests), flattenings being computed since ~02:19.
2026-12-12 02:22 UTC: resume verified: the enum counters moved on from the loaded checkpoints (mid5_all 20168 -> 21119, 555 26576 -> 27085, dir1 482 -> 660 at 02:13-02:15; mid6_all 6466 -> target 3 done 8211).  Memory 7.8 GB, peak 10.1 GB, 0 OOM kills.
2026-12-12 03:12 UTC: mid6_all target 4 441|42111 (12 members, size 8252) build done 02:33 (651 MB pkl, ~14 min); enum at 139 at 03:05.  Others: 555 target 4 at 28193, mid5_all target 3 at 22999 (level-1 pass), dir1 target 4 at 1084.  Memory 9.8 GB, peak 11.5 GB at 03:06, 0 OOM kills.
2026-12-12 ~07:14 UTC: d9_455_dir0_B_p5_mid5_all target 3 (333|3321, 14 members, size 6024) done, 32787 tested (every subset at level g and at level 1), no separation (3 of 57; 19305 s in part 7, ~27 h in all).  Target 4 was its mirror 3321|333 (build done 07:15, 358 MB pkl, the same size as target 3's).
2026-12-12 07:35 UTC: **mirror targets skipped** (`../combined/comb_search.py --skip-mirror`).  In 4x5x5 dir 0 and in 5x5x5 the two target factors are both C^5, and swapping them is a symmetry of the secant varieties, so the family-B lattice of (nu, mu) is the image of that of (mu, nu): same members, same size, same rank of every subset at both levels.  All 1337 mirror pairs of these formats in the d9 logs agree (members, size, per-member singles); the 36 pairs that differ are all dir 1 (target C^4 (x) C^5, no such symmetry).  The every-subset jobs had been running both targets of each pair: mid5_all target 2 (333|432), mid6_all target 2 (3321|621) and 555 target 3 (32211|51111) were mirrors of targets already done, and 555 target 4 (32211|3222, at 33142 of 131101) is the mirror of its target 2.  With the option a job skips (nu, mu) once (mu, nu) is done in this part or an earlier one (summary line 'famB mn=nu|mu aux=1 SKIPPED (mirror of mu|nu, ...)'); it is ignored when the target dimensions differ.  Remaining tests: 555 ~361k -> ~115k, mid5_all ~738k -> ~369k, mid6_all ~508k -> ~250k.  Added to mid5_all, mid6_all, 555_mid2_all and the queued d9_555_B_big (not to the dir-1 jobs); the running jobs are stopped (SIGTERM) one at a time and resume from their checkpoints: mid5_all at 07:33 (part 8: 3321|333 SKIPPED, building target 54|5211, 12 members).
2026-12-12 07:41 UTC: all three switched: mid5_all part 8 (07:33; 3321|333 SKIPPED; 54|5211 build done 07:40, 384 MB pkl, 8 min), mid6_all part 4 (stopped at 07:35:55 right after its checkpoint save; resumed on 441|42111 from 1417 subsets), 555 part 11 (stopped 07:40:54; 32211|3222 SKIPPED, it had reached 33142 of 131101; now 54|22221, 5 members, then 51111|33111, 14 members).  The checkpoints of the two skipped targets (555 build_B_1e8421618f478119, 1.4 GB; mid5 build_B_a81cb50e5c25aed4, 359 MB) deleted.  Memory 9.6 GB at 07:40, peak 11.9 GB at 07:18 (before the restarts); 0 OOM kills.
2026-12-12 ~08:05 UTC: d9_555_B_p5_mid2_all 54|22221 (5 members, size 3413) done, 67 tested, no separation (316 s); its mirror 22221|54 SKIPPED; next 51111|33111 (14 members, size 3508, ~32800 tests), build done 08:15 (660 MB pkl), enum at 115 at 08:25.  Memory peak 10.4 GB at 08:19, 0 OOM kills.  Others at 08:20-08:25: mid5_all 54|5211 at 324, mid6_all 441|42111 at 1592, dir1 5211|32211 at 3561.
2026-12-12 ~15:26 UTC: d9_455_dir0_B_p5_mid5_all 54|5211 (12 members, size 6164) done, 8211 tested (every subset at level g and at level 1), no separation (28419 s in part 8; 5 of 57 targets handled incl. the skipped mirror 3321|333); its mirror 5211|54 SKIPPED; next 6111|432 (11 members, size 6260, ~4113 tests), build done 15:31 (391 MB pkl, ~5 min), enum at 145 at 15:52.  Memory peak 10.3 GB at 15:34, 0 OOM kills.  Others at 15:55-16:01: 555 51111|33111 at 5556, mid6_all 441|42111 at 3745, dir1 5211|32211 at 6845.
2026-12-12 ~19:00 UTC: d9_455_dir0_B_p5_mid6_all 441|42111 (12 members, size 8252) done, 8211 tested, no separation; 42111|441 and 3222|5211 SKIPPED (mirrors); next 621|6111 (14 members, size 8588, ncols 8588), build done 19:01 (783 MB pkl).
2026-12-12 19:08 UTC: **OOM kill** of mid6_all part 4 at 7.8 GB RSS (the runner then learned hint 8.3 GB and could not start it beside the other three jobs).  Cause: not the build but the exhaustive walk (`LatticeFamily.enumerate`), which kept a copy of the RREF basis at every depth: on the first branch (all 14 members) sum_k min(dim of the first k members, ncols) = 78656 rows x 8588 columns x 4 bytes x 2 ranks = 5.4 GB, plus the thin matrices (0.78 GB), the members' bases (0.59 GB) and float64 temporaries of the back-substitution (~1.8 GB).
2026-12-12 19:27 UTC: new opt-in `comb_search.py --enum-undo` (combflat `enumerate(..., undo=True)`): one working basis per rank, updated in place on the way down (W[:k] -= W[:k][:, pn] Rn) and restored on the way back (W[:k] += old Rn with the saved old = W[:k][:, pn], k x |pn|), in row chunks; leaves (last member) need only the rank of the reduced rows.  Exact mod p, so the dims are those of the copying walk: checked subset by subset on 621|6111 restricted to its 6 smallest members (full walk, maxsize 3, a resume with done paths: identical, similar time), and end to end on `3 6 3,4 --fam B --exhaust 12` (all 49 summary lines identical).  mid6_all relaunched with it as part 5 (@4.5, learned hint removed, runner restarted; the three running jobs were picked up as external and keep their lines until none of them runs).
2026-12-12 ~19:52 UTC: d9_455_dir0_B_p5_mid5_all 6111|432 (11 members, size 6260) done, 4113 tested, no separation (15932 s); 432|6111 SKIPPED (mirror); next 6111|522 (13 members).
2026-12-12 20:44 UTC: mid6_all part 5 with --enum-undo: peak RSS 2.85 GB over its first 50 minutes (sampled every 10-30 s; the copying walk reached 7.8 GB after 7 minutes); ~250 subsets/h on 621|6111 (14 members), i.e. ~130 h for its 32800 subsets.
2026-12-12 21:10 UTC: **direct sums cannot drop; new `--direct-skip`.**  If the members' full-level subspaces V_x of a family-B lattice form a direct sum on the lowest rank r0 (dim of the sum of all members = sum of the single dims) and no single drops, then no subset at any level can drop: for subspaces U_x <= V_x (levels are nested) the sum is still direct on r0, so dim_r0(sum U_x) = sum of the single dims = the same on every higher rank (singles do not drop) >= dim_r(sum U_x) >= dim_r0(sum U_x) (dims are nondecreasing in r).  The logs show that this is the common case for 4,5,5 dir 0: of the finished every-subset targets (named 'all' = sum of the top singles on rank 8) p5_all 92 of 108, mid_all 34/44, mid2_all 37/51, mid3_all 22/30, mid4_all 21/24, mid5_all 5/5, mid6_all 3/4 were direct, about 255 of their 506 core-hours (dir 1 and 5x5x5 at these sizes: only a few targets, < 1 h).  mid6's current target 621|6111 is direct too (rank 8: 8580 = sum of the singles at level 5, 3476 at level 1; checked from its build checkpoint in 3 minutes), so its ~130 h walk could not drop.  `comb_search.py --direct-skip` checks the full sum first (one rank per rank) and skips the subsets of a direct lattice (a '#   direct on rank ...' line before its summary; tested = singles + 2).  Test `4,5,5 6 6,7 --dir 0 --fam B --exhaust 12 --sources pattern:3`: 60 of 93 lattices skipped (all with maxdrop 0 in the full run), all 93 maxdrops equal, the same 34 SEPARATES lines (two of them now tagged 'all' instead of 'exhaustive': the full set is ranked before the walk), 2053 instead of 5030 tests.  mid6_all (part 6) and mid5_all (part 9) restarted with it at 21:08 (mid5 also with --enum-undo); 555 and dir1 (saturated, not direct targets) unchanged.
2026-12-12 21:10 UTC: with --direct-skip, mid6_all part 6: 621|6111 (14 members, size 8588) direct on rank 8 (8580; level 1: 3476), maxdrop 0, tested 27 (singles + 2), ~2 min from its build checkpoint instead of ~130 h; 6111|621 SKIPPED (mirror).  mid5_all part 9: 6111|522 (13 members, size 6324) direct on rank 8 (6316; level 1: 3036), tested 24, maxdrop 0; 522|6111 SKIPPED.  Both now build their next targets.
2026-12-12 ~21:35 UTC: with --direct-skip: mid6_all 522|441 (13 members, size 8660) direct on rank 8 (8652; level 1: 3036), maxdrop 0, 441|522 SKIPPED; mid5_all 531|3222 (11 members, size 6476) direct (6468; level 1: 2216), maxdrop 0.  Each target now costs its build (~20 min) plus one rank of the full sum.
2026-12-12 22:26 UTC: with --direct-skip, all direct on rank 8, maxdrop 0, mirrors SKIPPED: mid6_all 621|441 (12 members, size 8824, 767 s); mid5_all 441|32211 (11, 6476, 1015 s), 621|54 (13, 6508, 368 s), 4311|333 (13, 6620, 791 s), 4221|333 (13, 6620, 834 s), 51111|432 (11, 6636, 672 s).  mid6's next target 6111|4311 (12 members, size 8872) is NOT direct and walks (~120 subsets/h).
2026-12-12 23:10 UTC: **two more prunings, all four jobs restarted with them.**  (a) `--free-skip`: a member x is free on the lowest rank r0 if V_x meets the sum of the other members' V_y in 0 (dim of the full sum - dim of the sum without x = d(x)); then every sum S containing x has dim_r0(S) = dim_r0(S - x) + d(x) and dim_r(S) <= dim_r(S - x) + d(x), so drop(S) <= drop(S - x): only the subsets of the other members (the core) are walked (one rank per member).  mid6's 6111|4311 (12 members, full sum 8264 of 8864, deficiency 600) has at least one free member, (6,1,1,1) (offline check from its build checkpoint).  (b) `--prune-sat`: if the full sum has the same dim F on every rank, a prefix S of the walk with dim_r0(S) = F has no superset T that drops (dim_r0(T) = F >= dim_r(all) >= dim_r(T)): its subtree is counted as tested, not walked.  On the saturated 5x5x5 / dir 1 targets several members already have the full dim at level g on their own (e.g. 3222|32211: 63, 621, 531, 522, 5211, 432, 4311, 4221 all 3150 = all), so almost every subtree is pruned at depth 1-3; 3222|32211 walked 131101 subsets in 9 h, 4311|33111 in 14 h.  Tests against the full walks: 3 6 3,4 (49 lattices: maxdrops, tested counts + 2 for the two full sums, hit lattices all equal; walks 80 s -> 10 s); 4,5,5 6 6,7 dir 0 pattern:3 (93 lattices: maxdrops, tested + 2, the 15 hit lattices equal); --free-skip on 3 6 4,5 (two lattices with a free member, one of them with maxdrop 1 = the full walk's; all 49 maxdrops and the 9 hit lattices equal).  At 23:08 all four jobs run with --enum-undo --direct-skip --free-skip --prune-sat (555 part 12 and dir1 part 11 resume their enum checkpoints, no member of theirs being free; mid6 part 7, mid5 part 10); the runner now owns all four (no external jobs).
2026-12-13 00:00 UTC: 555's 51111|33111 walk was not faster under --prune-sat (~600/h): it resumed inside top-level branch 1 (done paths below, so those nodes are not pruned) and, at level g, members 1..5 (dims 850, 850, 360, 850, 850) all lie in ONE 850-dim subspace (prefix dims 50, 850, 850, 850, 850, 850, 2050, 2500, 2500, 2900, ...; full sum 2900 on ranks 9 and 10), so prefixes saturate late.  Added to --prune-sat (commit 81ce730): a member that adds nothing on any rank to the prefix S makes every S + j + T repeat the dims of S + T (in S's own subtree), so the subtree below S + j is counted, not walked.  3 6 3,4 and 3 6 4,5: all maxdrops and hit lattices unchanged (tested counts differ only on lattices with hits: fewer re-checks of non-minimal hits).  555 (part 13) and dir1 (part 12) restarted with it at ~23:58, without --free-skip (their saturated targets have no free member and the m tall ranks of the check took ~30 min on dir1).  mid5/mid6 keep running the code of 23:08 (sat pruning only; their cores are 9 and 6 members) and pick the absorbed pruning up at their next restart.
2026-12-13 00:45 UTC: the absorbed pruning did not speed 555 up either (10624 tested at 00:09, 10723 at 00:20, ~540/h; dir1 9611 -> 9701, ~270/h): both walks were inside branches with done paths below them, and the pruning skipped such nodes only to keep the tested count right.  Now (commit 312e702, still under --prune-sat): (a) sat/absorbed/dominant subtrees are pruned even with done paths inside; the subsets already counted in the earlier parts (the done branches below the node and the proper prefixes of their paths) are subtracted, so tested stays exact.  (b) dominant: if the new member j contains the sum over the prefix S on every rank (dim of S + j = j's single dim), every S + j + T has the dims of {j} + T, a subset of top-level branch j (51111|33111: member 6, dim 2050 at level g, contains members 0..5).  (c) equal members: V_j = V_i (i < j) on every rank at the walked level (51111|33111: members 1, 2, 4, 5, all 850): the subsets with j are not walked ('#   equal members at level ...' line).  Each pruning maps a skipped subset to one with the same dims and a smaller sum of (index + 1), so by induction every skipped subset has the dims of a walked one.  Tests: 3 6 3,4 and 3 6 4,5 (49 lattices each) and 4,5,5 6 6,7 dir 0 pattern:3 (93): all maxdrops and the lattices with SEPARATES equal to the unpruned runs, tested counts equal except on lattices with hits (fewer re-checks of repeated hits); walks 80 s -> 7 s (3 6 3,4) and 1617 s -> 1096 s (4,5,5); a synthetic check (random member subspaces with many equalities and containments, 40 seeds x both levels x maxsize none/3, flat and non-flat, each also resumed from 10 checkpoint positions): 3520 walks, every reported dim equal to the unpruned walk's, maxdrop equal, counts exact (part 1 at the checkpoint + part 2 = all subsets), 0 failures.  555 and dir1 restarted with it at 00:41 (parts 14 and 13, right after their checkpoint saves).  Finished meanwhile (old code), all maxdrop 0, mirrors SKIPPED: mid5 51111|3321 (11 members, 2 free, core of 9: 1044 tested, 3951 s), 711|531 (12, direct, 671 s); mid6 6111|4311 (12, 6 free, core of 6: 151 tested, 3508 s), 54|531 (14, direct, 1153 s).
2026-12-13 01:35 UTC: on the new code 555's 51111|33111 finished its level-g pass by 01:08 (16389 tested, maxdrop 0; '#   equal members at level full: [621]=[63] [54]=[63] [531]=[63]'; 11212 -> 14342 in the first 5 minutes after the restart, ~540/h before) and is at 30725 of ~32800 in the level-1 pass at 01:33; dir1's 5211|32211: 10150 -> 27619 (01:09) -> 30724 (01:24) of ~65550, level-g top-level branches 0..3 done (~270/h before).  mid5's next target (build 934ccbca1facfe80, 13 members, 1 free, a core of 12 with deficiency 2700) walked at ~650/h on the 23:08 code; restarted on the new code at 01:17 as part 11 (right after its checkpoint at 230 tested).  mid6 (old code): 531|33111 and 522|32211 (12 members, size 8968) direct, maxdrop 0, 1666 s and 1975 s, mirrors SKIPPED.
2026-12-13 02:30 UTC: 555's 51111|33111 done ~01:50: tested 32797 (every subset at both levels, the pruned ones counted), maxdrop 0, 4080 s in part 14 (~55 h left at the old rate); equal members at level 1 too ([621:1/3]=[63] [54]=[63] [531:1/3]=[63]); 33111|51111 SKIPPED.  dir1's 5211|32211: level g done by ~02:00 (equal members [711]=[72] [5211]=[531] [4221]=[432]); level 1 slower (48076 at 02:19, ~1300/h: the level-1 subspaces reach the full dim 3750 later, so fewer prefixes saturate).  mid5 on the new code: ~1400/h (was ~650/h).  mid6 (old code): 6111|531 (13 members, size 9104), 621|42111 (12, 9188), 63|621 (14, 9388) all direct, maxdrop 0, 729 s, 928 s, 468 s, mirrors SKIPPED.
2026-12-13 03:25 UTC: free disk had fallen from 29 GB (01:14) to 22 GB (03:17), ~3.5 GB/h of new targets' flattenings: `cache_gc.py` protected every target in the band of an unfinished every-subset job, including the targets that job had already finished (dir-0 cache 19 GB).  Now a protecting job's own summarised targets are not protected, and the every-subset jobs are in its JOBS list, so their finished targets are freed: 24.9 GB freed at once (the finished targets of mid5_all, mid6_all, 555 and dir1 mid2_all; their current and remaining targets stay protected), 47 GB free.  mid6 (old code): 441|3321 (13 members, size 9556) direct, maxdrop 0, 1162 s; 3321|441 and 3222|432 SKIPPED.  dir1 level 1 at 58221 at 03:17 (faster in the later, smaller branches); mid5 at 2052 at 03:08.
2026-12-13 04:20 UTC: `LatticeFamily.dim_on` (the free check of --free-skip) now caches its ranks in the lattice's dims checkpoint (key ('__on__', r, members); commit 478c6c5): a resumed job no longer redoes the m tall ranks (the pre-walk of mid6's 51111|4311, size 10592: 'all' at both levels plus the free check, ~45 min).  Checked: the cached value equals the computed one, survives _dims_save/_dims_load, and dims() and the walk are unaffected; 3 6 4,5 --free-skip --prune-sat run twice on one cache: identical.  mid6's 51111|4311 (not direct, no free member) walked at ~190/h on the 23:08 code (~86 h): restarted on the new code at ~04:18 as part 8 (pays the free check once more).  555's next target (build b9d44d675efc2462, 15 members, full sum 3500 = every rank, both levels) counted 32738 by 04:10 (level-g branches 0..9 done): on the new code most subtrees are pruned.  Free disk steady at 46 GB.
2026-12-13 05:15 UTC: mid6's 51111|4311 (13 members, ncols 10592; full sum 6684 at level g, 2856 at level 1, the same on ranks 8 and 9; singles sum 10544) still walks at ~100-190/h on the new code (no equal or dominant members at the start of level g; the free check was read from the cache on the restart: 13 '__on__' keys).  Each step of the walk costs ~ (rows) x (columns), and every sum walked lies in the full sum, so the first (its dim) + EXTRA generic coordinates suffice, as in dims(): new opt-in `--enum-cols` (combflat enumerate(cols=...)): 6692 / 2864 columns at levels g / 1 instead of 10592.  Synthetic check (random subspaces in 48 generic coordinates, 60 seeds x 2 levels x flat/non-flat, with and without the prunings): 480 walks, every dim equal to the full-column walk.  555's 15-member target: level g done by ~04:40 (equal members [621]=[63] [531]=[63] [432]=[63] [5211]=[522] [4311]=[522]), 49153 counted at 05:09.  dir1 61893 at 05:04; mid5 4099 at 05:08 (level g done).
2026-12-13 05:35 UTC: --enum-cols tests: 3 6 3,4 --prune-sat --enum-cols (49 lattices): identical to --prune-sat alone (maxdrops, tested, the 35 hit lattices; after merging the two pre-walk full-sum tests, commit 4dbe49f); 4,5,5 6 6,7 dir 0 pattern:3 --enum-cols alone (93 lattices): identical to the full run (maxdrops, tested, the 15 hit lattices), walks 1617 s -> 781 s; with --prune-sat --free-skip --direct-skip --enum-cols: maxdrops and hit lattices equal, 228 s.  mid5_all and mid6_all lines get --enum-cols; both restarted right after their next checkpoints.
2026-12-13 06:10 UTC: --enum-cols on mid6's 51111|4311 (level g: 6692 of 10592 columns): ~380 subsets/h (168 at 05:43 -> 296 at 06:03) instead of ~165/h; mid5 (restarted 05:38 at 5067, its free check redone once more) at 6149 at 06:04, in level 1.  555's 15-member target at 61441 and dir1's 5211|32211 at 63491 of ~65550, both in the last level-1 branches.
2026-12-13 07:00 UTC: finished, all maxdrop 0, mirrors SKIPPED: 555 33111|3222 (15 members, size 3508; full sum 3500 on both ranks at both levels; equal members at level g [621]=[63] [531]=[63] [432]=[63] [5211]=[522] [4311]=[522]): 65564 tested (every subset), 18378 s with its build (~1.5 h) — ~4 h of walking for 2 x 32767 subsets; mid5 6111|42111 (13 members, 1 free, core of 12, size 6680): 8219 tested, 2748 s in part 12 (--enum-cols); mid5 54|4311 (13, 6680), 54|432 (13, 6724), 531|51111 (12, 6940): direct, 471-566 s.  mid6 51111|4311 at 624 at 06:55 (~380/h with --enum-cols); dir1 5211|32211 at 65027 of ~65550.
2026-12-13 07:50 UTC: dir1 5211|32211 (15 members, size 3788; full sum 3750 on both ranks at both levels) done ~07:10: 65567 tested (every subset), maxdrop 0, 23375 s in part 13 (was at 9701 after ~23 h of walking under the old code; equal members [711]=[72] [5211]=[531] [4221]=[432] at level g, only [711]=[72] at level 1, so level 1 was the slower half).  mid5 522|33111 (11 members, size 7172) direct, maxdrop 0, 1182 s, 33111|522 SKIPPED.  mid6 51111|4311 at 954 at 07:46.
2026-12-13 08:45 UTC: mid5 6111|4221 (12 members, size 7196; 6 free, full sum 6828, deficiency 360, core 711 621 6111 531 5211 4311): 150 tested, maxdrop 0, 1973 s; 4221|6111 SKIPPED.  555's next target (size 3608) walking (2820 at 08:35); dir1 building target 5 of 11; mid6 51111|4311 at 1232 at 08:31 (~370/h).
2026-12-13 10:25 UTC: mid5 51111|42111 (14 members, size 7358; full sum 2273 / 1725 at levels g / 1, flat; equal members [621]=[63] at level g): 32796 tested (every subset), maxdrop 0, 5511 s with --enum-cols; 42111|51111 SKIPPED.  555's target of size 3608 (equal members [5211]=[531] [432]=[531] [4311]=[531] at level g) at 15361 at 10:21; dir1 target 5 (size 3788, full sum 3725 flat) at 57346 at 10:17; mid6 51111|4311 at 1917 at 10:13.
2026-12-13 10:55 UTC: d9_555_B_p5_mid2_all done at 10:48 (part 14, 36538 s; its last targets 4311|22221 (13 members, 16408
tested) and 711|3222 (5 members, 8 tested), maxdrop 0; 14 targets in all, 8 walked (311527 subsets), 6 mirrors skipped; no
separation).  Every subset is now done for all lam_1 >= 4 5x5x5 targets of size <= 4000.  The freed core: a different
flattening rather than the next 5x5x5 band (4000..5000 built its 16-member targets at 7.8-8.45 GB, too much beside the three
running jobs' 9.5 GB): family D (family B with --aux 2, Y = C^2 shared on the target side), until now only on 4x5x5 dir 0
(d9_455_dir0_B), queued for 5x5x5 (d9_555_D) and 4x5x5 dir 1 (d9_455_dir1_D), sources lam_1 >= 7, --allsub 3, sizes <= 6000 at
aux 2, --direct-skip.  Check for --skip-mirror at aux 2: all 141 mirror pairs among the 304 aux-2 lattices of d9_455_dir0_B have
equal members, sizes, tested, maxdrop, singles and named values.  d9_555_D started 10:56 (new cache *_ax2_srca3d7b922, registered
in cache_gc.py); cache_gc freed 3.4 GB (the finished 3000..4000 5x5x5 targets), 48 GB free.
2026-12-13 15:45 UTC: d9_555_D (family D, 5x5x5) done at 15:36 (16928 s): 98 lattices (sizes 58..5783 at aux 2; 17 with 3
members; 52 direct on rank 9), 92 mirrors skipped, 356 subsets, maxdrop 0 everywhere, no separation; peak RSS 1.42 GB.  It
skipped 114 targets above size 6000 at aux 2 (6308..22063: 23 in 6000..9000, 47 in 9000..12000, 36 in 12000..16000, 8 above).
d9_455_dir1_D started at 15:36 on its core.  Queued after it: d9_555_D_mid (aux 2, sizes 6000..9000, @2.5: RSS ~size^1.6 as in
the aux-1 big job gives ~2.9 GB at 9000).
2026-12-13 21:35 UTC: d9_455_dir1_D (family D, 4x5x5 dir 1) done at 21:29 (21190 s): 160 lattices (sizes 33..5783 at aux 2; 29
with 3 members; 87 direct on rank 8), 624 subsets, maxdrop 0 everywhere, no separation; peak RSS 1.39 GB.  Skipped above size
6000 at aux 2: 82 targets (6008..22063: 15 in 6000..9000, 33 in 9000..12000, 28 in 12000..16000, 6 above).  d9_555_D_mid
(aux 2, 5x5x5, 6000..9000) started at 21:30 on its core; d9_455_dir1_D_mid (aux 2, dir 1, 6000..9000, @2.5) queued after it.
2026-12-13 23:13 UTC: dir1 mid2_all target 5 4221|42111 (16 members, size 3788) done ~22:56 in part 13: 131104 tested (every
subset at both levels), maxdrop 0, 56764 s; equal members at level g [711]=[72] [5211]=[531] [4311]=[432] [4221]=[432], none at
level 1.  Target 6 of 11 3222|5211 building.  d9_555_D_mid: 7 lattices of size 7323..8258 (maxdrop 0), peak RSS 2.64 GB (hint 2.5).
2026-12-14 01:45 UTC: d9_555_D_mid (family D, 5x5x5, aux-2 sizes 6000..9000) done at 01:35 (14722 s): 15 lattices of size
6308..8258 (3 members each; 12 direct on rank 9), 8 mirrors, 114 subsets, maxdrop 0, no separation; peak RSS 2.64 GB (1.42 GB at
5783: ~size^1.74, so ~5 GB at 12000).  d9_455_dir1_D_mid started 01:35.  Queued next (next-free-core fillers, @1.5): family E
(reshaped single components: generic Psi in M^* (x) X^* (x) Y, every k x l grid with 2 <= k, l <= g and <= 4e7 entries; so far only
dir 0 with lam_1 >= 7) for 5x5x5, dir 1 and dir 0, sources lam_1 >= 6, --no-cache-write; smoke test 3 6 3,4 --fam E finds the
known reshaped rank-3-vs-4 separations.  Then d9_555_D_mid2 (aux 2, 9000..12000, @5) when memory allows.
2026-12-14 02:25 UTC: d9_455_dir0_B_p5_mid5_all done at 02:18 (part 12, 74350 s; its last walked target 42111|3222, 14 members,
size 7358, took 58397 s; the remaining targets were direct on rank 8 or mirrors): 57 targets, 30 walked (169773 subsets), 27 mirrors,
maxdrop 0, no separation.  Every subset is now done for all lam_1 >= 4 dir-0 targets of size <= 8000.  d9_555_E (family E, 5x5x5,
lam_1 >= 6: 1764 ordered components, those with g >= 2 tested) started 02:18 on the freed core; its first component
((6,1,1,1), (3,2,2,1,1), (2,2,2,2,1)) g=2: 2x2 450/450 in 94 s (flattenings included).
2026-12-14 03:30 UTC: finished, all maxdrop 0: mid6 51111|4311 (13 members, size 10592; 16413 tested = every subset, 76022 s in
all; earlier notes called it 5111|4311, corrected), dir1 3222|5211 (14 members, 32794 tested, 15970 s; equal members at level g
[4311]=[432]) and 711|3222 (5 members, 71 tested, 360 s).  mid6: 31 of its 36 targets done or skipped, 51111|4221 building; dir1:
target 8 of 11 3222|711 building.  d9_555_E: 48 components with g >= 2 (up to g = 4; 4x4 grids of the largest ones above --emax
skipped), all with equal dims on ranks 9 and 10.

2026-12-14 04:25 UTC: finished, all maxdrop 0: dir1 3222|711 (5 members, 71 tested, 385 s) and 6111|51111 (16 members, 131095
tested = every subset; equal members at level full [72]=[711]=[63]=[54]=[441]=[81], [531]=[5211]=[4311]=[621]).  dir1: target 10
of 11 6111|3222 building.  d9_555_E: 65 components with g >= 2 (42, 15, 7, 1 with g = 2, 3, 4, 6), all grids equal on ranks 9
and 10.  d9_455_dir1_D_mid: 14 of 15 lattices, maxdrop 0.

2026-12-14 04:40 UTC: d9_455_dir1_D_mid (family D, dir 1, aux-2 sizes 6000..9000) done at 04:36 (10866 s, peak 2.67 GB): 15
lattices of size 6008..8258, 13 direct on rank 8, 114 subsets, maxdrop 0.  d9_455_dir1_E started 04:37.  Queued
d9_455_dir1_D_mid2 (aux 2, dir 1, 9000..12000, 33 targets) after d9_555_D_mid2.

2026-12-14 05:20 UTC: dir1 6111|3222 done (10 members, 2064 tested, 3599 s, maxdrop 0); its last target (11 of 11) building.
Family E, all grids equal on both ranks: d9_555_E 79 components with g >= 2 (54, 15, 7, 3 with g = 2, 3, 4, 6), d9_455_dir1_E
48 (26, 15, 1, 4, 2 with g = 2..6).  mid6 51111|4221: 475 subsets walked, maxdrop 0.

2026-12-14 06:10 UTC: no change in outcome (maxdrop 0, all family-E grids equal).  dir1: last target 3222|441 walked, 6146
subsets by 06:02; mid6 51111|4221: 799; d9_555_E 93 components with g >= 2, d9_455_dir1_E 72.

2026-12-14 07:00 UTC: no change in outcome.  dir1 3222|441: 8193 subsets by 06:49; mid6 51111|4221: 1116; d9_555_E 99
components with g >= 2, d9_455_dir1_E 84; all maxdrop 0 / all grids equal.

2026-12-14 07:50 UTC: no change in outcome.  dir1 3222|441: 15873 subsets by 07:48; mid6 51111|4221: 1438; d9_555_E 108
components with g >= 2, d9_455_dir1_E 99; all maxdrop 0 / all grids equal.

2026-12-14 08:15 UTC: d9_455_dir1_B_p5_mid2_all done at 08:09 (part 13, 113261 s; its last target 3222|441, 13 members, 16407
tested, 11145 s, maxdrop 0; 11 targets, 642401 subsets in all; no separation).  Every subset is now done for all lam_1 >= 4
targets of size <= 4000 in all three settings.  d9_455_dir0_E_p3 started 08:09 in the freed slot.  Queued the next band,
every subset at 4000..5000 (d9_455_dir1_B_p5_mid3_all and d9_555_B_p5_mid3_all, @9: the maxsub-3 runs built their 16-member
targets at 7.8-8.45 GB), after the aux-2 bands and before the big jobs; cache_gc protects their band.

2026-12-14 08:45 UTC: no change in outcome.  Family E (all grids equal on both ranks): d9_555_E 129 components with g >= 2,
d9_455_dir1_E 114, d9_455_dir0_E_p3 148 (31 min).  mid6 51111|4221: 1764 subsets by 08:32, maxdrop 0.

2026-12-14 09:35 UTC: no change in outcome.  Family E, every grid tested equal on both ranks: d9_555_E 168 components with
g >= 2 (281 grids tested, 202 skipped as above --emax 4e7 entries, in 79 components: the 5x5x5 components are large),
d9_455_dir1_E 136 (444 tested, 191 skipped; g up to 10: ((6,2,1), (3,3,2,1), (3,2,2,1,1)), dims 2625 x 900, every 2 x l
grid with l >= 5 at 4290), d9_455_dir0_E_p3 244 (781 tested, none skipped).  The skipped grids are a candidate follow-up
(a larger --emax once the jobs end).  mid6 51111|4221: 2087 subsets by 09:23.

2026-12-14 10:25 UTC: no change in outcome.  Family E: d9_555_E 173 components (284 grids tested, 242 skipped),
d9_455_dir1_E 162 (460 / 273), d9_455_dir0_E_p3 321 (1143 / 0); every tested grid equal on both ranks.  mid6 51111|4221: 2370.

2026-12-14 11:15 UTC: no change in outcome.  Family E: d9_555_E 228 components (295 grids tested, 507 skipped: its larger
components now skip every grid), d9_455_dir1_E 173 (471 / 387), d9_455_dir0_E_p3 400 (1390 / 0); every tested grid equal.
mid6 51111|4221: 2700.

2026-12-14 11:45 UTC: d9_555_E (family E, 5x5x5, sources lam_1 >= 6) done at 11:32 (33210 s): 933 components with g >= 2,
299 grids tested, all equal on ranks 9 and 10 (no separation), but 11663 grids skipped as above --emax 4e7: 803 components
had no grid tested.  The sampled matrix of a k x l grid is (k N1) x (l K) with K the family-B column sample of the target
(up to ~10^5 for 5x5x5), while exactness needs only min(n23, k n1) + EXTRA columns per block (Context.exact), and
compressed_rank then multiplies the columns down to that anyway.  Next: an opt-in family-E variant that evaluates the
flattenings at only that many target sample points (the same points, sliced), to test the skipped grids.
d9_555_D_mid2 (family D, aux 2, 9000..12000) started 11:32 in the freed slot.

2026-12-14 12:00 UTC: **`--etrim`** (comb_search, opt-in; combflat Context.trim_sizes / flats_trim / grid_rank_trim_one).
Family E on trimmed samples: a k x l grid gets min(n1, l n23) + EXTRA source points per row block and min(n23, k n1) +
EXTRA target points per column block (the first ones of the same shared samples, so the same values and the same
exactness condition as Context.exact), and emax applies to that matrix.  Rank by rank: an exact grid at its bound
min(k n1, l n23) on one tensor rank keeps it on the higher ones (semicontinuity), so it is not recomputed; a grid at full
row rank k n1 forces every k x l', l' > l, and one at full column rank l n23 every k' x l, k' > k (a generic Psi restricted
to fewer columns of Y / rows of X gives a block): reported as a/b(sat), inside or beyond emax.  Checks: 3 6 3,4 --fam E
gives the same 80 grid values (16 of them now (sat)) and the same 39 separations as without it; 6 d = 9 components
(4 tested by d9_555_E / d9_455_dir1_E with rows trimmed, 2 with columns trimmed, K 2408 / 3158 -> 1128) give the logged
values.  Timing: ((6,2,1), (7,2), (7,2)) (g = 2, N1 2633, K 16468; skipped by d9_555_E) 2 x 2 on 2633 x 5258 samples:
flattenings 26 s, ranks 114 s, peak RSS 1.5 GB; 5250/5250 = its bound 2 n1.  Every 2 x 2 grid of the lam_1 >= 6 components
of 5x5x5 and of 4x5x5 dir 1 is <= 5.6e7 entries trimmed.  Queued first: d9_555_E_trim and d9_455_dir1_E_trim (--emax 6e7).

2026-12-14 12:10 UTC: no change in outcome.  d9_555_D_mid2: 3 aux-2 lattices of size 9458..10508 (3 members, 18 subsets
each), maxdrop 0.  d9_455_dir1_E 214 components (483 grids tested, 655 skipped), d9_455_dir0_E_p3 427 (1765, none
skipped), all equal.  mid6 51111|4221: 3011.

2026-12-14 13:00 UTC: no change in outcome.  d9_555_D_mid2: 6 lattices, maxdrop 0.  d9_455_dir1_E 238 of 727 components
(489 grids tested, 880 skipped; the remaining components skip every grid), d9_455_dir0_E_p3 480 (1961, none skipped), all
equal.  mid6 51111|4221: 3351.  The E_trim jobs wait for a slot.

2026-12-14 13:50 UTC: no change in outcome.  d9_555_D_mid2: 8 lattices, maxdrop 0.  d9_455_dir1_E 387 of 727 components (493
grids tested, 1616 skipped), d9_455_dir0_E_p3 524 (2273, none skipped), all equal.  mid6 51111|4221: 3649.

2026-12-14 14:05 UTC: d9_455_dir1_E done at 14:00 (33773 s): 727 components with g >= 2, 494 grids tested, all equal on
ranks 8 and 9 (no separation), 8826 skipped by --emax 4e7 (577 components without a tested grid).  The freed slot stayed
idle: 11.0 of 13.5 GB reserved (hints mid6 4.5, d9_555_D_mid2 5, d9_455_dir0_E_p3 1.5) left too little for the E_trim
hint 3; lowered to 2.5 (measured 1.5 GB for a g = 2 component; 16 GB physical, ~10 GB available), and d9_555_E_trim
started at 14:01.

2026-12-14 14:40 UTC: no change in outcome.  d9_555_E_trim: 47 components in 37 min (88 grids computed, 56 (sat), none
skipped; e.g. ((6,1,1,1), (4,2,1,1,1), (3,3,1,1,1)) g = 4: all 9 grids, 3 of them forced), values equal to d9_555_E where
both have them, RSS 0.4 GB.  d9_555_D_mid2: 10 lattices, maxdrop 0.  d9_455_dir0_E_p3 557 components (2606 grids, 8
skipped).  mid6 51111|4221: 3921.

2026-12-14 15:30 UTC: no change in outcome.  d9_555_E_trim: 78 of 933 components (155 grids computed, 71 (sat), 1 skipped),
agreeing with d9_555_E on all 227 common grids, 18 grids newly covered so far, RSS 1.2 GB.  d9_555_D_mid2: 12 lattices,
maxdrop 0.  d9_455_dir0_E_p3 591 components (2768 grids, 24 skipped).  mid6 51111|4221: 4252.

2026-12-14 16:25 UTC: no change in outcome.  d9_555_E_trim 99 of 933 components (195 computed, 81 (sat), 2 skipped; 32
2026-12-14 17:15 UTC: no change in outcome.  d9_555_E_trim 107 of 933 components (221 computed, 83 (sat), 10 skipped; 46 newly covered, 0 mismatches with d9_555_E on 314 common grids); d9_555_D_mid2 15 lattices, maxdrop 0; d9_455_dir0_E_p3 647 components (3142 grids, 42 skipped); mid6 51111|4221: 4849.
2026-12-14 18:05 UTC: no change in outcome.  d9_555_E_trim 130 of 933 components (256 computed, 87 (sat), 15 skipped; 78 newly covered, 0 mismatches with d9_555_E on 358 common grids); d9_555_D_mid2 17 lattices, maxdrop 0; d9_455_dir0_E_p3 668 components (3292 grids, 48 skipped); mid6 51111|4221: 5149.
2026-12-14 18:55 UTC: no change in outcome.  d9_555_E_trim 142 of 933 components (283 computed, 91 (sat), 26 skipped; 101 newly covered, 0 mismatches with d9_555_E on 400 common grids; RSS 2.1 GB); d9_555_D_mid2 18 lattices, maxdrop 0; d9_455_dir0_E_p3 685 components (3379 grids, 50 skipped); mid6 51111|4221: 5452.
2026-12-14 19:45 UTC: no change in outcome.  d9_555_E_trim 171 of 933 components (336 computed, 126 (sat), 54 skipped; 179 newly covered, 0 mismatches with d9_555_E on 516 common grids); its skips are the larger grids of components with n1, n23 ~ 2500..3500 (e.g. 3x3 of ((6,2,1),(3,3,1,1,1),(5,1,1,1,1)): trimmed matrix 7875 x 10500 = 8.3e7 > emax 6e7); a later pass with emax ~1.2e8 once memory frees up would cover most of them.  d9_555_D_mid2 19 lattices, maxdrop 0; d9_455_dir0_E_p3 701 components (3478 grids, 64 skipped); mid6 51111|4221: 5775.
2026-12-14 20:40 UTC: no change in outcome.  d9_555_E_trim 185 of 933 components (366 computed, 165 (sat), 66 skipped; 243 newly covered, 0 mismatches with d9_555_E on 597 common grids); d9_555_D_mid2 21 lattices, maxdrop 0; d9_455_dir0_E_p3 714 components (3712 grids, 180 skipped); mid6 51111|4221: 6146.
2026-12-14 21:30 UTC: no change in outcome.  d9_555_E_trim 202 of 933 components (391 computed, 181 (sat), 66 skipped; 284 newly covered, 0 mismatches with d9_555_E on 638 common grids); d9_555_D_mid2 22 lattices, maxdrop 0 (RSS 4.6 GB); d9_455_dir0_E_p3 729 components (3890 grids, 237 skipped); mid6 51111|4221: 6427.
2026-12-14 22:20 UTC: **d9_555_D_mid2 finished 22:12: no separation** (family D = family B with aux 2, 5x5x5, aux-2 size 9000..12000: 24 lattices of size 9458..11338, 3 members each, 16 direct on rank 9, 255 subsets, 23 mirrors skipped, largest drop 0; 38398 s, peak RSS 4.59 GB).  Family D is now done for every 5x5x5 target of aux-2 size <= 12000; queued d9_555_D_mid3 (12000..16000, @8.5: the peak RSS grows ~size^1.74, 2.64 GB at 8258, 4.59 GB at 11338) after d9_455_dir1_D_mid2, with a cache_gc entry.  The runner started d9_455_dir1_E_trim at 22:12 (1390 ordered components, sources lam_1 >= 6; 17 done by 22:14, all equal).  d9_555_E_trim 212 of 933 components (401 computed, 181 (sat), 66 skipped); d9_455_dir0_E_p3 746 components (4000 grids, 283 skipped); mid6 51111|4221: 6658.
2026-12-14 23:15 UTC: no change in outcome.  d9_555_E_trim 228 of 933 components (434 computed, 210 (sat), 158 skipped; 349 newly covered, 0 mismatches on 802 common grids); d9_455_dir1_E_trim 72 components (189 computed, 100 (sat), 0 skipped; 0 mismatches with d9_455_dir1_E on 289 common grids); d9_455_dir0_E_p3 765 components (4143 grids, 365 skipped); mid6 51111|4221: 7018.
2026-12-15 00:05 UTC: no change in outcome.  d9_555_E_trim 247 of 933 components (457 computed, 223 (sat), 196 skipped; 384 newly covered, 0 mismatches on 876 common grids); d9_455_dir1_E_trim 114 components (259 computed, 129 (sat), 0 skipped; 22 newly covered, 0 mismatches on 388 common grids); d9_455_dir0_E_p3 776 components (4234 grids, 428 skipped); mid6 51111|4221: 7348.
2026-12-15 00:55 UTC: no change in outcome.  d9_555_E_trim 263 of 933 components (483 computed, 243 (sat), 228 skipped; 430 newly covered, 0 mismatches on 954 common grids); d9_455_dir1_E_trim 125 components (308 computed, 179 (sat), 18 skipped; 73 newly covered, 0 mismatches on 505 common grids); d9_455_dir0_E_p3 792 components (4362 grids, 544 skipped); mid6 51111|4221: 7682.
2026-12-15 01:20 UTC: container restart at ~01:14 (no checkpoint .tmp files left); runner and memlog restarted at 01:14 and all four jobs resumed: mid6 part 10 from its checkpoint (7836 subsets of 51111|4221), d9_455_dir0_E_p3 / d9_555_E_trim / d9_455_dir1_E_trim as part 2 (801 / 283 / 135 components already done).  No change in outcome.
2026-12-15 01:45 UTC: no change in outcome.  d9_555_E_trim 293 of 933 components (550 computed, 376 (sat), 343 skipped; 627 newly covered, 0 mismatches on 1269 common grids); d9_455_dir1_E_trim 144 components (362 computed, 249 (sat), 60 skipped; 157 newly covered, 0 mismatches on 671 common grids); d9_455_dir0_E_p3 810 components (4460 grids, 628 skipped); mid6 51111|4221: 8068.
2026-12-15 02:40 UTC: no change in outcome.  d9_555_E_trim 323 of 933 components (584 computed, 396 (sat), 343 skipped; 681 newly covered, 0 mismatches on 1323 common grids); d9_455_dir1_E_trim 171 components (406 computed, 275 (sat), 92 skipped; 218 newly covered, 0 mismatches on 773 common grids); d9_455_dir0_E_p3 822 components (4563 grids, 797 skipped); mid6 51111|4221: 10637.
2026-12-15 03:30 UTC: no change in outcome.  mid6 (d9_455_dir0_B_p5_mid6_all): target 51111|4221 (13 members, size 10592) done ~03:15, 16411 subsets, maxdrop 0; mirrors 4311|51111 and 4221|51111 skipped; 34 of 36 targets done or skipped, the last (531|32211) being built.  d9_555_E_trim 343 of 933 components (610 computed, 423 (sat), 349 skipped; 734 newly covered, 0 mismatches on 1382 common grids); d9_455_dir1_E_trim 191 components (459 computed, 371 (sat), 143 skipped; 353 newly covered, 0 mismatches on 973 common grids); d9_455_dir0_E_p3 830 components (4667 grids, 1108 skipped).
2026-12-15 04:05 UTC: **d9_455_dir0_B_p5_mid6_all finished 03:58: no separation** (dir 0, sources lam_1 >= 4, every subset at the levels 1 and g, the 36 targets of size 8000..11000: 19 walked (11..14 members), 17 mirrors skipped, 57926 subsets, largest drop 0; the last target 531|32211 (11 members, size 10616) took 23 subsets; started 12-10 20:10, 10 parts).  With _all, _mid_all .. _mid5_all: every subset of every lam_1 >= 4 dir-0 target of size <= 11000 is done.  The runner started d9_455_dir1_D_mid2 (family D, dir 1, aux 2, 9000..12000) at 03:58.  E jobs: d9_555_E_trim 350 of 933 (623 computed, 448 (sat), 351 skipped; 772 newly covered, 0 mismatches on 1422 common grids); d9_455_dir1_E_trim 201 (469 computed, 372 (sat), 153 skipped; 364 newly covered, 0 mismatches on 994); d9_455_dir0_E_p3 837 (4707 grids, 1206 skipped).
2026-12-15 04:20 UTC: queued d9_455_dir0_E_trim (family E with --etrim, 4x5x5 dir 0, sources lam_1 >= 6, emax 6e7, @2.5) before d9_555_D_mid3: d9_455_dir0_E_p3 (no --etrim) has skipped 1242 grids by --emax so far (841 components), and d9_555_D_mid3 (@8.5) cannot start next to d9_455_dir1_D_mid2 (5) and the two E_trim jobs (2.5 each), so the next free slot would otherwise idle.  No change in outcome (d9_555_E_trim 353, d9_455_dir1_E_trim 205, d9_455_dir0_E_p3 841 components; all equal).
2026-12-15 05:10 UTC: no change in outcome.  d9_555_E_trim 368 of 933 components (641 computed, 454 (sat), 411 skipped; 796 newly covered, 0 mismatches on 1506 common grids); d9_455_dir1_E_trim 228 (516 computed, 457 (sat), 322 skipped; 485 newly covered, 0 mismatches on 1295); d9_455_dir0_E_p3 850 (4748 grids, 1359 skipped); d9_455_dir1_D_mid2 building its first lattice (RSS 4.3 GB).
2026-12-15 06:00 UTC: no change in outcome.  d9_555_E_trim 385 of 933 components (658 computed, 454 (sat), 411 skipped; 813 newly covered, 0 mismatches on 1523 common grids); d9_455_dir1_E_trim 244 (544 computed, 499 (sat), 376 skipped; 553 newly covered, 0 mismatches on 1419); d9_455_dir0_E_p3 858 (4772 grids, 1463 skipped); d9_455_dir1_D_mid2 3 lattices, maxdrop 0.
2026-12-15 06:55 UTC: no change in outcome.  d9_555_E_trim 400 of 933 components (683 computed, 486 (sat), 431 skipped; 870 newly covered, 0 mismatches on 1600 common grids); d9_455_dir1_E_trim 265 (583 computed, 539 (sat), 463 skipped; 630 newly covered, 0 mismatches on 1585); d9_455_dir0_E_p3 866 (4825 grids, 1718 skipped); d9_455_dir1_D_mid2 5 lattices, maxdrop 0.
2026-12-15 07:45 UTC: no change in outcome.  d9_555_E_trim 410 of 933 components (693 computed, 496 (sat), 451 skipped; 890 newly covered, 0 mismatches on 1640 common grids); d9_455_dir1_E_trim 287 (611 computed, 576 (sat), 512 skipped; 694 newly covered, 0 mismatches on 1699); d9_455_dir0_E_p3 871 (4885 grids, 1978 skipped); d9_455_dir1_D_mid2 8 lattices, maxdrop 0.
2026-12-15 08:35 UTC: no change in outcome.  d9_555_E_trim 424 of 933 components (707 computed, 502 (sat), 463 skipped; 910 newly covered, 0 mismatches on 1672 common grids); d9_455_dir1_E_trim 324 (648 computed, 582 (sat), 530 skipped; 737 newly covered, 0 mismatches on 1760); d9_455_dir0_E_p3 876 (4918 grids, 2139 skipped); d9_455_dir1_D_mid2 11 lattices, maxdrop 0.
2026-12-15 09:25 UTC: no change in outcome.  d9_555_E_trim 433 of 933 components (722 computed, 526 (sat), 559 skipped; 949 newly covered, 0 mismatches on 1807 common grids); d9_455_dir1_E_trim 351 (683 computed, 618 (sat), 566 skipped; 808 newly covered, 0 mismatches on 1867); d9_455_dir0_E_p3 885 (4975 grids, 2541 skipped); d9_455_dir1_D_mid2 13 lattices, maxdrop 0.
2026-12-15 10:15 UTC: no change in outcome.  d9_555_E_trim 444 of 933 components (733 computed, 526 (sat), 559 skipped; 960 newly covered, 0 mismatches on 1818 common grids); d9_455_dir1_E_trim 374 (717 computed, 666 (sat), 607 skipped; 890 newly covered, 0 mismatches on 1990); d9_455_dir0_E_p3 895 (5005 grids, 2887 skipped); d9_455_dir1_D_mid2 16 lattices, maxdrop 0.
2026-12-15 11:05 UTC: no change in outcome.  d9_555_E_trim 456 of 933 components (749 computed, 540 (sat), 563 skipped; 990 newly covered, 0 mismatches on 1852 common grids); d9_455_dir1_E_trim 390 (749 computed, 753 (sat), 730 skipped; 1008 newly covered, 0 mismatches on 2232); d9_455_dir0_E_p3 901 (5035 grids, 3298 skipped); d9_455_dir1_D_mid2 19 lattices, maxdrop 0.
2026-12-15 12:00 UTC: no change in outcome.  d9_555_E_trim 471 of 933 components (764 computed, 553 (sat), 589 skipped; 1018 newly covered, 0 mismatches on 1906 common grids); d9_455_dir1_E_trim 417 (788 computed, 818 (sat), 770 skipped; 1112 newly covered, 0 mismatches on 2376); d9_455_dir0_E_p3 906 (5064 grids, 3750 skipped); d9_455_dir1_D_mid2 20 lattices, maxdrop 0.
2026-12-15 12:50 UTC: no change in outcome.  d9_555_E_trim 489 of 933 components (794 computed, 606 (sat), 599 skipped; 1101 newly covered, 0 mismatches on 1999 common grids); d9_455_dir1_E_trim 438 (815 computed, 870 (sat), 790 skipped; 1191 newly covered, 0 mismatches on 2475); d9_455_dir0_E_p3 911 (5094 grids, 4220 skipped); d9_455_dir1_D_mid2 22 lattices, maxdrop 0.
2026-12-15 13:40 UTC: no change in outcome.  d9_555_E_trim 502 of 933 components (807 computed, 612 (sat), 611 skipped; 1120 newly covered, 0 mismatches on 2030 common grids); d9_455_dir1_E_trim 468 (873 computed, 994 (sat), 870 skipped; 1373 newly covered, 0 mismatches on 2737); d9_455_dir0_E_p3 913 (5106 grids, 4408 skipped); d9_455_dir1_D_mid2 24 lattices, maxdrop 0.
2026-12-15 14:30 UTC: no change in outcome.  d9_555_E_trim 514 of 933 components (819 computed, 618 (sat), 737 skipped; 1138 newly covered, 0 mismatches on 2174 common grids); d9_455_dir1_E_trim 486 (903 computed, 1061 (sat), 989 skipped; 1470 newly covered, 0 mismatches on 2953); d9_455_dir0_E_p3 915 (5118 grids, 4596 skipped); d9_455_dir1_D_mid2 25 lattices, maxdrop 0.
2026-12-15 15:20 UTC: no change in outcome.  d9_555_E_trim 531 of 933 components (854 computed, 690 (sat), 836 skipped; 1245 newly covered, 0 mismatches on 2380 common grids); d9_455_dir1_E_trim 515 (958 computed, 1190 (sat), 1042 skipped; 1654 newly covered, 0 mismatches on 3190); d9_455_dir0_E_p3 917 (5125 grids, 4725 skipped); d9_455_dir1_D_mid2 27 lattices, maxdrop 0.
2026-12-15 16:15 UTC: no change in outcome.  d9_555_E_trim 540 of 933 components (863 computed, 690 (sat), 866 skipped; 1254 newly covered, 0 mismatches on 2419 common grids); d9_455_dir1_E_trim 525 (972 computed, 1226 (sat), 1090 skipped; 1704 newly covered, 0 mismatches on 3288); d9_455_dir0_E_p3 920 (5136 grids, 4992 skipped); d9_455_dir1_D_mid2 28 lattices, maxdrop 0.
2026-12-15 17:05 UTC: no change in outcome. 555 E_trim 558/933 components, 455 dir1 E_trim 550, 455 dir0 E_p3 924/933, 455 dir1 D_mid2 30 lattices; every grid a=b, maxdrop 0, 0 mismatches with the earlier E runs.
2026-12-15 17:56 UTC: no change in outcome. 555 E_trim 563/933 components, 455 dir1 E_trim 571, 455 dir0 E_p3 927/933, 455 dir1 D_mid2 31 lattices; every grid a=b, maxdrop 0, 0 mismatches with the earlier E runs.
2026-12-15 19:00 UTC: **d9_455_dir1_D_mid2 finished 18:46: no separation** (family D = family B with aux 2, 4x5x5 dir 1, aux-2 size 9000..12000: 33 lattices of size 9798..11338, 3 members each, 28 direct on rank 8, 5 walked (3321|3321 27 subsets; 5211|51111, 6111|5211, 5211|6111, 4221|522 18 each), 294 subsets, largest drop 0; 53248 s, peak RSS ~4.6 GB).  Family D is now done for every dir-1 target of aux-2 size <= 12000.  The runner started d9_455_dir0_E_trim at 18:46 (25 components by 18:47, all equal, 0 mismatches with d9_455_dir0_E_p3).  Queued d9_455_dir1_D_mid3 (dir 1, 12000..16000, 28 targets, @8.5 by the size^1.74 growth; cache_gc entry added) after d9_555_D_mid3.  Both @8.5 jobs wait until the E_trim jobs (2.5 GB each) free memory, so to use the slot d9_455_dir0_E_p3 frees I queued d9_455_dir0_E_p5: family E with the wider sources lam_1 >= 4 (pattern:5: 14 sources, 5147 ordered components against 1764 for pattern:3), 4x5x5 dir 0, @1.5, skipping the 929 components d9_455_dir0_E_p3 did.  For that, comb_search's --resume is now repeatable (the lists are joined), so a job line can name another job's logs and the runner still adds its own parts.  Other jobs: d9_555_E_trim 582 of 933 components (928 computed, 789 (sat), 943 skipped; 0 mismatches on 2660), d9_455_dir1_E_trim 585 (1064 computed, 1409 (sat), 1321 skipped; 0 mismatches on 3794), d9_455_dir0_E_p3 929 of 933 (5177 grids, 6159 skipped); all equal.
2026-12-15 19:45 UTC: no change in outcome.  d9_555_E_trim 603 of 933 components (1001 computed, 1043 (sat), 959 skipped; 1745 newly covered, 0 mismatches on 3003 common grids); d9_455_dir1_E_trim 590 (1069 computed, 1431 (sat), 1479 skipped; 2006 newly covered, 0 mismatches on 3979); d9_455_dir0_E_p3 932 of 933 (5186 grids, 6607 skipped); d9_455_dir0_E_trim 474 (871 computed, 1062 (sat); 0 mismatches on 1933, none newly covered yet); all equal.
2026-12-15 19:55 UTC: **d9_455_dir0_E_p3 finished 19:51: no separation** (family E, 4x5x5 dir 0, sources lam_1 >= 6: 933 components with g >= 2 (g = 2..14), 5189 grids tested, all equal on ranks 8 and 9; 6773 grids skipped above --emax 4e7, every component with at least one tested grid (671 complete, 262 partly); started 12-14 08:09, two parts, ~35 h, RSS <= 1.2 GB).  Its skipped grids are being re-run by d9_455_dir0_E_trim (--etrim).  The runner started d9_455_dir0_E_p5 at 19:51 in its slot (sources lam_1 >= 4, 14 sources, 5147 ordered components; 'resume: 933 components already done', so only the new sources' components are run).
2026-12-15 20:35 UTC: no change in outcome.  d9_455_dir0_E_p5 314 new components (1178 grids, none skipped yet); d9_555_E_trim 611 of 933 components (1017 computed, 1089 (sat), 981 skipped; 1807 newly covered, 0 mismatches on 3087 common grids); d9_455_dir1_E_trim 596 (1075 computed, 1456 (sat), 1649 skipped; 2037 newly covered, 0 mismatches on 4180); d9_455_dir0_E_trim 647 (1283 computed, 1901 (sat); 42 newly covered, 0 mismatches on 3184); all equal.
2026-12-15 21:25 UTC: no change in outcome.  d9_455_dir0_E_p5 486 new components (2370 grids, none skipped yet); d9_555_E_trim 618 of 933 components (1024 computed, 1103 (sat), 1023 skipped; 1828 newly covered, 0 mismatches on 3150 common grids); d9_455_dir1_E_trim 609 (1090 computed, 1494 (sat), 1781 skipped; 2090 newly covered, 0 mismatches on 4365); d9_455_dir0_E_trim 737 (1565 computed, 2641 (sat); 257 newly covered, 0 mismatches on 4206); all equal.
2026-12-15 22:16 UTC: no change in outcome.  d9_455_dir0_E_p5 635 new components (3714 grids, none skipped yet); d9_555_E_trim 633 of 933 components (1039 computed, 1111 (sat), 1045 skipped; 1851 newly covered, 0 mismatches on 3195 common grids); d9_455_dir1_E_trim 622 (1105 computed, 1527 (sat), 1881 skipped; 2138 newly covered, 0 mismatches on 4513); d9_455_dir0_E_trim 820 of 933 (1841 computed, 3447 (sat), 0 skipped; 749 newly covered, 0 mismatches on 5288); all equal.
2026-12-15 23:08 UTC: no change in outcome.  d9_455_dir0_E_p5 757 new components (5050 grids, none skipped yet); d9_555_E_trim 648 of 933 components (1060 computed, 1126 (sat), 1069 skipped; 1887 newly covered, 0 mismatches on 3255 common grids); d9_455_dir1_E_trim 641 (1124 computed, 1571 (sat), 2095 skipped; 2201 newly covered, 0 mismatches on 4790); d9_455_dir0_E_trim 861 of 933 (2046 computed, 4269 (sat), 34 skipped; 1524 newly covered, 0 mismatches on 6349); all equal.
2026-12-16 00:00 UTC: no change in outcome.  d9_455_dir0_E_p5 872 new components (6149 grids, none skipped yet); d9_555_E_trim 660 of 933 components (1089 computed, 1227 (sat), 1083 skipped; 2017 newly covered, 0 mismatches on 3399 common grids); d9_455_dir1_E_trim 652 (1137 computed, 1604 (sat), 2209 skipped; 2247 newly covered, 0 mismatches on 4950); d9_455_dir0_E_trim 886 of 933 (2224 computed, 5283 (sat), 34 skipped; 2529 newly covered, 0 mismatches on 7541); all equal.
2026-12-16 00:45 UTC: container restart at ~00:44 (no checkpoint temp files left); restarted the runner and memlog.sh.  All four jobs resumed from their logs: d9_455_dir0_E_p5 part 2 ('resume: 1868 components already done' = its own 935 plus the 933 of d9_455_dir0_E_p3, so the repeatable --resume works across a restart), d9_455_dir0_E_trim part 2 (907), d9_455_dir1_E_trim part 3 (656), d9_555_E_trim part 3 (670).  No change in outcome.
2026-12-16 00:50 UTC: no change in outcome.  d9_455_dir0_E_p5 940 new components (7490 grids, none skipped yet); d9_555_E_trim 670 of 933 components (1112 computed, 1295 (sat), 1149 skipped; 2108 newly covered, 0 mismatches on 3556 common grids); d9_455_dir1_E_trim 656 (1141 computed, 1624 (sat), 2351 skipped; 2271 newly covered, 0 mismatches on 5116); d9_455_dir0_E_trim 908 of 933 (2398 computed, 6582 (sat), 34 skipped; 3904 newly covered, 0 mismatches on 9014); all equal.
2026-12-16 01:41 UTC: no change in outcome.  d9_455_dir0_E_p5 1029 new components (8829 grids, none skipped yet); d9_555_E_trim 674 of 933 components (1120 computed, 1315 (sat), 1179 skipped; 2136 newly covered, 0 mismatches on 3614 common grids); d9_455_dir1_E_trim 662 (1147 computed, 1650 (sat), 2499 skipped; 2303 newly covered, 0 mismatches on 5296); d9_455_dir0_E_trim 920 of 933 (2512 computed, 7582 (sat), 34 skipped; 4958 newly covered, 0 mismatches on 10128); all equal.
2026-12-16 02:32 UTC: no change in outcome.  d9_455_dir0_E_p5 1081 new components (9957 grids, 6 skipped); d9_555_E_trim 687 of 933 components (1144 computed, 1337 (sat), 1185 skipped; 2182 newly covered, 0 mismatches on 3666 common grids); d9_455_dir1_E_trim 671 (1156 computed, 1686 (sat), 2755 skipped; 2348 newly covered, 0 mismatches on 5597); d9_455_dir0_E_trim 929 of 933 (2611 computed, 8605 (sat), 120 skipped; 6039 newly covered, 0 mismatches on 11336 = every grid d9_455_dir0_E_p3 computed); all equal.
2026-12-16 02:58 UTC: **d9_455_dir0_E_trim finished 02:50: no separation** (family E with --etrim --emax 6e7, 4x5x5 dir 0, sources lam_1 >= 6: the 933 components with g >= 2; of the 11962 grids 2655 computed and 9111 forced by saturation, all equal on ranks 8 and 9; 0 mismatches with d9_455_dir0_E_p3 on its 5189 computed grids, 6577 of its 6773 skipped grids newly covered, 196 grids in 9 components still above 6e7; started 12-15 18:46, two parts, ~8 h).  So for 4x5x5 dir 0 and sources lam_1 >= 6, every single-component k x l grid is now tested except 196.  Its slot could not take d9_555_D_mid3 (8.5 GB next to 6.5 GB of hints), so I queued d9_555_E_p5 before it and the runner started it at 02:51: family E with --etrim --emax 6e7 for 5x5x5 with the wider sources lam_1 >= 4 (pattern:5: 16 sources, 5947 ordered components), 'resume: 933 components already done' (the pattern:3 ones of d9_555_E, re-run by d9_555_E_trim).  Still open for later: the 196 dir-0 grids above 6e7 (would need a component filter, since --resume skips whole components).
2026-12-16 03:23 UTC: no change in outcome.  d9_555_E_p5 24 new components (34 computed, 28 (sat)); d9_455_dir0_E_p5 1140 new components (10991 grids, 6 skipped); d9_555_E_trim 701 of 933 components (1159 computed, 1353 (sat), 1241 skipped; 2213 newly covered, 0 mismatches on 3753 common grids); d9_455_dir1_E_trim 680 (1165 computed, 1719 (sat), 2917 skipped; 2390 newly covered, 0 mismatches on 5801); all equal.
2026-12-16 04:14 UTC: no change in outcome.  d9_555_E_p5 90 new components (143 computed, 128 (sat), none skipped); d9_455_dir0_E_p5 1187 new components (12072 grids, 6 skipped); d9_555_E_trim 707 of 933 components (1167 computed, 1371 (sat), 1305 skipped; 2239 newly covered, 0 mismatches on 3843 common grids); d9_455_dir1_E_trim 687 (1172 computed, 1748 (sat), 3075 skipped; 2426 newly covered, 0 mismatches on 5995); all equal.
2026-12-16 05:05 UTC: no change in outcome.  d9_555_E_p5 161 new components (332 computed, 672 (sat), none skipped); d9_455_dir0_E_p5 1222 new components (13126 grids, 84 skipped); d9_555_E_trim 712 of 933 components (1172 computed, 1386 (sat), 1365 skipped; 2259 newly covered, 0 mismatches on 3923 common grids); d9_455_dir1_E_trim 691 (1176 computed, 1768 (sat), 3205 skipped; 2450 newly covered, 0 mismatches on 6149); all equal.
2026-12-16 05:56 UTC: no change in outcome.  d9_555_E_p5 290 new components (599 computed, 1276 (sat), none skipped); d9_455_dir0_E_p5 1278 new components (13827 grids, 84 skipped); d9_555_E_trim 716 of 933 components (1176 computed, 1398 (sat), 1413 skipped; 2275 newly covered, 0 mismatches on 3987 common grids); d9_455_dir1_E_trim 696 (1181 computed, 1795 (sat), 3385 skipped; 2482 newly covered, 0 mismatches on 6361); all equal.
2026-12-16 06:47 UTC: no change in outcome.  d9_555_E_p5 382 new components (788 computed, 1860 (sat), none skipped); d9_455_dir0_E_p5 1302 new components (14540 grids, 105 skipped); d9_555_E_trim 719 of 933 components (1179 computed, 1407 (sat), 1449 skipped; 2287 newly covered, 0 mismatches on 4035 common grids); d9_455_dir1_E_trim 699 (1184 computed, 1823 (sat), 3687 skipped; 2513 newly covered, 0 mismatches on 6694); all equal.
2026-12-16 07:38 UTC: no change in outcome.  d9_555_E_p5 425 new components (891 computed, 2096 (sat), none skipped); d9_455_dir0_E_p5 1332 new components (15184 grids, 117 skipped); d9_555_E_trim 725 of 933 components (1195 computed, 1473 (sat), 1489 skipped; 2369 newly covered, 0 mismatches on 4157 common grids); d9_455_dir1_E_trim 702 (1187 computed, 1844 (sat), 3855 skipped; 2537 newly covered, 0 mismatches on 6886); all equal.
2026-12-16 08:30 UTC: no change in outcome.  d9_555_E_p5 458 new components (998 computed, 2494 (sat), none skipped); d9_455_dir0_E_p5 1359 new components (16023 grids, 157 skipped); d9_555_E_trim 728 of 933 components (1210 computed, 1565 (sat), 1561 skipped; 2476 newly covered, 0 mismatches on 4336 common grids); d9_455_dir1_E_trim 705 (1190 computed, 1869 (sat), 4121 skipped; 2565 newly covered, 0 mismatches on 7180); all equal.
2026-12-16 09:21 UTC: no change in outcome.  d9_555_E_p5 499 new components (1107 computed, 2713 (sat), none skipped); d9_455_dir0_E_p5 1387 new components (16911 grids, 251 skipped); d9_555_E_trim 732 of 933 components (1214 computed, 1579 (sat), 1665 skipped; 2494 newly covered, 0 mismatches on 4458 common grids); d9_455_dir1_E_trim 710 (1195 computed, 1906 (sat), 4435 skipped; 2607 newly covered, 0 mismatches on 7536); all equal.
2026-12-16 10:12 UTC: no change in outcome.  d9_555_E_p5 524 new components (1194 computed, 3006 (sat), 3 skipped); d9_455_dir0_E_p5 1408 new components (17689 grids, 291 skipped); d9_555_E_trim 744 of 933 components (1229 computed, 1609 (sat), 1840 skipped; 2539 newly covered, 0 mismatches on 4678 common grids); d9_455_dir1_E_trim 715 (1200 computed, 1946 (sat), 4821 skipped; 2652 newly covered, 0 mismatches on 7967); all equal.
2026-12-16 11:03 UTC: no change in outcome.  d9_555_E_p5 555 new components (1296 computed, 3382 (sat), 8 skipped); d9_455_dir0_E_p5 1443 new components (18084 grids, 301 skipped); d9_555_E_trim 757 of 933 components (1246 computed, 1641 (sat), 1909 skipped; 2588 newly covered, 0 mismatches on 4796 common grids); d9_455_dir1_E_trim 719 (1204 computed, 1981 (sat), 5163 skipped; 2691 newly covered, 0 mismatches on 8348); all equal.
2026-12-16 11:55 UTC: no change in outcome.  d9_555_E_p5 583 new components (1385 computed, 3616 (sat), 8 skipped); d9_455_dir0_E_p5 1471 new components (18708 grids, 325 skipped); d9_555_E_trim 766 of 933 components (1255 computed, 1664 (sat), 2006 skipped; 2620 newly covered, 0 mismatches on 4925 common grids); d9_455_dir1_E_trim 722 (1207 computed, 2009 (sat), 5453 skipped; 2722 newly covered, 0 mismatches on 8669); all equal.
2026-12-16 12:46 UTC: no change in outcome.  d9_555_E_p5 617 new components (1505 computed, 4158 (sat), 8 skipped); d9_455_dir0_E_p5 1490 new components (19209 grids, 379 skipped); d9_555_E_trim 774 of 933 components (1263 computed, 1686 (sat), 2096 skipped; 2650 newly covered, 0 mismatches on 5045 common grids); d9_455_dir1_E_trim 724 (1209 computed, 2029 (sat), 5673 skipped; 2744 newly covered, 0 mismatches on 8911); all equal.
2026-12-16 13:32 UTC: **d9_455_dir1_E_trim finished 13:27: no separation** (family E with --etrim --emax 6e7, 4x5x5 dir 1, sources lam_1 >= 6: 727 components with g >= 2; of the 9320 grids 1212 computed and 2061 forced by saturation, all equal on ranks 8 and 9; 0 mismatches with d9_455_dir1_E on its 494 computed grids, 2779 of its 8826 skipped grids newly covered; 6047 grids still above 6e7 (419 components complete, 308 partly); started 12-14 22:12, three parts, ~39 h).  Its slot could not take a D_mid3 job, so I queued d9_455_dir1_E_p5 and the runner started it at 13:28: family E with --etrim --emax 6e7 for 4x5x5 dir 1 with the wider sources lam_1 >= 4 (16 sources, 4600 ordered components), 'resume: 727 components already done'.  So family E with sources lam_1 >= 4 now runs for all three cases (d9_455_dir0_E_p5, d9_555_E_p5, d9_455_dir1_E_p5).  For dir 1 the 6047 grids above 6e7 are the largest gap left in family E at lam_1 >= 6.
2026-12-16 13:37 UTC: no change in outcome.  d9_455_dir1_E_p5 58 new components (124 computed, 198 (sat), none skipped); d9_555_E_p5 638 new components (1574 computed, 4286 (sat), 24 skipped); d9_455_dir0_E_p5 1511 new components (19950 grids, 621 skipped); d9_555_E_trim 790 of 933 components (1279 computed, 1705 (sat), 2152 skipped; 2685 newly covered, 0 mismatches on 5136 common grids); all equal.
2026-12-16 14:28 UTC: no change in outcome.  d9_455_dir1_E_p5 239 new components (736 computed, 2206 (sat), none skipped); d9_555_E_p5 650 new components (1626 computed, 4533 (sat), 82 skipped); d9_455_dir0_E_p5 1529 new components (20416 grids, 690 skipped); d9_555_E_trim 795 of 933 components (1286 computed, 1725 (sat), 2218 skipped; 2712 newly covered, 0 mismatches on 5229 common grids); all equal.
2026-12-16 15:20 UTC: no change in outcome.  d9_455_dir1_E_p5 331 new components (1098 computed, 3959 (sat), none skipped); d9_555_E_p5 670 new components (1699 computed, 4881 (sat), 100 skipped; RSS 5.4 GB, above its 2.5 GB hint; the runner counts max(hint, RSS), total used 9.7 GB); d9_455_dir0_E_p5 1543 new components (21101 grids, 826 skipped); d9_555_E_trim 804 of 933 components (1296 computed, 1746 (sat), 2291 skipped; 2743 newly covered, 0 mismatches on 5333 common grids); all equal.
2026-12-16 16:10 UTC: no change in outcome.  d9_455_dir1_E_p5 380 new components (1262 computed, 4677 (sat), 8 skipped); d9_555_E_p5 696 new components (1762 computed, 5030 (sat), 105 skipped; RSS 4.5 GB now); d9_455_dir0_E_p5 1560 new components (21670 grids, 934 skipped); d9_555_E_trim 812 of 933 components (1307 computed, 1767 (sat), 2326 skipped; 2775 newly covered, 0 mismatches on 5400 common grids); all equal.  Peak memory in the last hour 11.7 GB.
2026-12-16 17:01 UTC: no change in outcome.  d9_455_dir1_E_p5 421 new components (1446 computed, 5536 (sat), 21 skipped), d9_555_E_p5 713 (1821 computed, 5274 (sat), 187 skipped), d9_455_dir0_E_p5 1577 (22391 grids, 1093 skipped), d9_555_E_trim 815 of 933 (1310 computed, 1783 (sat), 2430 skipped); every grid has a = b.  Peak used memory reached 13.06 GB at 16:47 (budget 13.5 GB), with d9_555_E_p5 at ~5.9 GB RSS against its 2.5 GB hint.
2026-12-16 17:53 UTC: no change in outcome.  d9_455_dir1_E_p5 451 new components (1595 computed, 6470 (sat), 85 skipped), d9_555_E_p5 729 (1867 computed, 5442 (sat), 231 skipped), d9_455_dir0_E_p5 1595 (22527 grids, 1114 skipped), d9_555_E_trim 819 of 933 (1314 computed, 1793 (sat), 2474 skipped); every grid has a = b.  Peak used memory since 17:01 was 11.8 GB.
2026-12-16 18:31 UTC: d9_555_E_p5 OOM-killed at 18:26 by the 14.34 GB memory cgroup (5.87 GB anon RSS, all four jobs at their peaks) after 736 new components, all with a = b.  Its learned hint (7.2 GB) no longer fits next to the other three jobs, so it continues as d9_555_E_p5b with --emax 4e7 (1669 components skipped by --resume); the grids between 4e7 and 6e7 are left for a higher-emax pass.
2026-12-16 18:44 UTC: no change in outcome.  d9_455_dir1_E_p5 480 new components (1699 computed, 6830 (sat), 108 skipped), d9_555_E_p5b 12 (29 computed, 119 (sat), 60 skipped), d9_455_dir0_E_p5 1610 (23018 grids, 1218 skipped), d9_555_E_trim 823 of 933 (1318 computed, 1809 (sat), 2554 skipped); every grid has a = b.  Since the 18:26 OOM kill, peak used memory 7.2 GB, d9_555_E_p5b RSS up to 1.0 GB.
2026-12-16 19:36 UTC: no change in outcome.  d9_455_dir1_E_p5 507 new components (1809 computed, 7401 (sat), 203 skipped), d9_555_E_p5b 79 (207 computed, 561 (sat), 140 skipped), d9_455_dir0_E_p5 1635 (23642 grids, 1427 skipped), d9_555_E_trim 828 of 933 (1323 computed, 1828 (sat), 2650 skipped); every grid has a = b.  Since 18:26 peak used memory 8.7 GB, d9_555_E_p5b RSS up to 2.2 GB.
2026-12-16 20:27 UTC: no change in outcome.  d9_455_dir1_E_p5 541 new components (1934 computed, 8100 (sat), 206 skipped), d9_555_E_p5b 124 (339 computed, 1152 (sat), 504 skipped), d9_455_dir0_E_p5 1652 (24170 grids, 1704 skipped), d9_555_E_trim 830 of 933 (1325 computed, 1838 (sat), 2710 skipped); every grid has a = b.  Since 18:26 peak used memory 10.2 GB, d9_555_E_p5b RSS up to 2.9 GB.
2026-12-16 21:18 UTC: no change in outcome.  d9_455_dir1_E_p5 553 new components (2016 computed, 8564 (sat), 325 skipped), d9_555_E_p5b 150 (434 computed, 1696 (sat), 600 skipped), d9_455_dir0_E_p5 1664 (24761 grids, 2019 skipped), d9_555_E_trim 835 of 933 (1330 computed, 1853 (sat), 2776 skipped); every grid has a = b.  Since 18:26 peak used memory 10.8 GB, d9_555_E_p5b RSS up to 3.3 GB.
2026-12-16 22:09 UTC: no change in outcome.  d9_455_dir1_E_p5 576 new components (2130 computed, 9278 (sat), 349 skipped), d9_555_E_p5b 201 (581 computed, 2434 (sat), 966 skipped), d9_455_dir0_E_p5 1686 (25367 grids, 2236 skipped), d9_555_E_trim 836 of 933 (1331 computed, 1862 (sat), 2866 skipped); every grid has a = b.  Since 18:26 peak used memory 11.4 GB, d9_555_E_p5b RSS up to 3.6 GB.
2026-12-16 23:00 UTC: no change in outcome.  d9_455_dir1_E_p5 614 new components (2293 computed, 10292 (sat), 456 skipped), d9_555_E_p5b 254 (769 computed, 3476 (sat), 1096 skipped), d9_455_dir0_E_p5 1698 (26103 grids, 2634 skipped), d9_555_E_trim 842 of 933 (1337 computed, 1882 (sat), 3040 skipped); every grid has a = b.  Since 18:26 peak used memory 12.3 GB, d9_555_E_p5b RSS up to 4.3 GB (hint 4.5).
2026-12-16 23:54 UTC: no change in outcome.  d9_455_dir1_E_p5 642 new components (2393 computed, 10933 (sat), 538 skipped), d9_555_E_p5b 318 (952 computed, 4502 (sat), 1423 skipped), d9_455_dir0_E_p5 1709 (26597 grids, 2853 skipped), d9_555_E_trim 845 of 933 (1340 computed, 1897 (sat), 3130 skipped); every grid has a = b.  d9_555_E_p5b's RSS grew steadily (0.3 GB at 18:42 to 5.3 GB peak), as d9_555_E_p5's had: besides the larger components later in the size order, Context.pm_tgt kept the full-size sample-point minors of every target visited (~8 MB per 5x5x5 target, only used for basis()'s cost estimates in family E with --etrim).  comb_search now clears that cache after each family E component (recomputed from the same seed in ~0.2 s; identical famE lines on 3x3x3 d = 5 before and after); d9_555_E_p5b and d9_455_dir1_E_p5 were restarted at 23:52 (SIGTERM, resumed as part 2) to pick it up.
2026-12-17 00:50 UTC: no change in outcome.  d9_455_dir1_E_p5 658 new components (2484 computed, 11459 (sat), 628 skipped), d9_555_E_p5b 371 (1063 computed, 5036 (sat), 1477 skipped), d9_455_dir0_E_p5 1727 (27037 grids, 3006 skipped), d9_555_E_trim 852 of 933 (1347 computed, 1926 (sat), 3302 skipped); every grid has a = b.  The pm_tgt fix confirmed: since the 23:52 restart d9_555_E_p5b's RSS stays at 0.16..0.44 GB (it had grown to 5.3 GB) and d9_455_dir1_E_p5's peaks at 1.6 GB (3.3 GB); peak used 6.8 GB (12.6 GB before).  So the cache, not the component size, drove the growth.  Context.drop() (no argument; families A and B, once per source / target) now also frees pm_tgt; identical famA / famB lines and summary on 3x3x3 d = 5 before and after, test_comb.py quick: 0 failures (322 ok).
2026-12-17 01:16 UTC: container restart at ~01:13 (no ckpt .tmp files left); runner and memlog restarted 01:14, all four jobs resumed (d9_455_dir0_E_p5 part 3, d9_455_dir1_E_p5 part 3, d9_555_E_trim part 4, d9_555_E_p5b part 3), now all with the pm_tgt fix.
2026-12-17 01:42 UTC: no change in outcome.  d9_455_dir1_E_p5 674 new components (2569 computed, 12101 (sat), 839 skipped), d9_555_E_p5b 380 (1084 computed, 5074 (sat), 1520 skipped), d9_455_dir0_E_p5 1736 (27443 grids, 3220 skipped), d9_555_E_trim 859 of 933 (1354 computed, 1941 (sat), 3392 skipped); every grid has a = b.  Since the 01:14 restart (all four with the pm_tgt fix) peak used memory 3.5 GB, per job 0.8..1.5 GB RSS.  Memory hints lowered accordingly (E jobs 1.5..2 GB, D_mid3 8.5 -> 8 GB), so the next freed slot can take a D_mid3 job.
2026-12-17 02:34 UTC: no change in outcome.  d9_455_dir1_E_p5 703 new components (2670 computed, 12610 (sat), 1063 skipped), d9_555_E_p5b 409 (1163 computed, 5422 (sat), 1825 skipped), d9_455_dir0_E_p5 1752 (28062 grids, 3671 skipped), d9_555_E_trim 863 of 933 (1358 computed, 1954 (sat), 3488 skipped); every grid has a = b.  Peak used memory since 01:14 still 3.5 GB (per job up to 1.5 GB).
2026-12-17 03:25 UTC: no change in outcome.  d9_455_dir1_E_p5 717 new components (2737 computed, 13072 (sat), 1240 skipped), d9_555_E_p5b 424 (1221 computed, 5906 (sat), 2688 skipped), d9_455_dir0_E_p5 1763 (28351 grids, 3799 skipped), d9_555_E_trim 866 of 933 (1361 computed, 1960 (sat), 3536 skipped); every grid has a = b.  Peak used memory since 01:14 still 3.5 GB (per job up to 1.6 GB).
2026-12-17 04:16 UTC: no change in outcome.  d9_455_dir1_E_p5 740 new components (2821 computed, 13629 (sat), 1245 skipped), d9_555_E_p5b 464 (1410 computed, 7398 (sat), 2929 skipped), d9_455_dir0_E_p5 1777 (28874 grids, 4166 skipped), d9_555_E_trim 870 of 933 (1365 computed, 1972 (sat), 3584 skipped); every grid has a = b.  Peak used memory since 01:14 still 3.5 GB.
2026-12-17 05:07 UTC: no change in outcome.  d9_455_dir1_E_p5 757 new components (2900 computed, 14262 (sat), 1575 skipped), d9_555_E_p5b 508 (1525 computed, 7843 (sat), 3100 skipped), d9_455_dir0_E_p5 1790 (29340 grids, 4493 skipped), d9_555_E_trim 872 of 933 (1367 computed, 1986 (sat), 3696 skipped); every grid has a = b.  Peak used memory since 01:14 3.75 GB.
2026-12-17 05:59 UTC: no change in outcome.  d9_455_dir1_E_p5 785 new components (3017 computed, 14876 (sat), 1843 skipped), d9_555_E_p5b 553 (1660 computed, 8319 (sat), 3448 skipped), d9_455_dir0_E_p5 1800 (29805 grids, 4855 skipped), d9_555_E_trim 878 of 933 (1373 computed, 2015 (sat), 3874 skipped); every grid has a = b.  Peak used memory since 01:14 3.75 GB.
2026-12-17 06:50 UTC: no change in outcome.  d9_455_dir1_E_p5 813 new components (3118 computed, 15643 (sat), 2091 skipped), d9_555_E_p5b 578 (1723 computed, 8693 (sat), 3998 skipped), d9_455_dir0_E_p5 1807 (30226 grids, 5260 skipped), d9_555_E_trim 885 of 933 (1380 computed, 2046 (sat), 4056 skipped); every grid has a = b.  Peak used memory since 01:14 4.2 GB.
2026-12-17 07:41 UTC: no change in outcome.  d9_455_dir1_E_p5 831 new components (3209 computed, 16371 (sat), 2226 skipped), d9_555_E_p5b 617 (1850 computed, 9729 (sat), 4038 skipped), d9_455_dir0_E_p5 1816 (30700 grids, 5767 skipped), d9_555_E_trim 887 of 933 (1382 computed, 2057 (sat), 4132 skipped); every grid has a = b.  Peak used memory since 01:14 4.2 GB.
2026-12-17 08:32 UTC: no change in outcome.  d9_455_dir1_E_p5 844 new components (3253 computed, 16578 (sat), 2374 skipped), d9_555_E_p5b 673 (1972 computed, 10003 (sat), 4048 skipped), d9_455_dir0_E_p5 1829 (31212 grids, 6245 skipped), d9_555_E_trim 889 of 933 (1384 computed, 2071 (sat), 4244 skipped); every grid has a = b.  Peak used memory since 01:14 4.2 GB.
2026-12-17 09:23 UTC: no change in outcome.  d9_455_dir1_E_p5 871 new components (3368 computed, 17446 (sat), 2596 skipped), d9_555_E_p5b 688 (2036 computed, 10508 (sat), 4321 skipped), d9_455_dir0_E_p5 1843 (31404 grids, 6307 skipped), d9_555_E_trim 893 of 933 (1388 computed, 2096 (sat), 4432 skipped); every grid has a = b.  Peak used memory since 01:14 4.2 GB.
2026-12-17 10:14 UTC: no change in outcome.  d9_455_dir1_E_p5 886 new components (3429 computed, 17907 (sat), 2737 skipped), d9_555_E_p5b 726 (2134 computed, 10844 (sat), 4321 skipped), d9_455_dir0_E_p5 1854 (31817 grids, 6775 skipped), d9_555_E_trim 894 of 933 (1389 computed, 2103 (sat), 4488 skipped); every grid has a = b.  Peak used memory since 01:14 4.2 GB.
2026-12-17 11:05 UTC: no change in outcome.  d9_455_dir1_E_p5 908 new components (3501 computed, 18366 (sat), 2994 skipped), d9_555_E_p5b 737 (2163 computed, 10904 (sat), 4325 skipped), d9_455_dir0_E_p5 1867 (32084 grids, 6919 skipped), d9_555_E_trim 898 of 933 (1393 computed, 2129 (sat), 4686 skipped); every grid has a = b.  Peak used memory since 01:14 4.2 GB.
2026-12-17 11:56 UTC: no change in outcome.  d9_455_dir1_E_p5 931 new components (3582 computed, 18895 (sat), 3157 skipped), d9_555_E_p5b 774 (2339 computed, 12580 (sat), 4622 skipped), d9_455_dir0_E_p5 1878 (32562 grids, 7550 skipped), d9_555_E_trim 902 of 933 (1397 computed, 2154 (sat), 4874 skipped); every grid has a = b.  Peak used memory since 01:14 4.2 GB.
2026-12-17 12:47 UTC: no change in outcome.  d9_455_dir1_E_p5 940 new components (3633 computed, 19410 (sat), 3607 skipped), d9_555_E_p5b 812 (2481 computed, 13160 (sat), 4694 skipped), d9_455_dir0_E_p5 1886 (32976 grids, 8081 skipped), d9_555_E_trim 906 of 933 (1401 computed, 2188 (sat), 5200 skipped); every grid has a = b.  Peak used memory since 01:14 4.2 GB.
2026-12-17 13:38 UTC: no change in outcome.  d9_455_dir1_E_p5 956 new components (3715 computed, 20328 (sat), 3862 skipped), d9_555_E_p5b 848 (2551 computed, 13396 (sat), 4912 skipped), d9_455_dir0_E_p5 1891 (33336 grids, 8725 skipped), d9_555_E_trim 908 of 933 (1403 computed, 2206 (sat), 5382 skipped); every grid has a = b.  Peak used memory since 01:14 4.2 GB.
2026-12-17 14:30 UTC: no change in outcome.  d9_455_dir1_E_p5 981 new components (3784 computed, 20599 (sat), 4044 skipped), d9_555_E_p5b 870 (2613 computed, 13682 (sat), 4936 skipped), d9_455_dir0_E_p5 1903 (33835 grids, 9341 skipped), d9_555_E_trim still 908 of 933 (on a large component); every grid has a = b.  Peak used memory since 01:14 4.2 GB.
2026-12-17 15:21 UTC: no change in outcome.  d9_455_dir1_E_p5 1002 new components (3845 computed, 20863 (sat), 4256 skipped), d9_555_E_p5b 887 (2665 computed, 13944 (sat), 4996 skipped), d9_455_dir0_E_p5 1916 (34034 grids, 9571 skipped), d9_555_E_trim 909 of 933 (1404 computed, 2214 (sat), 5454 skipped); every grid has a = b.  Peak used memory since 01:14 4.2 GB.
2026-12-17 16:12 UTC: no change in outcome.  d9_455_dir1_E_p5 1011 new components (3864 computed, 20940 (sat), 4368 skipped), d9_555_E_p5b 927 (2763 computed, 14330 (sat), 5038 skipped), d9_455_dir0_E_p5 1932 (34328 grids, 9846 skipped), d9_555_E_trim 913 of 933 (1408 computed, 2250 (sat), 5814 skipped); every grid has a = b.  Peak used memory since 01:14 4.5 GB.
2026-12-17 17:03 UTC: no change in outcome.  d9_455_dir1_E_p5 1033 new components (3928 computed, 21211 (sat), 4446 skipped), d9_555_E_p5b 943 (2798 computed, 14558 (sat), 5588 skipped), d9_455_dir0_E_p5 1941 (34493 grids, 9978 skipped), d9_555_E_trim 915 of 933 (1410 computed, 2268 (sat), 5994 skipped); every grid has a = b.  Peak used memory since 01:14 4.5 GB.
2026-12-17 17:55 UTC: no change in outcome.  d9_455_dir1_E_p5 1062 new components (3980 computed, 21375 (sat), 4572 skipped), d9_555_E_p5b 963 (2896 computed, 15254 (sat), 5644 skipped), d9_455_dir0_E_p5 1951 (34784 grids, 10422 skipped), d9_555_E_trim 917 of 933 (1412 computed, 2286 (sat), 6174 skipped); every grid has a = b.  Peak used memory since 01:14 4.5 GB.
2026-12-17 18:46 UTC: no change in outcome.  d9_455_dir1_E_p5 1084 new components (4046 computed, 21661 (sat), 4815 skipped), d9_555_E_p5b 986 (2974 computed, 15596 (sat), 6012 skipped), d9_455_dir0_E_p5 1964 (35232 grids, 11087 skipped), d9_555_E_trim 918 of 933 (1413 computed, 2295 (sat), 6264 skipped); every grid has a = b.  Peak used memory since 01:14 4.5 GB.
2026-12-17 19:37 UTC: no change in outcome.  d9_455_dir1_E_p5 1105 new components (4105 computed, 21999 (sat), 5136 skipped), d9_555_E_p5b 1013 (3068 computed, 16180 (sat), 6139 skipped), d9_455_dir0_E_p5 1980 (35437 grids, 11462 skipped), d9_555_E_trim 920 of 933 (1415 computed, 2313 (sat), 6444 skipped); every grid has a = b.  Peak used memory since 01:14 4.5 GB.
2026-12-17 20:21 UTC: container restart at ~20:18 (no check-point temp files left).  Runner and memlog restarted 20:18.  The runner, reading jobs_d9.txt in order, started d9_555_D_mid3 (family D, 5x5x5, aux 2, targets of compressed size 12000..16000: 304 targets, 662 ordered components, hint 8 GB) in the fourth slot; d9_455_dir0_E_p5 (1988 new components, all equal) waits and resumes as part 4 when a slot frees.  d9_455_dir1_E_p5, d9_555_E_trim and d9_555_E_p5b resumed (parts 4, 5, 4).  No separation so far; every grid has a = b.
2026-12-17 20:28 UTC: no change in outcome.  d9_455_dir1_E_p5 1134 new components (4207 computed, 22679 (sat), 5577 skipped), d9_555_E_p5b 1029 (3114 computed, 16288 (sat), 6141 skipped), d9_455_dir0_E_p5 1988 (35497 grids, 11518 skipped; waiting), d9_555_E_trim 921 of 933 (1416 computed, 2322 (sat), 6534 skipped), d9_555_D_mid3 still on its first target (RSS 0.46 GB); every grid has a = b.  Peak used memory since the 20:18 restart 1.8 GB.
2026-12-17 21:19 UTC: no change in outcome.  d9_455_dir1_E_p5 1151 new components (4286 computed, 23522 (sat), 5638 skipped), d9_555_E_p5b 1049 (3174 computed, 16536 (sat), 6155 skipped), d9_555_E_trim 923 of 933 (1418 computed, 2342 (sat), 6754 skipped), d9_455_dir0_E_p5 waiting at 1988; d9_555_D_mid3 still on its first target (RSS 2.7 GB); every grid has a = b.  Peak used memory since the 20:18 restart 4.7 GB.
2026-12-17 22:10 UTC: no change in outcome.  d9_555_D_mid3 finished its first target, 3321|32211 (size 13813, 18 subsets, maxdrop 0; about 1.6 h, RSS up to 4.1 GB).  d9_455_dir1_E_p5 1182 new components (4377 computed, 24074 (sat), 6104 skipped), d9_555_E_p5b 1062 (3235 computed, 16911 (sat), 6511 skipped), d9_555_E_trim 924 of 933 (1419 computed, 2352 (sat), 6864 skipped), d9_455_dir0_E_p5 waiting at 1988; every grid has a = b.  Peak used memory since the 20:18 restart 5.9 GB.
2026-12-17 23:01 UTC: no change in outcome.  d9_555_D_mid3 2 targets done (3321|32211 and 621|531, maxdrop 0), RSS 5.7 GB.  d9_455_dir1_E_p5 1191 new components (4415 computed, 24364 (sat), 6492 skipped), d9_555_E_p5b 1073 (3263 computed, 16957 (sat), 6641 skipped), d9_555_E_trim 925 of 933 (1420 computed, 2362 (sat), 6974 skipped), d9_455_dir0_E_p5 waiting at 1988; every grid has a = b.  Peak used memory since the 20:18 restart 7.9 GB.
2026-12-17 23:52 UTC: no change in outcome.  d9_555_D_mid3 3 targets done (3321|32211, 621|531, 621|5211; maxdrop 0), RSS peaked at 6.1 GB, 3.2 GB now.  d9_455_dir1_E_p5 1215 new components (4509 computed, 25366 (sat), 6783 skipped), d9_555_E_p5b 1094 (3370 computed, 18108 (sat), 6971 skipped), d9_555_E_trim 926 of 933 (1421 computed, 2372 (sat), 7084 skipped), d9_455_dir0_E_p5 waiting at 1988; every grid has a = b.  Peak used memory since the 20:18 restart 8.8 GB.
2026-12-18 00:43 UTC: no change in outcome.  d9_555_D_mid3 4 targets done (3321|32211, 621|531, 621|5211, 531|5211; maxdrop 0), RSS 3.0 GB (peak 6.1).  d9_455_dir1_E_p5 1239 new components (4592 computed, 26082 (sat), 6912 skipped), d9_555_E_p5b 1110 (3423 computed, 18421 (sat), 7735 skipped), d9_555_E_trim 929 of 933 (1424 computed, 2404 (sat), 7458 skipped), d9_455_dir0_E_p5 waiting at 1988; every grid has a = b.  Peak used memory since the 20:18 restart 8.8 GB.
2026-12-18 01:24 UTC: container restart at ~01:21 (no check-point temp files left).  Runner and memlog restarted 01:22; the same four jobs resumed (d9_455_dir1_E_p5 part 5, d9_555_D_mid3 part 2, d9_555_E_p5b part 5, d9_555_E_trim part 6), d9_455_dir0_E_p5 still waiting.  No change in outcome: d9_555_D_mid3 5 targets done (531|432 added; maxdrop 0), d9_455_dir1_E_p5 1249 new components, d9_555_E_p5b 1130, d9_555_E_trim 930 of 933; every grid has a = b.  Peak used memory 20:18..01:21 8.8 GB.
2026-12-18 01:35 UTC: no change in outcome since the 01:22 restart (d9_555_E_p5b at 1137 new components, the others re-doing the components they were in when the container restarted); every grid has a = b.  Peak used memory since 01:22 4.6 GB.
2026-12-18 02:26 UTC: no change in outcome.  d9_555_D_mid3 6 targets done (531|4311 added; maxdrop 0), RSS 3.6 GB.  d9_455_dir1_E_p5 1269 new components (4660 computed, 26352 (sat), 7453 skipped), d9_555_E_p5b 1145 (3515 computed, 18731 (sat), 8127 skipped), d9_555_E_trim 932 of 933 (1427 computed, 2440 (sat), 7926 skipped), d9_455_dir0_E_p5 waiting at 1988; every grid has a = b.  Peak used memory since the 01:22 restart 7.8 GB.
2026-12-18 02:43 UTC: **d9_555_E_trim finished 02:40: no separation.**  Family E with trimmed samples on 5x5x5 (rank 9 vs 10, sources lam_1 >= 6): of the 11962 grids of the 933 components, 1428 computed and 2452 forced by saturation, every one with a = b; 0 mismatches with d9_555_E's 299 tested grids, 3581 of its 11663 skipped grids newly covered, 8082 still above `--emax 6e7`; every component now has a tested grid (522 complete, 411 partly).  d9_455_dir0_E_p5 resumed in the freed slot as part 4 (skipping 2921 components); d9_455_dir1_D_mid3 (@8) does not fit yet next to d9_555_D_mid3.
2026-12-18 03:17 UTC: no change in outcome.  d9_455_dir0_E_p5 1998 new components (35769 grids, 12010 skipped), d9_455_dir1_E_p5 1299 (4753 computed, 27040 (sat), 7784 skipped), d9_555_E_p5b 1146 (3519 computed, 18731 (sat), 8132 skipped; on a large component, ~40 min each), d9_555_D_mid3 6 targets (maxdrop 0), RSS 4.9 GB; every grid has a = b.  Peak used memory since the 01:22 restart 8.4 GB.
2026-12-18 04:08 UTC: no change in outcome.  d9_455_dir0_E_p5 2009 new components (36020 grids, 12482 skipped), d9_455_dir1_E_p5 1328 (4844 computed, 27748 (sat), 7990 skipped), d9_555_E_p5b 1169 (3569 computed, 18853 (sat), 8181 skipped), d9_555_D_mid3 7 targets (5211|4311 added; maxdrop 0), RSS 3.1 GB; every grid has a = b.  Peak used memory since the 01:22 restart 8.4 GB.
2026-12-18 04:59 UTC: no change in outcome.  d9_455_dir0_E_p5 2013 new components (36370 grids, 13440 skipped), d9_455_dir1_E_p5 1348 (4908 computed, 28049 (sat), 8299 skipped), d9_555_E_p5b 1201 (3707 computed, 19931 (sat), 8231 skipped), d9_555_D_mid3 8 targets (5211|4221 added; maxdrop 0), RSS 4.7 GB; every grid has a = b.  Peak used memory since the 01:22 restart 8.4 GB.
2026-12-18 05:50 UTC: no change in outcome.  d9_455_dir0_E_p5 2027 new components (36721 grids, 14060 skipped), d9_455_dir1_E_p5 1375 (4991 computed, 28610 (sat), 8545 skipped), d9_555_E_p5b 1230 (3805 computed, 20721 (sat), 8499 skipped), d9_555_D_mid3 still 8 targets (maxdrop 0), RSS 1.7 GB; every grid has a = b.  Peak used memory since the 01:22 restart 8.4 GB.
2026-12-18 06:41 UTC: no change in outcome.  d9_455_dir0_E_p5 2034 new components (37117 grids, 15002 skipped), d9_455_dir1_E_p5 1399 (5055 computed, 28849 (sat), 8601 skipped), d9_555_E_p5b 1259 (3886 computed, 21029 (sat), 8607 skipped), d9_555_D_mid3 9 targets (5211|42111 added, 18 subsets; maxdrop 0), RSS 2.4 GB; every grid has a = b.  Peak used memory since the 01:22 restart 8.4 GB.
2026-12-18 07:32 UTC: no change in outcome.  d9_455_dir0_E_p5 2043 new components (37283 grids, 15307 skipped), d9_455_dir1_E_p5 1420 (5116 computed, 29256 (sat), 9200 skipped), d9_555_E_p5b 1277 (3950 computed, 21613 (sat), 9149 skipped), d9_555_D_mid3 10 targets (432|4221 added; maxdrop 0), RSS 4.7 GB; every grid has a = b.  Peak used memory since the 01:22 restart 8.4 GB.
2026-12-18 08:23 UTC: no change in outcome.  d9_455_dir0_E_p5 2052 new components (37534 grids, 15887 skipped), d9_455_dir1_E_p5 1451 (5240 computed, 30417 (sat), 9606 skipped), d9_555_E_p5b 1296 (4033 computed, 22246 (sat), 9207 skipped), d9_555_D_mid3 11 targets (432|3321 added; maxdrop 0), RSS 2.7 GB; every grid has a = b.  Peak used memory since the 01:22 restart 8.4 GB.
2026-12-18 08:25 UTC: container restart at ~08:23 (no check-point temp files left).  Runner and memlog restarted 08:23; the same four jobs resumed (d9_455_dir0_E_p5 part 5, d9_455_dir1_E_p5 part 6, d9_555_D_mid3 part 3, d9_555_E_p5b part 6).  Peak used memory 01:22..08:23 8.4 GB.  No separation so far.
2026-12-18 09:14 UTC: no change in outcome.  d9_455_dir0_E_p5 2058 new components (37927 grids, 17054 skipped), d9_455_dir1_E_p5 1482 (5367 computed, 31399 (sat), 9897 skipped), d9_555_E_p5b 1314 (4092 computed, 22641 (sat), 9366 skipped), d9_555_D_mid3 11 targets (maxdrop 0), RSS 2.6 GB; every grid has a = b.  Peak used memory since the 08:23 restart 5.3 GB.
2026-12-18 10:05 UTC: no change in outcome.  d9_455_dir0_E_p5 2066 new components (38152 grids, 17610 skipped), d9_455_dir1_E_p5 1495 (5398 computed, 31520 (sat), 10197 skipped), d9_555_E_p5b 1329 (4204 computed, 23687 (sat), 9483 skipped), d9_555_D_mid3 12 targets (4311|42111 added, 18 subsets; maxdrop 0), RSS 2.4 GB; every grid has a = b.  Peak used memory since the 08:23 restart 5.8 GB.
2026-12-18 10:56 UTC: no change in outcome.  d9_455_dir0_E_p5 2071 new components (38439 grids, 18478 skipped), d9_455_dir1_E_p5 1507 (5440 computed, 31929 (sat), 10271 skipped), d9_555_E_p5b 1346 (4233 computed, 23777 (sat), 9589 skipped), d9_555_D_mid3 12 targets (maxdrop 0), RSS 4.8 GB; every grid has a = b.  Peak used memory since the 08:23 restart 7.5 GB.
2026-12-18 11:47 UTC: no change in outcome.  d9_455_dir0_E_p5 2077 new components (38628 grids, 18927 skipped), d9_455_dir1_E_p5 1529 (5517 computed, 32305 (sat), 10398 skipped), d9_555_E_p5b 1359 (4262 computed, 23879 (sat), 9658 skipped), d9_555_D_mid3 13 targets (4311|3321 added; maxdrop 0), RSS 4.7 GB; every grid has a = b.  Peak used memory since the 08:23 restart 7.5 GB.
2026-12-18 12:38 UTC: no change in outcome.  d9_455_dir0_E_p5 2084 new components (38720 grids, 19054 skipped), d9_455_dir1_E_p5 1535 (5560 computed, 32925 (sat), 10826 skipped), d9_555_E_p5b 1370 (4288 computed, 23961 (sat), 9771 skipped), d9_555_D_mid3 14 targets (4221|42111 added, 18 subsets; maxdrop 0), RSS 3.3 GB; every grid has a = b.  Peak used memory since the 08:23 restart 7.5 GB.
2026-12-18 13:29 UTC: no change in outcome.  d9_455_dir0_E_p5 2091 new components (39062 grids, 20237 skipped), d9_455_dir1_E_p5 1559 (5696 computed, 34277 (sat), 11401 skipped), d9_555_E_p5b 1392 (4408 computed, 25045 (sat), 10227 skipped), d9_555_D_mid3 14 targets (maxdrop 0), RSS 2.2 GB; every grid has a = b.  Peak used memory since the 08:23 restart 7.5 GB.
2026-12-18 14:20 UTC: no change in outcome.  d9_455_dir0_E_p5 2100 new components (39318 grids, 21084 skipped), d9_455_dir1_E_p5 1576 (5758 computed, 34642 (sat), 11780 skipped), d9_555_E_p5b 1416 (4512 computed, 26085 (sat), 10666 skipped), d9_555_D_mid3 15 targets (4221|32211 added, 18 subsets; maxdrop 0), RSS 2.5 GB; every grid has a = b.  Peak used memory since the 08:23 restart 7.5 GB.
2026-12-18 15:11 UTC: no change in outcome.  d9_455_dir0_E_p5 2109 new components (39557 grids, 21819 skipped), d9_455_dir1_E_p5 1598 (5822 computed, 34908 (sat), 12067 skipped), d9_555_E_p5b 1439 (4590 computed, 26913 (sat), 10899 skipped), d9_555_D_mid3 16 targets (432|4311 of size 15353 added; maxdrop 0), RSS 2.8 GB; every grid has a = b.  Peak used memory since the 08:23 restart 8.4 GB.
2026-12-18 16:03 UTC: no change in outcome.  d9_455_dir0_E_p5 2117 new components (39831 grids, 22926 skipped), d9_455_dir1_E_p5 1620 (5913 computed, 35488 (sat), 12183 skipped), d9_555_E_p5b 1461 (4664 computed, 27527 (sat), 11138 skipped), d9_555_D_mid3 16 targets (maxdrop 0; on a size-15353 target), RSS 3.7 GB; every grid has a = b.  Peak used memory since the 08:23 restart 8.4 GB.
2026-12-18 16:54 UTC: no change in outcome.  d9_455_dir0_E_p5 2127 new components (39976 grids, 23277 skipped), d9_455_dir1_E_p5 1631 (5975 computed, 36078 (sat), 12618 skipped), d9_555_E_p5b 1483 (4722 computed, 28021 (sat), 11362 skipped), d9_555_D_mid3 16 targets (maxdrop 0; on a size-15353 target), RSS 6.8 GB (below its 8 GB hint); every grid has a = b.  Peak used memory since the 08:23 restart 8.7 GB.
2026-12-18 17:45 UTC: no change in outcome.  d9_455_dir0_E_p5 2133 new components (40189 grids, 24041 skipped), d9_455_dir1_E_p5 1640 (6001 computed, 36260 (sat), 13010 skipped), d9_555_E_p5b 1499 (4792 computed, 28527 (sat), 11603 skipped), d9_555_D_mid3 16 targets (maxdrop 0; still on a size-15353 target), RSS 4.6 GB; every grid has a = b.  Peak used memory since the 08:23 restart 9.4 GB.
2026-12-18 18:36 UTC: no change in outcome.  d9_455_dir0_E_p5 2143 new components (40483 grids, 25045 skipped), d9_455_dir1_E_p5 1652 (6032 computed, 36433 (sat), 13368 skipped), d9_555_E_p5b 1510 (4824 computed, 28745 (sat), 12013 skipped), d9_555_D_mid3 17 targets (4311|4221 of size 15353 added, maxdrop 0; now on 4221|3321), RSS 4.2 GB; every grid has a = b.  Peak used memory since the 08:23 restart 9.4 GB.
2026-12-18 19:27 UTC: no change in outcome.  d9_455_dir0_E_p5 2149 new components (40726 grids, 26070 skipped), d9_455_dir1_E_p5 1661 (6057 computed, 36602 (sat), 13845 skipped), d9_555_E_p5b 1522 (4884 computed, 29273 (sat), 12497 skipped), d9_555_D_mid3 17 targets (maxdrop 0; on 4221|3321, 3 members, RSS up to 7.4 GB, now 7.0 GB); every grid has a = b.  Peak used memory since the 08:23 restart 9.4 GB.
2026-12-18 20:18 UTC: no change in outcome.  d9_455_dir0_E_p5 2158 new components (40884 grids, 26618 skipped), d9_455_dir1_E_p5 1685 (6137 computed, 37199 (sat), 14080 skipped), d9_555_E_p5b 1533 (4937 computed, 29926 (sat), 13695 skipped), d9_555_D_mid3 17 targets (maxdrop 0; on 4221|3321, 3 members, member flattenings done 19:13, subset walk running at full CPU, RSS 4.6 GB); every grid has a = b.  Peak used memory since the 08:23 restart 9.4 GB.
2026-12-18 20:47 UTC: d9_555_D_mid3 finished 20:44 with **no separation**: 18 targets of aux-2 size 12000..16000 (15 of size 13813, 3 of 15353), 203 subsets, largest drop 0; 5x5x5 family D is now done for every target of size <= 16000, leaving only the 8 diagonal targets of size 19588..22063 (~11..14 GB each, not queued).  d9_455_dir1_D_mid3 (the same band for 4x5x5 dir 1, 28 targets, @8) took its slot at 20:45.  d9_455_dir0_E_p5 2161 new components (40962 grids, 26942 skipped), d9_455_dir1_E_p5 1695 (6167 computed, 37351 (sat), 14373 skipped), d9_555_E_p5b 1542 (4958 computed, 30007 (sat), 13899 skipped); every grid has a = b.  Peak used memory since the 08:23 restart 9.4 GB.
2026-12-18 21:11 UTC: no change in outcome.  d9_455_dir1_D_mid3 2 targets (4311|42111, 5211|42111; 18 subsets each, maxdrop 0), RSS up to 2.7 GB; d9_455_dir0_E_p5 2165 new components (41018 grids, 27114 skipped), d9_455_dir1_E_p5 1703 (6185 computed, 37398 (sat), 14443 skipped), d9_555_E_p5b 1550 (4978 computed, 30057 (sat), 13929 skipped); every grid has a = b.  Peak used memory since the 08:23 restart 9.4 GB (4.0 GB since 20:46).
2026-12-18 22:03 UTC: no change in outcome.  d9_455_dir1_D_mid3 2 targets (maxdrop 0; the third, 3321|4221, in its subset walk since 21:24), RSS up to 4.1 GB; d9_455_dir0_E_p5 2171 new components (41326 grids, 28842 skipped), d9_455_dir1_E_p5 1719 (6228 computed, 37657 (sat), 14818 skipped), d9_555_E_p5b 1563 (5006 computed, 30147 (sat), 14081 skipped); every grid has a = b.  Peak used memory since the 08:23 restart 9.4 GB.
2026-12-18 22:55 UTC: no change in outcome.  d9_455_dir1_D_mid3 3 targets (3321|4221 of size 15353 added after 79 min, maxdrop 0; now on 4221|3321), RSS up to 4.6 GB; d9_455_dir0_E_p5 2177 new components (41511 grids, 29651 skipped), d9_455_dir1_E_p5 1740 (6298 computed, 38135 (sat), 14854 skipped), d9_555_E_p5b 1585 (5101 computed, 31011 (sat), 14213 skipped); every grid has a = b.  Peak used memory since the 08:23 restart 9.4 GB.
2026-12-18 23:40 UTC: container restart at ~23:37; runner and memlog restarted 23:37 and the same four jobs resumed from their logs (d9_455_dir0_E_p5 part 6, d9_455_dir1_E_p5 part 7, d9_455_dir1_D_mid3 part 2, d9_555_E_p5b part 7).  No change in outcome: d9_455_dir1_D_mid3 4 targets (4221|3321 of size 15353 added, maxdrop 0), RSS up to 4.8 GB; d9_455_dir0_E_p5 2184 new components (41743 grids, 30814 skipped), d9_455_dir1_E_p5 1755 (6345 computed, 38426 (sat), 15371 skipped), d9_555_E_p5b 1592 (5121 computed, 31045 (sat), 14275 skipped); every grid has a = b.  Peak used memory 08:23..23:37 9.4 GB.
2026-12-18 23:46 UTC: no change in outcome; all four jobs running again after the 23:37 restart (d9_455_dir1_D_mid3 on its fifth target, 621|531, members being flattened; d9_455_dir1_E_p5 1756, d9_555_E_p5b 1594, d9_455_dir0_E_p5 2184 new components); peak used memory since the restart 4.4 GB.
2026-12-19 00:38 UTC: no change in outcome.  d9_455_dir1_D_mid3 5 targets (621|531 of size 13813 added, 7 subsets, maxdrop 0; now on 621|5211), RSS up to 5.1 GB; d9_455_dir0_E_p5 2191 new components (41907 grids, 31647 skipped), d9_455_dir1_E_p5 1771 (6436 computed, 39448 (sat), 16058 skipped), d9_555_E_p5b 1608 (5201 computed, 31895 (sat), 14682 skipped); every grid has a = b.  Peak used memory since the 23:37 restart 7.0 GB.
2026-12-19 01:30 UTC: no change in outcome.  d9_455_dir1_D_mid3 6 targets (621|5211 of size 13813 added, 7 subsets, maxdrop 0; now on 531|621), RSS up to 6.1 GB; d9_455_dir0_E_p5 2199 new components (42133 grids, 32817 skipped), d9_455_dir1_E_p5 1778 (6461 computed, 39592 (sat), 16242 skipped), d9_555_E_p5b 1611 (5207 computed, 31959 (sat), 15037 skipped); every grid has a = b.  Peak used memory since the 23:37 restart 8.0 GB.
2026-12-19 02:21 UTC: no change in outcome.  d9_455_dir1_D_mid3 7 targets (531|621 of size 13813 added, 7 subsets, maxdrop 0; now on 531|5211), RSS up to 6.1 GB; d9_455_dir0_E_p5 2209 new components (42267 grids, 33365 skipped), d9_455_dir1_E_p5 1793 (6500 computed, 39735 (sat), 16431 skipped), d9_555_E_p5b 1615 (5223 computed, 32191 (sat), 15829 skipped); every grid has a = b.  Peak used memory since the 23:37 restart 8.0 GB.
2026-12-19 03:13 UTC: no change in outcome.  d9_455_dir1_D_mid3 8 targets (531|5211 of size 13813 added, 7 subsets, maxdrop 0; now on 531|432), RSS up to 6.1 GB; d9_455_dir0_E_p5 2218 new components (42309 grids, 33524 skipped), d9_455_dir1_E_p5 1801 (6530 computed, 40010 (sat), 16904 skipped), d9_555_E_p5b 1625 (5271 computed, 32723 (sat), 16415 skipped); every grid has a = b.  Peak used memory since the 23:37 restart 8.0 GB.
2026-12-19 04:04 UTC: no change in outcome.  d9_455_dir1_D_mid3 9 targets (531|432 of size 13813 added, 7 subsets, maxdrop 0; now on 531|4311), RSS up to 6.1 GB; d9_455_dir0_E_p5 2228 new components (42401 grids, 33947 skipped), d9_455_dir1_E_p5 1812 (6582 computed, 40444 (sat), 17530 skipped), d9_555_E_p5b 1635 (5305 computed, 32953 (sat), 16637 skipped); every grid has a = b.  Peak used memory since the 23:37 restart 8.0 GB.
2026-12-19 04:55 UTC: no change in outcome.  d9_455_dir1_D_mid3 10 targets (531|4311 of size 13813 added, 7 subsets, maxdrop 0; now on 5211|621), RSS up to 6.1 GB; d9_455_dir0_E_p5 2235 new components (42518 grids, 34622 skipped), d9_455_dir1_E_p5 1831 (6659 computed, 40869 (sat), 17589 skipped), d9_555_E_p5b 1659 (5487 computed, 35523 (sat), 16831 skipped); every grid has a = b.  Peak used memory since the 23:37 restart 8.0 GB.
2026-12-19 05:46 UTC: no change in outcome.  d9_455_dir1_D_mid3 10 targets (maxdrop 0; 5211|621 in its subset walk), RSS up to 6.1 GB; d9_455_dir0_E_p5 2240 new components (42679 grids, 35617 skipped), d9_455_dir1_E_p5 1842 (6682 computed, 40953 (sat), 17961 skipped), d9_555_E_p5b 1667 (5509 computed, 35745 (sat), 17729 skipped); every grid has a = b.  Peak used memory since the 23:37 restart 8.3 GB.
2026-12-19 06:37 UTC: no change in outcome.  d9_455_dir1_D_mid3 11 targets (5211|621 of size 13813 added, 7 subsets, maxdrop 0; now on 5211|531), RSS up to 6.1 GB; d9_455_dir0_E_p5 2248 new components (42825 grids, 36390 skipped), d9_455_dir1_E_p5 1849 (6706 computed, 41101 (sat), 18119 skipped), d9_555_E_p5b 1680 (5558 computed, 36174 (sat), 18127 skipped); every grid has a = b.  Peak used memory since the 23:37 restart 8.4 GB.
2026-12-19 07:29 UTC: no change in outcome.  d9_455_dir1_D_mid3 12 targets (5211|531 of size 13813 added, 7 subsets, maxdrop 0; now on 5211|4311), RSS up to 6.1 GB; d9_455_dir0_E_p5 2255 new components (42932 grids, 36981 skipped), d9_455_dir1_E_p5 1858 (6747 computed, 41491 (sat), 18317 skipped), d9_555_E_p5b 1699 (5589 computed, 36417 (sat), 18717 skipped); every grid has a = b.  Peak used memory since the 23:37 restart 8.4 GB.
2026-12-19 08:20 UTC: no change in outcome.  d9_455_dir1_D_mid3 13 targets (5211|4311 of size 13813 added, 18 subsets, maxdrop 0; now on 5211|4221), RSS up to 6.1 GB; d9_455_dir0_E_p5 2260 new components (43006 grids, 37552 skipped), d9_455_dir1_E_p5 1869 (6780 computed, 41626 (sat), 18532 skipped), d9_555_E_p5b 1706 (5605 computed, 36474 (sat), 18839 skipped); every grid has a = b.  Peak used memory since the 23:37 restart 8.4 GB.
2026-12-19 09:12 UTC: no change in outcome.  d9_455_dir1_D_mid3 14 targets (5211|4221 of size 13813 added, 18 subsets, maxdrop 0; now on 432|531), RSS up to 6.1 GB; d9_455_dir0_E_p5 2264 new components (43175 grids, 38979 skipped), d9_455_dir1_E_p5 1879 (6841 computed, 42321 (sat), 18924 skipped), d9_555_E_p5b 1720 (5632 computed, 36618 (sat), 19115 skipped); every grid has a = b.  Peak used memory since the 23:37 restart 8.4 GB.
2026-12-19 10:04 UTC: no change in outcome.  d9_455_dir1_D_mid3 15 targets (432|531 of size 13813 added, 7 subsets, maxdrop 0; now on 432|4221), RSS up to 6.1 GB; d9_455_dir0_E_p5 2269 new components (43180 grids, 39019 skipped), d9_455_dir1_E_p5 1888 (6871 computed, 42516 (sat), 19061 skipped), d9_555_E_p5b 1729 (5659 computed, 36839 (sat), 19515 skipped); every grid has a = b.  Peak used memory since the 23:37 restart 8.4 GB.
2026-12-19 10:55 UTC: no change in outcome.  d9_455_dir1_D_mid3 15 targets (maxdrop 0; 432|4221 in its subset walk), RSS up to 6.1 GB; d9_455_dir0_E_p5 2277 new components (43296 grids, 39739 skipped), d9_455_dir1_E_p5 1897 (6900 computed, 42701 (sat), 19549 skipped), d9_555_E_p5b 1736 (5670 computed, 36944 (sat), 20173 skipped); every grid has a = b.  Peak used memory since the 23:37 restart 8.4 GB.
2026-12-19 11:47 UTC: no change in outcome.  d9_455_dir1_D_mid3 16 targets (432|4221 of size 13813 added, 7 subsets, maxdrop 0; now on 432|3321), RSS up to 6.2 GB; d9_455_dir0_E_p5 2283 new components (43455 grids, 40960 skipped), d9_455_dir1_E_p5 1905 (6939 computed, 43028 (sat), 19977 skipped), d9_555_E_p5b 1742 (5685 computed, 37070 (sat), 20542 skipped); every grid has a = b.  Peak used memory since the 23:37 restart 8.4 GB.
2026-12-19 12:39 UTC: no change in outcome.  d9_455_dir1_D_mid3 17 targets (432|3321 of size 13813 added, 7 subsets, maxdrop 0; now on 4311|531), RSS up to 6.2 GB; d9_455_dir0_E_p5 2290 new components (43555 grids, 41617 skipped), d9_455_dir1_E_p5 1912 (6979 computed, 43646 (sat), 21078 skipped), d9_555_E_p5b 1751 (5784 computed, 38808 (sat), 21348 skipped); every grid has a = b.  Peak used memory since the 23:37 restart 8.4 GB.
2026-12-19 13:30 UTC: no change in outcome.  d9_455_dir1_D_mid3 18 targets (4311|531 of size 13813 added, 7 subsets, maxdrop 0; now on 4311|5211), RSS up to 6.2 GB; d9_455_dir0_E_p5 2295 new components (43656 grids, 42423 skipped), d9_455_dir1_E_p5 1925 (7030 computed, 43986 (sat), 21312 skipped), d9_555_E_p5b 1755 (5796 computed, 38880 (sat), 21460 skipped); every grid has a = b.  Peak used memory since the 23:37 restart 8.4 GB.
2026-12-19 14:21 UTC: no change in outcome.  d9_455_dir1_D_mid3 18 targets (maxdrop 0; 4311|5211 in its subset walk), RSS up to 6.2 GB; d9_455_dir0_E_p5 2297 new components (43658 grids, 42439 skipped; now on a component with a (5,4) source, 947 s per flattening), d9_455_dir1_E_p5 1939 (7100 computed, 44561 (sat), 21559 skipped), d9_555_E_p5b 1756 (5799 computed, 38904 (sat), 21514 skipped); every grid has a = b.  Peak used memory since the 23:37 restart 8.4 GB.
2026-12-19 15:12 UTC: no change in outcome.  d9_455_dir1_D_mid3 19 targets (4311|5211 of size 13813 added, 18 subsets, maxdrop 0; now on 4311|3321), RSS up to 6.2 GB; d9_455_dir0_E_p5 2303 new components (43711 grids, 42766 skipped), d9_455_dir1_E_p5 1942 (7121 computed, 44965 (sat), 22260 skipped), d9_555_E_p5b 1768 (5835 computed, 39086 (sat), 21748 skipped); every grid has a = b.  Peak used memory since the 23:37 restart 8.4 GB.
2026-12-19 16:03 UTC: no change in outcome.  d9_455_dir1_D_mid3 20 targets (4311|3321 of size 13813 added, 18 subsets, maxdrop 0; now on 4221|5211), RSS up to 6.2 GB; d9_455_dir0_E_p5 2308 new components (43743 grids, 42959 skipped), d9_455_dir1_E_p5 1948 (7164 computed, 45445 (sat), 22365 skipped), d9_555_E_p5b 1780 (5867 computed, 39226 (sat), 22061 skipped); every grid has a = b.  Peak used memory since the 23:37 restart 8.4 GB.
2026-12-19 16:54 UTC: no change in outcome.  d9_455_dir1_D_mid3 21 targets (4221|5211 of size 13813 added, 18 subsets, maxdrop 0; now on 4221|432), RSS up to 6.2 GB; d9_455_dir0_E_p5 2316 new components (43849 grids, 43683 skipped), d9_455_dir1_E_p5 1953 (7177 computed, 45566 (sat), 23019 skipped), d9_555_E_p5b 1786 (5887 computed, 39406 (sat), 22510 skipped); every grid has a = b.  Peak used memory since the 23:37 restart 8.4 GB.
2026-12-19 17:45 UTC: no change in outcome.  d9_455_dir1_D_mid3 still 21 targets, the twenty-second (4221|432) in progress, RSS 5.1 GB now; d9_455_dir0_E_p5 2321 new components (43991 grids, 44983 skipped), d9_455_dir1_E_p5 1957 (7196 computed, 45861 (sat), 23520 skipped), d9_555_E_p5b 1804 (5954 computed, 39954 (sat), 22998 skipped); every grid has a = b.  Peak used memory since the 23:37 restart 8.4 GB.
2026-12-19 18:37 UTC: no change in outcome.  d9_455_dir1_D_mid3 22 targets (4221|432 of size 13813 added, 18 subsets, maxdrop 0, 5930 s; now on 3321|432), RSS up to 6.2 GB; d9_455_dir0_E_p5 2325 new components (44185 grids, 46917 skipped), d9_455_dir1_E_p5 1968 (7235 computed, 46229 (sat), 24120 skipped), d9_555_E_p5b 1808 (5971 computed, 40162 (sat), 23656 skipped); every grid has a = b.  Peak used memory since the 23:37 restart 8.4 GB.
2026-12-19 19:29 UTC: no change in outcome.  d9_455_dir1_D_mid3 still 22 targets, the twenty-third (3321|432) in progress, RSS 5.1 GB now; d9_455_dir0_E_p5 2330 new components (44293 grids, 47869 skipped), d9_455_dir1_E_p5 1979 (7268 computed, 46416 (sat), 24328 skipped), d9_555_E_p5b 1823 (6001 computed, 40308 (sat), 24000 skipped); every grid has a = b.  Peak used memory since the 23:37 restart 8.4 GB.
grids newly covered, the rest equal to d9_555_E); d9_555_D_mid2 14 lattices; d9_455_dir0_E_p3 632 components (2959 grids,
30 skipped); mid6 51111|4221: 4530.

**Family A of a C^5 source** (2026-11-03; for 5x5x5 and 4x5x5 dir 1, which so far had family B only).  A family-A lattice
of a source λ lives in S_λ C^5 (n1 = 1760, 2475, 1540 for (8,1), (7,2), (7,1,1)) and has one member per target (106, 233,
242).  The two-pass build needs the flattenings of all targets of λ on disk (~100 GB) or in memory, and the thin matrices of
all members (~30 GB).  Changes to `../combined/` (all opt-in in the library, `comb_search.py` options):
* `LatticeFamily.skip_saturated` (default in comb_search, `--keepsat` = old): no thin matrices for members saturated at
  level 1 on the lowest rank (search() drops them anyway).
* `--single-pass` (`LatticeFamily._build_single`): one pass over the members, ncols = size, each member's flattenings freed
  after its sketches and thin matrices (same per-member random draws); `--no-cache-write`: nothing written to the cache.
* `--a-exclude FILE.json | GLOB;GLOB`: family-A members (aux 1) whose level-1 rank on the lowest rank is n1 in family-B
  summary lines of the same tensors are left out (their flattenings are never computed; rank does not depend on the side
  the lattice lives on).  From the 5x5x5 B logs (277 of 304 targets): (8,1) 67 of 106, (7,2) 150 of 233, (7,1,1) 186 of 242
  saturated.  `a_exclude.py` writes the JSON.
* `dims()`: a sum with a summand of dimension rankcap is rankcap (exact, no rank); stacks of more than 2^27 elements
  (`TALLRANK`) are ranked as G @ stack with G random (c + 8) x rows, accumulated block by block (`_tall_rank`, exact
  except with probability < p^-8).
Validation (every comparison: all summary lines identical, timings aside): C^5 d=5 family A source (3,2) (the hit
[1^5,221 + 221,1^5] 105/150), 4x5x5 d=9 dir 0 family A (7,1,1) (262 of 269 saturated) and family B (22221|22221,
32211|22221) against `--keepsat` / the two-pass build; single pass with and without the cache; the (7,1,1) run with
`--a-exclude` (JSON and logs) tests the same sums (the left-out members' singles aside); `TALLRANK=1` (every stack ranked
by random combinations) on both family-A cases; `_tall_rank` = `modrank` on 12 random low-rank stacks; `test_comb.py
quick` 0 failures with the defaults and with `TALLRANK=1` (`logs/test_quick_singlepass_tall.log`,
`logs/test_quick_tallrank1.log`).  Peak memory of the (7,1,1) lattice: 92 MB instead of 328 MB.
Queued: d9_555_A1 and d9_455_dir1_A1 (sources (8,1), (7,2), (7,1,1); all named groups, 4000 pairs, 1000 triples, 100
random subsets; no greedy run: its RREF bases would double the memory), after d9_555_B_big (whose logs complete the
exclusion list).
d9_455_dir1_A1 moved first (2026-11-09 02:33): its exclusion list is complete up to 3 targets (dir-1 B logs: 239 targets; kept
(8,1) 43, (7,2) 45, (7,1,1) 52 members), estimated thin matrices <= 2.6 GB plus one member's flattenings <= 0.75 GB, hint 3.8 GB.

## Plan and flattenings tested

Directions: 4x5x5 dir 0 = the C^4 factor as source (targets in C^5 (x) C^5), dir 1 = a C^5 factor as source (targets in
C^4 (x) C^5; dir 2 is dir 1 with the two C^5 factors swapped); 5x5x5 one direction (symmetric).

First pass: sources λ with λ1 >= 7, i.e. (8,1), (7,2), (7,1,1) (`--sources pattern:2`).  This is the source pattern of both
known combined separators (C^3 d=4: {31, 22}; C^4 d=6: {51, 42, 411}).  Every subset of every lattice (at most 3 members),
Kronecker spaces whole (level g) and one generic functional (level 1).

| job | flattening family | notes |
|---|---|---|
| d9_455_dir0_B | B: fixed target, sum over sources; Kronecker spaces on the source side (aux 1) or through a shared Y = C^2 on the target side (aux 2, "family D") | 304 targets, compressed size <= 4708 |
| d9_455_dir1_B | B, aux 1 | 164 of 242 targets (compressed size <= 6000) |
| d9_555_B | B, aux 1 | 198 of 304 targets (compressed size <= 6000) |
| d9_455_dir1_B_big, d9_555_B_big | B, aux 1, the targets skipped above (compressed size 6000 < size <= 25000, `--bmin`) | queued 2026-10-23 after the switch to the fast low-memory combflat.py |
| d9_455_dir0_B_p3 | B, aux 1, sources λ1 >= 6 ((8,1), (7,2), (7,1,1), (6,3), (6,2,1), (6,1,1,1)), every subset at levels 1 and g (`--exhaust 14`) | 382 of 426 targets (size <= 8000); queued 2026-10-23 22:50 |
| d9_555_B_p3 | 5x5x5, B, aux 1, sources λ1 >= 6, every subset at levels 1 and g (`--exhaust 14`) | 159 of 426 targets (size <= 8000); queued 2026-10-25 23:50 |
| d9_455_dir1_B_p3 | 4x5x5 source a C^5 factor, B, aux 1, sources λ1 >= 6, every subset at levels 1 and g (`--exhaust 14`) | 142 of 335 targets (size <= 8000); queued 2026-11-02 11:40 |
| d9_455_dir0_B_p3_big | the 44 dir-0 targets above size 8000 of the λ1 >= 6 pass (`--bmin 8000 --bmax 15000`) | queued 2026-11-02 13:10 |
| d9_455_dir0_B_p4 | 4x5x5 dir 0, B, aux 1, sources λ1 >= 5 (adds (5,4), (5,3,1), (5,2,2), (5,2,1,1)), every subset of at most 3 members at levels 1 and g (`--exhaust 14 --maxsub 3`) | targets of size <= 3000; queued 2026-11-02 22:28 (low memory, fills the core left free by the memory budget) |
| d9_555_B_p4, d9_455_dir1_B_p4 | the same λ1 >= 5 pass for 5x5x5 and 4x5x5 dir 1 (11 sources: also (5,1,1,1,1)), targets of size <= 3000 | queued 2026-11-03 00:45 |
| d9_455_dir0_B_p5 | 4x5x5 dir 0, B, aux 1, sources λ1 >= 4 (14 sources: also (4,4,1), (4,3,2), (4,3,1,1), (4,2,2,1)), subsets of at most 3 members at levels 1 and g | targets of size <= 2000; queued 2026-11-03 05:54 (fills the core while d9_455_dir1_B_p3 waits for memory) |
| d9_555_B_p5 | 5x5x5, B, aux 1, sources λ1 >= 4 (16 sources), subsets of at most 3 members at levels 1 and g | targets of size <= 2000; queued 2026-11-08 13:50 |
| d9_455_dir1_B_p5 | 4x5x5 dir 1, B, aux 1, sources λ1 >= 4 (16 sources), subsets of at most 3 members at levels 1 and g | targets of size <= 2000; queued 2026-11-08 14:35 |
| d9_555_B_p4_mid | 5x5x5, B, aux 1, sources λ1 >= 5 (11), subsets of at most 3 members, targets of size 3000..4500 | queued 2026-11-08 17:00 |
| d9_455_dir1_B_p4_mid | 4x5x5 dir 1, B, aux 1, sources λ1 >= 5 (11), subsets of at most 3 members, targets of size 3000..4500 | queued 2026-11-08 22:02 |
| d9_455_dir0_B_p5_mid | 4x5x5 dir 0, B, aux 1, sources λ1 >= 4 (14), subsets of at most 3 members, targets of size 2000..3000 | queued 2026-11-09 06:05 |
| d9_455_dir1_B_p5_mid | 4x5x5 dir 1, B, aux 1, sources λ1 >= 4 (16), subsets of at most 3 members, targets of size 2000..3000 | queued 2026-11-09 11:00 |
| d9_555_B_p5_mid | 5x5x5, B, aux 1, sources λ1 >= 4 (16), subsets of at most 3 members, targets of size 2000..3000 | queued 2026-11-09 14:55 |
| d9_455_dir1_B_p5_mid2 | 4x5x5 dir 1, B, aux 1, sources λ1 >= 4 (16), subsets of at most 3 members, targets of size 3000..4000 | queued 2026-11-09 18:45 |
| d9_555_B_p5_mid2 | 5x5x5, B, aux 1, sources λ1 >= 4 (16), subsets of at most 3 members, targets of size 3000..4000 | queued 2026-11-10 02:30 |
| d9_455_dir0_B_p5_mid2 | 4x5x5 dir 0, B, aux 1, sources λ1 >= 4 (14), subsets of at most 3 members, targets of size 3000..4000 | queued 2026-11-10 03:50 |
| d9_455_dir0_B_p5_mid3, _mid4 | 4x5x5 dir 0, B, aux 1, sources λ1 >= 4 (14), subsets of at most 3 members, targets of size 4000..5000 and 5000..6000 | queued 2026-11-10 12:50 and 13:16 |
| d9_455_dir0_B_p5_mid5 | 4x5x5 dir 0, B, aux 1, sources λ1 >= 4 (14), subsets of at most 3 members, targets of size 6000..8000 | queued 2026-11-10 23:22 |
| d9_455_dir0_B_p5_mid6 | 4x5x5 dir 0, B, aux 1, sources λ1 >= 4 (14), subsets of at most 3 members, targets of size 8000..11000 | queued 2026-11-10 23:56 |
| d9_455_dir0_B_p5_all | 4x5x5 dir 0, B, aux 1, sources λ1 >= 4 (14), every subset of the members at levels 1 and g, targets of size <= 2000 | queued 2026-11-21 23:33 |
| d9_555_B_p5_all | 5x5x5, B, aux 1, sources λ1 >= 4 (16), every subset of the members at levels 1 and g (`--exhaust 16`), targets of size <= 2000 | queued 2026-11-22 05:08 |
| d9_455_dir1_B_p5_all | 4x5x5 dir 1, B, aux 1, sources λ1 >= 4 (16), every subset of the members at levels 1 and g (`--exhaust 16`), targets of size <= 2000 | queued 2026-11-22 09:49 |
| d9_455_dir0_B_p5_mid_all | 4x5x5 dir 0, B, aux 1, sources λ1 >= 4 (14), every subset of the members at levels 1 and g, targets of size 2000..3000 | queued 2026-11-22 15:51 |
| d9_555_B_p5_mid_all | 5x5x5, B, aux 1, sources λ1 >= 4 (16), every subset of the members at levels 1 and g (`--exhaust 16`), targets of size 2000..3000 | queued 2026-11-23 15:09 |
| d9_455_dir1_B_p5_mid_all | 4x5x5 dir 1, B, aux 1, sources λ1 >= 4 (16), every subset of the members at levels 1 and g (`--exhaust 16`), targets of size 2000..3000 | queued 2026-11-23 17:45 |
| d9_455_dir0_AE | A: fixed source, sums over targets (aux 1: Kronecker spaces on the target side; aux 2: shared X = C^2 on the source side, "family C"); E: reshaped single components (Ψ generic in M^*⊗X^*⊗Y, k, l >= 2) | shares the flattening cache with d9_455_dir0_B; every transposed pair {(μ,ν), (ν,μ)} at both levels (the C^5 d=5 family-A hit for 7 vs 8 was such a pair); 4000 random pairs, one greedy run and (from 2026-10-25, after three container restarts lost the (7,2) aux-2 lattice) 100 random subsets ((7,1,1) aux 1: all pairs; all 14000 pairs of (7,1,1) aux 2 took > 4.5 h, so the job was restarted with these settings) |

Estimated evaluation cost (from the timing of ((8,1),(5,3,1),(5,3,1)): 24.5 s per functional for 448 x 4708 samples): dir 0
about 6 core-hours, dir 1 and 555 with size <= 6000 about 15 and 18 core-hours; all targets of dir 1 / 555 would be
about 90 / 120 core-hours.  Sources with λ1 >= 6 (`pattern:3`): dir 0 about 18 core-hours at size <= 6000.

## Results

See `STATUS.md`.
