# degree-9 combined flattenings: status

Started 2026-10-22 20:54 UTC (runner `d9_jobs.py jobs_d9.txt 4`).  Live logs in `logs/jobs/` (untracked), snapshots in
`logs/jobs_snapshot/` (with `report.md`).  Hits: `grep SEPARATES logs/jobs_snapshot/*.log`.  Summary table: `python3 d9_report.py`.

## Finished

* **d9_455_dir0_B** (4x5x5, source the C^4 factor, rank 8 vs 9; sources (8,1), (7,2), (7,1,1); family B with the Kronecker
  spaces on the source side (aux 1) and family D (shared Y = C^2, aux 2)): all 304 targets, both aux, 608 lattices
  (members per target: 77 with 1, 96 with 2, 131 with 3), every subset at every combination of the levels 1 and g
  (4874 subsets): **no separation** (largest drop 0).  2026-10-23 18:54 UTC.

* **d9_455_dir1_B** (4x5x5, source a C^5 factor, rank 8 vs 9; sources (8,1), (7,2), (7,1,1); family B, aux 1): the 164
  targets of compressed size <= 6000 (the other 78 are in d9_455_dir1_B_big), every subset at every combination of the
  levels 1 and g: **no separation**.  2026-10-23 20:30 UTC.

* **d9_555_B** (5x5x5, rank 9 vs 10; sources (8,1), (7,2), (7,1,1); family B, aux 1): the 198 targets of compressed size
  <= 6000 (the other 106 are in d9_555_B_big), every subset at every combination of the levels 1 and g: **no separation**.
  2026-10-23 22:50 UTC.

* **d9_455_dir0_AE** (4x5x5, source the C^4 factor, rank 8 vs 9; sources (8,1), (7,2), (7,1,1)): family A (fixed source,
  sums over targets) with the Kronecker spaces on the target side (aux 1) and with a shared X = C^2 on the source side
  (aux 2, family C), 6 lattices of 133-269 targets, 26591 subsets in all (saturated targets dropped, all transposed pairs,
  4000 random pairs, triples, random subsets, one greedy run); family E (reshaped single components, every k x l grid,
  k, l >= 2) on all 238 components with g >= 2: **no separation**.  2026-10-25 23:45 UTC.

* **d9_455_dir0_B_p3** (4x5x5, source the C^4 factor, rank 8 vs 9; sources lam_1 >= 6: (8,1), (7,2), (7,1,1), (6,3), (6,2,1),
  (6,1,1,1); family B, aux 1): 382 targets of compressed size <= 8000 (44 larger ones skipped), every subset of the sources at
  the levels 1 and g (`--exhaust 14`), 20475 subsets: **no separation**.  2026-11-02 11:40 UTC.

* **d9_455_dir0_B_p3_big** (4x5x5, source the C^4 factor, rank 8 vs 9; sources lam_1 >= 6; family B, aux 1): the 44 targets of
  compressed size 8888..14340 that d9_455_dir0_B_p3 skipped (6 members each), every subset of the members at the levels 1 and g
  (`--exhaust 14`), 6036 subsets: **no separation** (largest drop 0).  2026-11-22 14:28 UTC (10 parts; two OOM kills, at 6.8
  and 9.85 GB, the last 4 targets alone with hint 11.76 GB; a fresh container on 2026-11-21 cost target 41 once).  **With
  d9_455_dir0_B_p3 every one of the 426 dir-0 targets of the lam_1 >= 6 sources is done, with every subset of its members.**

* **d9_555_B_p3** (5x5x5, rank 9 vs 10; sources lam_1 >= 6; family B, aux 1): 159 targets of compressed size <= 8000 (267 larger
  ones skipped), every subset of the sources at the levels 1 and g, 3503 subsets: **no separation**.  2026-11-02 13:10 UTC.

* **d9_455_dir0_B_p4** (4x5x5, source the C^4 factor, rank 8 vs 9; sources lam_1 >= 5: (8,1), (7,2), (7,1,1), (6,3), (6,2,1),
  (6,1,1,1), (5,4), (5,3,1), (5,2,2), (5,2,1,1); family B, aux 1): the 205 targets of compressed size <= 3000 (279 larger
  ones skipped; members per target after dropping saturated ones: 36 with 1, 18 with 2, 17 with 3, 34 with 4, 41 with 5,
  22 with 6, 18 with 7, 6 with 8, 4 with 9, 9 with 10), every subset of at most 3 members at the levels 1 and g
  (`--exhaust 14 --maxsub 3`), 12013 subsets: **no separation** (largest drop 0).  2026-11-03 03:48 UTC, 3.1 h.

* **d9_455_dir0_B_p5** (4x5x5, source the C^4 factor, rank 8 vs 9; sources lam_1 >= 4 (14: also (4,4,1), (4,3,2), (4,3,1,1),
  (4,2,2,1)); family B, aux 1): the 149 targets of compressed size <= 2000 (361 larger ones skipped; members per target after
  dropping saturated ones from 1 to 14), every subset of at most 3 members at the levels 1 and g, 14494 subsets: **no
  separation** (largest drop 0).  2026-11-03 07:50 UTC, 1.9 h.

* **d9_455_dir0_B_p5_all** (4x5x5, source the C^4 factor, rank 8 vs 9; sources lam_1 >= 4 (14); family B, aux 1): the same 149
  targets of compressed size <= 2000 as d9_455_dir0_B_p5 (members per target after dropping saturated ones from 1 to 14), now
  with EVERY subset of the members at the levels 1 and g (`--exhaust 14`, no `--maxsub`; supersets of a saturated subset are
  pruned), 75816 subsets: **no separation** (largest drop 0).  2026-11-22 05:05 UTC, 5.6 h, next to d9_455_dir0_B_p3_big.

* **d9_555_B_p4** (5x5x5, rank 9 vs 10; sources lam_1 >= 5 (11: also (5,4), (5,3,1), (5,2,2), (5,2,1,1), (5,1,1,1,1)); family B,
  aux 1): the 67 targets of compressed size <= 3000 (419 larger ones skipped; members per target after dropping saturated ones:
  32 with 1, 10 with 2, 4 with 3, 2 with 4, 2 with 5, 4 with 9, 5 with 10, 8 with 11), every subset of at most 3 members at the
  levels 1 and g, 2584 subsets: **no separation** (largest drop 0).  2026-11-08 14:32 UTC, 7.4 h in all.

* **d9_555_B_p5** (5x5x5, rank 9 vs 10; sources lam_1 >= 4 (16: also (4,4,1), (4,3,2), (4,3,1,1), (4,2,2,1), (4,2,1,1,1)); family B,
  aux 1): the 53 targets of compressed size <= 2000 (461 larger ones skipped; members per target after dropping saturated ones
  from 1 to 16), every subset of at most 3 members at the levels 1 and g, 1732 subsets: **no separation** (largest drop 0).
  2026-11-08 16:59 UTC, 3.1 h.

* **d9_555_B_p5_all** (5x5x5, rank 9 vs 10; sources lam_1 >= 4 (16); family B, aux 1): the same 53 targets of compressed size
  <= 2000 as d9_555_B_p5 (members per target after dropping saturated ones from 1 to 16), now with EVERY subset of the members
  at the levels 1 and g (`--exhaust 16`; supersets of a saturated subset are pruned), 9112 subsets: **no separation** (largest
  drop 0).  2026-11-22 09:48 UTC, 4.7 h, next to d9_455_dir0_B_p3_big.

* **d9_555_B_p5_mid_all** (5x5x5, rank 9 vs 10; sources lam_1 >= 4 (16); family B, aux 1): the 22 targets of compressed size
  2000..3000 of d9_555_B_p5_mid (sizes 2033..2808; members 1 (8 targets), 3, 4, 5, 6 (2 each), 15 (2) and 16 (4)), with EVERY
  subset of the members at the levels 1 and g (`--exhaust 16`), 330218 subsets ("tested"; targets 9 and 18 include ~1000
  re-walked at the 11-28 restarts, README 2026-11-29 05:20; e.g. target 18 33111|33111, 16 members: 132099 for 2 x 65535):
  **no separation** (largest drop 0).  2026-12-01 11:43 UTC (started 2026-11-23 15:09; 10 parts; paused 11-23 and 11-30
  16:22..23:24).  With d9_555_B_p5_all: every subset for all lam_1 >= 4 5x5x5 targets of size <= 3000.

* **d9_555_B_p5_mid2_all** (5x5x5, rank 9 vs 10; sources lam_1 >= 4 (16); family B, aux 1): the 14 targets of compressed
  size 3000..4000 of d9_555_B_p5_mid2 (sizes 3158..3858), with EVERY subset of the members at the levels 1 and g (`--exhaust 16`):
  8 targets walked (members 5, 5, 13, 14, 14, 14, 15, 16; 311527 subsets "tested", e.g. 3222|32211 with 16 members 131101),
  the other 6 SKIPPED as mirrors (--skip-mirror from 12-12 07:35): **no separation** (largest drop 0).  2026-12-13 10:48 UTC
  (started 2026-12-01 12:20; 14 parts; from 12-12 23:08 with --enum-undo --direct-skip --prune-sat, from 12-13 00:41 with the
  dominant / equal-member prunings: 51111|33111 then took 68 min).  With d9_555_B_p5_all and _mid_all: every subset for all
  lam_1 >= 4 5x5x5 targets of size <= 4000.

* **d9_555_D** (5x5x5, rank 9 vs 10; sources lam_1 >= 7: (8,1), (7,2), (7,1,1); family D = family B with --aux 2, the
  sum over the sources of a fixed target through a shared Y = C^2 on the target side): the 190 targets of aux-2 compressed size
  <= 6000 (98 lattices of size 58..5783 computed, 92 mirrors skipped; members 1..3), every subset at every combination of the
  levels 1 and g (`--allsub 3`; 52 lattices direct on rank 9, `--direct-skip`), 356 subsets: **no separation** (largest drop
  0).  2026-12-13 15:36 UTC (started 10:56, 16928 s, one part, peak RSS 1.42 GB).  The other 114 targets (size 6308..22063 at
  aux 2) are queued in bands (d9_555_D_mid: 6000..9000).

* **d9_455_dir1_D** (4x5x5, source a C^5 factor, rank 8 vs 9; sources lam_1 >= 7; family D = family B with --aux 2): the
  160 targets of aux-2 compressed size <= 6000 (sizes 33..5783; members 1..3, 29 with 3), every subset at every combination of
  the levels 1 and g (`--allsub 3`; 87 lattices direct on rank 8, `--direct-skip`), 624 subsets: **no separation** (largest
  drop 0).  2026-12-13 21:29 UTC (started 15:36, 21190 s, one part, peak RSS 1.39 GB).  The other 82 targets (size 6008..22063
  at aux 2) are queued in bands (d9_455_dir1_D_mid: 6000..9000).

* **d9_555_D_mid** (5x5x5, rank 9 vs 10; sources lam_1 >= 7; family D, aux 2): the 23 targets of aux-2 compressed size
  6000..9000 (15 lattices of size 6308..8258, 3 members each, 8 mirrors skipped), every subset at every combination of the
  levels 1 and g (`--allsub 3`; 12 direct on rank 9), 114 subsets: **no separation** (largest drop 0).  2026-12-14 01:35 UTC
  (started 12-13 21:30, 14722 s, peak RSS 2.64 GB).  With d9_555_D: family D done for every 5x5x5 target of aux-2 size <= 9000.

* **d9_555_D_mid2** (5x5x5, rank 9 vs 10; sources lam_1 >= 7; family D, aux 2): the targets of aux-2 compressed size
  9000..12000 (24 lattices of size 9458..11338, 3 members each, 23 mirrors skipped), every subset at every combination of the
  levels 1 and g (`--allsub 3`; 16 direct on rank 9, `--direct-skip`), 255 subsets: **no separation** (largest drop 0).
  2026-12-14 22:12 UTC (started 11:32, 38398 s, one part, peak RSS 4.59 GB).  With d9_555_D and d9_555_D_mid: family D done
  for every 5x5x5 target of aux-2 size <= 12000; the 44 targets above 12000 (12000..22063) remain (d9_555_D_mid3, 12000..16000,
  queued 2026-12-14 22:20, ~8.5 GB by the size^1.74 growth of the peak RSS).

* **d9_455_dir1_B_p5_mid3_all** (4x5x5, source a C^5 factor, rank 8 vs 9; sources lam_1 >= 4 (16); family B, aux 1): the 11
  dir-1 targets of compressed size 4000..5000, every subset of the members at the levels 1 and g (`--exhaust 16 --enum-undo
  --direct-skip --prune-sat --enum-cols`; members equal at the full level are not walked): 72|3222 and 3222|72 (size 4113, 5
  members, 8 subsets each after pruning); 5211|33111 (4208, 15 members, 4 equal at the full level, 65565 subsets, 22006 s);
  4311|51111 (4208, 15 members, 5 equal, 65565 subsets, 13203 s); 4311|3222 (4208, 15 members, 5 equal, 65565 subsets, 24801 s);
  3222|432 (4488, 15 members, 3 equal, 65565 subsets, 24288 s); 711|333 and 333|711 (4508, 5 members) and 72|333 and 333|72
  (4758, 4 members) direct on rank 8 (the members' sum at the full level has the sum of the single dims, so no subset can drop;
  78..132 s each); 3222|522 (4808, 14 members, none equal, 32793 subsets, 24108 s), about 295000 subsets in all:
  **no separation** (largest drop 0).  2026-12-21 09:33 UTC (started 12-20 03:17, one part, 109056 s of target time, peak RSS
  6.0 GB; hint lowered from @9 to @8.5 so that it fit beside the three family E jobs).  With d9_455_dir1_B_p5_all, _mid_all and
  _mid2_all: every subset of the members of every lam_1 >= 4 dir-1 target of compressed size <= 5000 is now tested (the maxsub-3
  run d9_455_dir1_B_p5_mid3 had covered this band with subsets of at most 3 members only).

* **d9_555_B_p5_mid3_all** (5x5x5, rank 9 vs 10; sources lam_1 >= 4 (16); family B, aux 1): the 16 targets of compressed
  size 4000..5000, 9 walked and their 7 mirrors skipped (`--skip-mirror`: 3222|72, 333|711, 32211|42111, 22221|5211, 333|72,
  3222|51111, 22221|441), every subset of the members at the levels 1 and g (`--exhaust 16 --enum-undo --direct-skip
  --prune-sat --enum-cols`; members equal at the full level are not walked): 72|3222 (size 4113, 5 members, 8 subsets after
  pruning, 160 s); 711|333 (4508, 5 members, direct on rank 9, 156 s); 5211|22221 (4733, 11 members, none equal, 4116
  subsets, 15597 s); 42111|32211 (4733, 16 members, 4 equal at the full level, 131104 subsets, walked in full in part 2,
  12-23 11:08..12-24 17:29; the first run's 97969 subsets were lost with the cache); 72|333 (4758, 4 members, direct on rank
  9, 271 s); 51111|51111 (4908, 16 members, 7 equal, 131101 subsets, 5416 s); 51111|3222 (4908, 12 members, none equal, 8214
  subsets, 22072 s); 441|22221 (4908, 10 members, none equal, 2063 subsets, 9067 s); 3222|3222 (4908, 16 members, [531]=[621]
  equal at the full level, 131102 subsets, 68617 s: members 12-25 03:43..06:34, full level to 12:08, level 1 to 22:47),
  407721 subsets in all: **no separation** (largest drop 0).  2026-12-25 22:47 UTC (started 12-21 09:34; part 1 until the
  jobs stopped on 12-21 between 20:42 and 21:33, part 2 from the restart of 12-23 11:08, 214742 s; peak RSS 5.4 GB).  With
  d9_555_B_p5_all, _mid_all and _mid2_all: every subset of the members of every lam_1 >= 4 5x5x5 target of compressed size
  <= 5000 is now tested (the maxsub-3 run d9_555_B_p5_mid3 had covered this band with subsets of at most 3 members only).
* **d9_455_dir1_D_mid3** (4x5x5, source a C^5 factor, rank 8 vs 9; sources lam_1 >= 7; family D, aux 2): the 28 targets of
  aux-2 compressed size 12000..16000 (4311|42111 of size 12608, 21 of size 13813, 6 of size 15353: 3321|4221, 4221|3321, 432|4311,
  4311|432, 4311|4221, 4221|4311; 3 members each; no mirror skipping in dir 1), every subset at every combination of the levels 1
  and g (`--allsub 3`; 14 lattices direct on rank 8, `--direct-skip`, the other 14 walked, 18 subsets each), 350 subsets:
  **no separation** (largest drop 0).  2026-12-20 03:14 UTC (started 12-18 20:45, three parts (container restarts 12-18 ~23:37
  and 12-19 ~19:51, the second cost ~1.5 h of 3321|432), 104637 s of target time, 300 s to 6854 s each (the size-15353 targets
  4607..6854 s), peak RSS 7.4 GB).  With d9_455_dir1_D, _mid and _mid2: family D done for every dir-1 target of aux-2 size
  <= 16000.  The 6 above remain, all diagonal: 621|621, 432|432 (size 19588), 531|531, 5211|5211, 4311|4311, 4221|4221 (22063);
  by the size^1.74 growth of the peak RSS ~11 and ~14 GB, i.e. a machine to themselves (not queued).

* **d9_555_D_mid3** (5x5x5, rank 9 vs 10; sources lam_1 >= 7; family D, aux 2): the targets of aux-2 compressed size
  12000..16000 (18 lattices: 15 of size 13813, 3 of size 15353 (432|4311, 4311|4221, 4221|3321), 3 members each; 18 mirrors
  skipped), every subset at every combination of the levels 1 and g (`--allsub 3`; 11 direct on rank 9, `--direct-skip`), 203
  subsets: **no separation** (largest drop 0).  2026-12-18 20:44 UTC (started 12-17 20:18, three parts (container restarts
  12-18 01:21 and 08:23), ~24.4 h, peak RSS 7.4 GB on the size-15353 targets).  With d9_555_D, d9_555_D_mid and d9_555_D_mid2:
  family D done for every 5x5x5 target of aux-2 size <= 16000.  The 8 targets above remain, all diagonal (mu = nu): 621|621,
  432|432, 3321|3321 (size 19588), 42111|42111 (22058), 531|531, 5211|5211, 4311|4311, 4221|4221 (22063); by the size^1.74
  growth of the peak RSS they need ~11 and ~14 GB, i.e. a machine to themselves (not queued).

* **d9_455_dir1_D_mid** (4x5x5, source a C^5 factor, rank 8 vs 9; sources lam_1 >= 7; family D, aux 2): the 15 targets of
  aux-2 compressed size 6000..9000 (sizes 6008..8258; members 2..3), every subset at every combination of the levels 1 and g
  (`--allsub 3`; 13 lattices direct on rank 8, `--direct-skip`; 4311|33111 and 4221|42111 walked, 18 subsets each), 114 subsets:
  **no separation** (largest drop 0).  2026-12-14 04:36 UTC (started 01:35, 10866 s, peak RSS 2.67 GB).  With d9_455_dir1_D:
  family D done for every dir-1 target of aux-2 size <= 9000; the other 67 (33 of size 9000..12000, 28 of 12000..16000, 6
  above) are queued in bands (d9_455_dir1_D_mid2: 9000..12000).

* **d9_455_dir1_D_mid2** (4x5x5, source a C^5 factor, rank 8 vs 9; sources lam_1 >= 7; family D, aux 2): the 33 targets of
  aux-2 compressed size 9000..12000 (sizes 9798..11338, 3 members each), every subset at every combination of the levels 1 and g
  (`--allsub 3`; 28 lattices direct on rank 8, `--direct-skip`; 3321|3321 (27 subsets), 5211|51111, 6111|5211, 5211|6111 and
  4221|522 (18 each) walked), 294 subsets: **no separation** (largest drop 0).  2026-12-15 18:46 UTC (started 03:58, 53248 s, one
  part, peak RSS ~4.6 GB).  With d9_455_dir1_D and d9_455_dir1_D_mid: family D done for every dir-1 target of aux-2 size <= 12000;
  the 28 of 12000..16000 are queued (d9_455_dir1_D_mid3, @8.5, after d9_555_D_mid3), 6 above 16000 remain.

* **d9_455_dir1_B_p4** (4x5x5, source a C^5 factor, rank 8 vs 9; sources lam_1 >= 5 (11); family B, aux 1): the 75 targets of
  compressed size <= 3000 (307 larger ones skipped; members per target after dropping saturated ones from 1 to 11), every subset
  of at most 3 members at the levels 1 and g, 4381 subsets: **no separation** (largest drop 0).  2026-11-08 19:42 UTC, 10 h in all.

* **d9_455_dir1_B_p5** (4x5x5, source a C^5 factor, rank 8 vs 9; sources lam_1 >= 4 (16); family B, aux 1): the 61 targets of
  compressed size <= 2000 (342 larger ones skipped; members per target after dropping saturated ones from 1 to 16), every subset
  of at most 3 members at the levels 1 and g, 7603 subsets: **no separation** (largest drop 0).  2026-11-08 22:01 UTC, 7.5 h.

* **d9_455_dir1_B_p5_all** (4x5x5, source a C^5 factor, rank 8 vs 9; sources lam_1 >= 4 (16); family B, aux 1): the same 61
  targets of compressed size <= 2000 as d9_455_dir1_B_p5 (members per target after dropping saturated ones from 1 to 16), now
  with EVERY subset of the members at the levels 1 and g (`--exhaust 16`; supersets of a saturated subset are pruned), 125399
  subsets: **no separation** (largest drop 0).  2026-11-23 17:13 UTC, 31.4 h (the 14-member targets 4221|33111 and its kin
  took ~9 h each).  With d9_455_dir0_B_p5_all and d9_555_B_p5_all: every subset of the members for all lam_1 >= 4 targets of
  size <= 2000 in all three settings, no separation.

* **d9_455_dir1_B_p5_mid_all** (4x5x5, source a C^5 factor, rank 8 vs 9; sources lam_1 >= 4 (16); family B, aux 1): the 22
  targets of compressed size 2000..3000 of d9_455_dir1_B_p5_mid (sizes 2108..2888; members 1 (8 targets), 3 (2), 4, 5, 6, 10
  (1 each), 11 (2), 13 (1), 15 (4) and 16 (1)), with EVERY subset of the members at the levels 1 and g (`--exhaust 16`),
  313187 subsets ("tested"; target 20 4311|32211 (15 members) includes 15744 re-walked at the 11-28 restarts, README
  2026-11-29 05:20: 81308 for 2 x 32767): **no separation** (largest drop 0).  2026-12-01 21:09 UTC (started 2026-11-23
  17:45; 10 parts; paused 11-30 16:20..23:24).  With d9_455_dir1_B_p5_all: every subset for all lam_1 >= 4 dir-1 targets of
  size <= 3000.  So every subset of the members of every lam_1 >= 4 target of size <= 3000 is now tested in all three
  settings (dir 0 up to 4000), with no separation.

* **d9_455_dir1_B_p5_mid2_all** (4x5x5, source a C^5 factor, rank 8 vs 9; sources lam_1 >= 4 (16); family B, aux 1): the 11
  targets of compressed size 3000..4000 of d9_455_dir1_B_p5_mid2 (sizes 3008..3928; members 16 (4 targets), 15, 14, 13, 10, 9
  and 5 (2)), with EVERY subset of the members at the levels 1 and g (`--exhaust 16`), 642401 subsets "tested" (e.g.
  4221|42111 131104, 6111|51111 131095; the last target 3222|441, 13 members, 16407 in 11145 s): **no separation** (largest
  drop 0).  2026-12-14 08:09 UTC (started 2026-12-01 22:13; 13 parts; from 12-12 23:08 with --enum-undo --direct-skip
  --prune-sat, from 12-13 00:41 with the dominant / equal-member prunings).  With d9_455_dir1_B_p5_all and _mid_all: every
  subset for all lam_1 >= 4 dir-1 targets of size <= 4000, so every subset of every lam_1 >= 4 target of size <= 4000 is now
  tested in all three settings (dir 0 up to 8000).  Next band queued: d9_455_dir1_B_p5_mid3_all and d9_555_B_p5_mid3_all
  (4000..5000).

* **d9_555_E** (5x5x5, rank 9 vs 10; sources lam_1 >= 6 (6); family E: one component (lam, mu, nu) with g >= 2, reshaped by a
  generic Psi in M^* (x) X^* (x) Y, every k x l grid with 2 <= k, l <= g; `--no-cache-write`): of the 1764 ordered components,
  933 have g >= 2 (354, 248, 88, 98, 54, 22, 14, 15, 8, 16, 8, 4, 4 with g = 2..14).  299 grids tested, every one with equal
  dims on ranks 9 and 10 (exact): **no separation**.  But 11663 grids were SKIPPED as above `--emax 4e7` entries: only 130
  components had a grid tested (72, 33, 11, 4, 7, 2, 1 with g = 2, 3, 4, 5, 6, 8, 13; 41 of them partly), the other 803
  none (e.g. ((6,2,1), (4,2,2,1), (4,2,2,1)), g = 14, dims 2625 x 230400).  So family E on 5x5x5 is largely untested.
  2026-12-14 11:32 UTC (started 02:18, 33210 s, one part, RSS <= 1.2 GB).

* **d9_455_dir1_E** (4x5x5, source a C^5 factor, rank 8 vs 9; sources lam_1 >= 6; family E, `--no-cache-write`): 727
  components with g >= 2 (282, 190, 66, 76, 42, 18, 9, 13, 6, 12, 7, 2, 4 with g = 2..14).  494 grids tested, every one with
  equal dims on ranks 8 and 9 (exact): **no separation**; 8826 grids SKIPPED above `--emax 4e7`: 150 components had a grid
  tested (41 of them partly; up to g = 12), 577 none.  2026-12-14 14:00 UTC (started 04:37, 33773 s, one part, RSS <= 1.1
  GB).  Its skipped grids are re-run by d9_455_dir1_E_trim (`--etrim`).

* **d9_455_dir0_E_p3** (4x5x5, source the C^4 factor, rank 8 vs 9; sources lam_1 >= 6; family E, `--no-cache-write`): 933
  components with g >= 2 (354, 248, 88, 98, 54, 22, 14, 15, 8, 16, 8, 4, 4 with g = 2..14).  5189 grids tested, every one with
  equal dims on ranks 8 and 9 (exact): **no separation**; 6773 grids SKIPPED above `--emax 4e7`: every component had a grid
  tested (671 all of them, 262 partly; up to g = 14).  2026-12-15 19:51 UTC (started 12-14 08:09, two parts (container restart
  12-15 01:14), ~35 h, RSS <= 1.2 GB).  Its skipped grids are re-run by d9_455_dir0_E_trim (`--etrim`), the sources lam_1 = 4, 5
  by d9_455_dir0_E_p5.

* **d9_455_dir0_E_trim** (4x5x5, source the C^4 factor, rank 8 vs 9; sources lam_1 >= 6; family E with `--etrim --emax 6e7`):
  the 933 components of d9_455_dir0_E_p3 again, with trimmed samples, so that grids above the plain `--emax` fit.  Of the 11962
  grids 2655 computed and 9111 forced by saturation, all with equal dims on ranks 8 and 9: **no separation**; 0 mismatches with
  d9_455_dir0_E_p3 on its 5189 computed grids, 6577 of its 6773 skipped grids newly covered; 196 grids (in 9 components) still
  above `--emax 6e7` (924 components complete).  2026-12-16 02:50 UTC (started 12-15 18:46, two parts (container restart 12-16
  00:44), ~8 h).  With d9_455_dir0_E_p3: family E (one component, every k x l grid) done for every dir-0 component of sources
  lam_1 >= 6 except those 196 grids; the sources lam_1 = 4, 5 were run by d9_455_dir0_E_p5 (see below).

* **d9_455_dir0_E_p5** (4x5x5, source the C^4 factor, rank 8 vs 9; sources lam_1 >= 4 (14); family E, `--no-cache-write`, plain
  samples, `--emax 4e7`): of the 5147 ordered components the 933 with sources lam_1 >= 6 were skipped (d9_455_dir0_E_p3 / _trim);
  2628 new components with g >= 2 (sources lam_1 = 4, 5).  46874 grids computed, every one with equal dims on ranks 8 and 9
  (exact): **no separation**; 109344 grids SKIPPED above `--emax 4e7` (1596 components complete, 1016 partly, 16 with no grid
  tested).  2026-12-24 04:55 UTC (started 12-15 19:51, eight parts: container restarts, a wait for a slot 12-17 20:18 .. 12-18
  02:40, the 12-21 move to a new container; last part 64042 s; RSS up to about 1.6 GB in its last parts).  It ran without
  `--etrim`, so its skipped grids are re-run with trimmed samples by d9_455_dir0_E_trim5 and d9_455_dir0_E_trim4 (sources
  lam_1 = 5 and 4, started 12-24 04:58).

* **d9_455_dir0_E_trim5** (4x5x5, source the C^4 factor, rank 8 vs 9; sources 54, 531, 522, 5211; family E with `--etrim
  --emax 4e7`): the 1214 components with g >= 2 of these sources (those of d9_455_dir0_E_p5 with lam_1 = 5) again, with trimmed
  samples.  6050 grids computed and 49026 forced by saturation, all with equal dims on ranks 8 and 9 (exact): **no separation**;
  1159 components complete, 55 partly (3478 grids above emax 4e7, all with source 531); 0 mismatches with d9_455_dir0_E_p5 on the
  4036 grids both computed, and 41701 of the 45179 grids it had skipped now covered.  2026-12-24 19:56 UTC (started 04:58, one
  part, 53931 s, RSS <= 1.0 GB).  With d9_455_dir0_E_trim4 and d9_455_dir0_E_trim (lam_1 >= 6), family E for 4x5x5 dir 0 now
  has every grid tested in 3497 of its 3561 components; the 64 others (3674 grids) are queued as d9_455_dir0_E_emax1e8.

* **d9_455_dir0_E_trim4** (4x5x5, source the C^4 factor, rank 8 vs 9; sources 441, 432, 4311, 4221; family E with `--etrim
  --emax 4e7`): the 1414 components with g >= 2 of these sources (those of d9_455_dir0_E_p5 with lam_1 = 4) again, with trimmed
  samples.  8660 grids computed and 89004 forced by saturation, all with equal dims on ranks 8 and 9 (exact): **no separation**;
  **no grid skipped**, every component complete; 0 mismatches with d9_455_dir0_E_p5 on the 7147 grids both computed, all 64165
  grids it had skipped now covered.  2026-12-24 10:28 UTC (started 04:58, one part, 19845 s, RSS <= 0.4 GB).  So family E (one
  component, every k x l grid) is done in full for the dir-0 sources with lam_1 = 4; lam_1 = 5 is run by d9_455_dir0_E_trim5.

* **d9_455_dir0_E_emax1e8** (4x5x5, source the C^4 factor, rank 8 vs 9; sources lam_1 >= 4 (14); family E with `--etrim
  --emax 1e8`, `--resume` skipping the 3497 complete components): the 64 dir-0 components that still had grids above the
  earlier emax (3674 grids; 55 with source 531, 9 with source 621; g from 11 to 21).  943 grids computed and 12645 forced by
  saturation, all with equal dims on ranks 8 and 9 (exact): **no separation**; 59 components now complete, 5 partly (176 grids
  still above emax 1e8, all with source 531 and g = 18 or 21), so 3498 of the 3674 grids are now covered.  2026-12-26 07:28 UTC
  (started 12-25 22:47, one part, 31286 s, RSS <= 2.2 GB).  Family E for 4x5x5 dir 0 now has every grid tested in 3556 of its
  3561 components.
* **d9_555_E_emax1e8_f** (5x5x5, rank 9 vs 10; family E with `--etrim --emax 1e8`, `--resume` skipping the components
  complete in earlier passes and those done by the other emax-1e8 jobs; half of the 12 components of source 531 that
  d9_555_E_emax1e8 had left at 01-01 01:28, logs/resume/splita_skipKeep.log): 6 components, 6 grids computed and 91 forced
  by saturation, all with equal dims on ranks 9 and 10: **no separation**; all 6 only partly done (1492 grids still above
  emax 1e8; g 16 to 21).  2027-01-01 06:53 UTC (started 01:28, one part, 19463 s, skipping 4173; RSS <= 1.9 GB).  **With it
  the whole 5x5x5 family E pass at emax 1e8 is done** (jobs d9_555_E_emax1e8 and _b to _g, 12-24 10:30 to 01-01 06:53): all
  1817 components that still had grids above the earlier emax (the other 2368 with g >= 2 were complete before, see
  logs/resume/complete_555.log), 7766 grids computed and 67886 forced by saturation, all equal; 510 components now complete,
  1307 partly (80755 grids still above emax 1e8; by source 531: 17746, 4311: 16131, 5211: 14135, 432: 11220, 4221: 8078,
  621: 6802, 522: 4936, 63: 855, 441: 569, 72: 158, 54: 123, 711: 2).  Together with the 4x5x5 dir-1 pass (1177 components,
  5469 computed, 50037 sat, all equal, 59584 still above emax; d9_455_dir1_E_emax1e8_b above): no combined family E
  flattening up to emax 1e8 separates rank 9 from 10 on 5x5x5 or rank 8 from 9 on 4x5x5 (dir 1).  After it the runner
  started d9_555_B_big (see Running).
* **d9_555_E_emax1e8_g** (5x5x5, rank 9 vs 10; family E with `--etrim --emax 1e8`, `--resume` skipping the components
  complete in earlier passes and those done by the other emax-1e8 jobs; 3 of the 5 components of source 531 that
  d9_555_E_emax1e8_d had left at 01-01 03:52, logs/resume/splitd_skipKeep.log): 3 components (531|4311|5211,
  531|42111|4221, 531|4221|4221), 3 grids computed and 53 forced by saturation, all with equal dims on ranks 9 and 10: **no
  separation**; all 3 only partly done (992 grids still above emax 1e8; g 19 to 21).  2027-01-01 06:28 UTC (started 03:52,
  one part, 9332 s, skipping 4182; RSS <= 1.9 GB).  Its core stays idle (1 component left, in _f).
* **d9_555_E_emax1e8** (5x5x5, rank 9 vs 10; family E with `--etrim --emax 1e8`, `--resume` skipping the components
  complete in earlier passes (logs/resume/complete_555.log) and those done by the other emax-1e8 jobs; the first job of the
  5x5x5 emax-1e8 pass: all sources until the split of 12-26 07:31, then 81, 531, 522, 4311, 54, 441, 72, 6111, 51111, from
  the three-way split of 12-29 12:46 531, 441, 72, 4221, from 12-31 06:00 only its half of 531 (the other went to _d), and
  from 01-01 01:28 only its half of what it had left (the other went to _f)): 823 components in its 8 parts (198 in part 1,
  before the split of 12-26; 625 since), 3600 grids computed and 27933 forced by saturation, all with equal dims on ranks 9
  and 10: **no separation**; 279 components now complete, 544 partly (23199 grids still above emax 1e8; by source 531: 9734,
  4221: 6802, 4311: 3444, 522: 1183, 441: 569, 5211: 556, 432: 354, 621: 304, 72: 158, 54: 47, 63: 46, 711: 2; g from 2 to
  28).  2027-01-01 05:36 UTC (started 12-24 10:30, eight parts across the container restarts of 12-26 08:25, 12-27 03:27 and
  12-31 21:32 and the stops at the splits of 12-26 07:31, 12-29 13:03, 12-31 06:42 and 01-01 01:44; the last 13885 s,
  skipping 3724; RSS <= 3.0 GB).  Its core stays idle (2 components left, one each in _f and _g).
* **d9_555_E_emax1e8_d** (5x5x5, rank 9 vs 10; family E with `--etrim --emax 1e8`, `--resume` skipping the components
  complete in earlier passes and those done by the other emax-1e8 jobs; source 531 only: half of what d9_555_E_emax1e8 had
  left of it at the split of 12-31 06:00 (logs/resume/split531_skipA.log), and from 01-01 04:00 only its part of that half
  (3 went to d9_555_E_emax1e8_g)): 35 components, 35 grids computed and 412 forced by saturation, all with equal dims on
  ranks 9 and 10: **no separation**; all 35 only partly done (5528 grids still above emax 1e8; g from 10 to 21).
  2027-01-01 05:05 UTC (started 12-31 05:58, three parts across the container restart of 12-31 21:32 and the stop at the
  split of 01-01 04:00, the last 3843 s, skipping 4111; RSS <= 2.5 GB).  Its core stays idle (6 components left).
* **d9_555_E_emax1e8_e** (5x5x5, rank 9 vs 10; family E with `--etrim --emax 1e8`, `--resume` skipping the components
  complete in earlier passes and those done by the other emax-1e8 jobs; half of what d9_555_E_emax1e8_b (sources 621, 5211,
  432) had left at the split of 12-31 13:08, logs/resume/splitb_skipKeep.log): 29 components, 78 grids computed and 1292
  forced by saturation, all with equal dims on ranks 9 and 10: **no separation**; all 29 only partly done (4859 grids
  still above emax 1e8; by source 621: 1752, 5211: 1597, 432: 1510; g from 9 to 25).  2027-01-01 03:51 UTC (started
  12-31 13:08, two parts across the container restart of 12-31 21:32, the last 22708 s, skipping 4137; RSS <= 2.5 GB).
  Its core went to d9_555_E_emax1e8_g (3 of the 5 components _d had left).
* **d9_555_E_emax1e8_b** (5x5x5, rank 9 vs 10; family E with `--etrim --emax 1e8`, `--resume` skipping the components
  complete in earlier passes and those done by the other emax-1e8 jobs; the second half of the 5x5x5 emax-1e8 pass from the
  split of 12-26 07:31, sources 621, 5211, 432, 63, 4221, 711, 42111, from the three-way split of 12-29 12:46 621, 5211, 432
  only, and from 12-31 13:08 only its half of what was left of those (the other half went to d9_555_E_emax1e8_e)): 702
  components, 3051 grids computed and 26576 forced by saturation, all with equal dims on ranks 9 and 10: **no separation**;
  205 components now complete, 497 partly (27547 grids still above emax 1e8; by source 5211: 11982, 432: 9356, 621: 4746,
  4221: 1276, 63: 187; g from 3 to 25).  2027-01-01 01:26 UTC (started 12-26 07:31, six parts across the container restarts
  of 12-26 08:25, 12-27 03:27 and 12-31 21:32 and the stops at the splits of 12-29 12:46 and 12-31 13:24; the last part
  13999 s, skipping 3290; RSS <= 2.6 GB since 12-31 13:25).  Its core went to d9_555_E_emax1e8_f (half of what was left of
  d9_555_E_emax1e8).
* **d9_555_E_emax1e8_c** (5x5x5, rank 9 vs 10; family E with `--etrim --emax 1e8`, `--resume` skipping the components
  complete in earlier passes and those done by the other emax-1e8 jobs; sources 4311, 522, 54, 63, 711, taken over from the
  other two jobs at the three-way split of 12-29 12:46): 219 components, 993 grids computed and 11529 forced by saturation,
  all with equal dims on ranks 9 and 10: **no separation**; 26 components now complete, 193 partly (17138 grids still above
  emax 1e8; by source 4311: 12687, 522: 3753, 63: 622, 54: 76; g from 4 to 28).  2026-12-31 13:07 UTC (started 12-29 12:46
  as one part, 174014 s, skipping 3479; RSS <= 2.55 GB).  Its core went to d9_555_E_emax1e8_e (half of what was left of _b).
* **d9_455_dir1_E_emax1e8_b** (the second dir-1 half; 4x5x5, source a C^5 factor, rank 8 vs 9; family E with `--etrim
  --emax 1e8`, `--resume` skipping the components complete in earlier passes; sources 432, 4311, 4221, 531, 441, 711, 42111):
  the 556 dir-1 components of these sources done since the split of 12-26 07:31 (69 more were done in part 1 of the first
  job, before the split).  2734 grids computed and 30874 forced by saturation, all with equal dims on ranks 8 and 9: **no
  separation**; 102 components now complete, 454 partly (38180 grids still above emax 1e8; by source 531: 12961, 4311: 11328,
  432: 7851, 4221: 5628, 441: 402, 711: 10; g from 3 to 28).  2026-12-31 05:57 UTC (started 12-26 07:31, three parts across the
  container restarts of 12-26 08:25 and 12-27 03:27, the last 354562 s; some components took hours, e.g. 09:46 to ~11:38 and
  16:44 to ~18:24 on 12-30; RSS <= 2.55 GB since 12-29 13:17).  **With the first half the whole 4x5x5 dir-1 family E pass at
  emax 1e8 is done**: all 1177 components that had grids above the earlier emax, 5469 grids computed and 50037 forced by
  saturation, all equal; 220 components now complete, 957 partly (59584 grids still above emax 1e8, mostly sources 531,
  4311, 5211, 432, 4221, 621, 522).
* **d9_455_dir1_E_emax1e8** (the first dir-1 half; 4x5x5, source a C^5 factor, rank 8 vs 9; family E with `--etrim --emax
  1e8`, `--resume` skipping the components complete in earlier passes; since the split of 12-26 07:31 the sources 81, 621, 5211,
  522, 63, 54, 72, 6111, 51111): the 552 dir-1 components of these sources that still had grids above the earlier emax (63 of
  them done in part 1, before the split, 489 since).  1979 grids computed and 12764 forced by saturation, all with equal dims
  on ranks 8 and 9: **no separation**; 83 components now complete, 469 partly (20004 grids still above emax 1e8; by source 621:
  169, 5211: 95, 522: 82, 63: 74, 72: 36, 54: 13; g from 3 to 25).  2026-12-29 12:42 UTC (started 12-24 19:56, four parts across
  the split and the container restarts of 12-26 08:25 and 12-27 03:27, the last 206027 s; RSS <= 2.8 GB).  The other dir-1
  half, d9_455_dir1_E_emax1e8_b (432, 4311, 4221, 531, 441, 711, 42111), finished 12-31 05:57 (see above).
* **d9_455_dir1_E_trim** (4x5x5, source a C^5 factor, rank 8 vs 9; sources lam_1 >= 6; family E with `--etrim --emax 6e7`):
  the 727 components of d9_455_dir1_E again, with trimmed samples.  Of the 9320 grids 1212 computed and 2061 forced by
  saturation, all with equal dims on ranks 8 and 9: **no separation**; 0 mismatches with d9_455_dir1_E on its 494 computed grids,
  2779 of its 8826 skipped grids newly covered; 6047 grids still above `--emax 6e7` (every component has a tested grid: 419
  complete, 308 partly).  2026-12-16 13:27 UTC (started 12-14 22:12, three parts (container restarts 12-15 01:14 and 12-16
  00:44), ~39 h).  The sources lam_1 = 4, 5 were run by d9_455_dir1_E_p5 (see below).

* **d9_455_dir1_E_p5** (4x5x5, source a C^5 factor, rank 8 vs 9; sources lam_1 >= 4 (16); family E with `--etrim --emax 6e7`):
  of the 4600 ordered components the 727 with sources lam_1 >= 6 were skipped (d9_455_dir1_E / _trim); 2456 new components with
  g >= 2 (sources lam_1 = 4, 5).  9009 grids computed and 65338 forced by saturation, all with equal dims on ranks 8 and 9
  (exact): **no separation**; 67833 grids SKIPPED above `--emax 6e7` (every component has a tested grid: 1587 complete, 869
  partly).  2026-12-24 07:23 UTC (started 12-16 13:28, nine parts: container restarts and the 12-21 move to a new container;
  last part 72946 s; RSS up to 1.6 GB after the cache fix of 12-16 23:50, 3.3 GB before).  With d9_455_dir1_E and
  d9_455_dir1_E_trim: family E done for every dir-1 component of sources lam_1 >= 4 except the grids above `--emax 6e7`.

* **d9_555_E_trim** (5x5x5, rank 9 vs 10; sources lam_1 >= 6 (6); family E with `--etrim --emax 6e7`): the 933 components
  of d9_555_E again, with trimmed samples, so that grids above the plain `--emax` fit.  Of the 11962 grids 1428 computed and 2452
  forced by saturation, all with equal dims on ranks 9 and 10: **no separation**; 0 mismatches with d9_555_E on its 299 tested
  grids, 3581 of its 11663 skipped grids newly covered; 8082 grids still above `--emax 6e7`, but every component now has a tested
  grid (522 complete, 411 partly; d9_555_E had 803 with none).  2026-12-18 02:40 UTC (started 12-14 14:01, six parts (container
  restarts 12-15 01:14, 12-16 00:44, 12-17 01:13, 12-17 20:18, 12-18 01:21), ~85 h, RSS <= 2.1 GB).  The sources lam_1 = 4, 5
  were run by d9_555_E_p5 and d9_555_E_p5b (see below).

* **d9_555_E_p5b** (with d9_555_E_p5; 5x5x5, rank 9 vs 10; sources lam_1 >= 4 (16); family E with `--etrim`, `--emax 6e7` for
  d9_555_E_p5 and `4e7` for d9_555_E_p5b): of the 5947 ordered components 4185 have g >= 2; the 933 with sources lam_1 >= 6 were
  done by d9_555_E and d9_555_E_trim, these two jobs did the other 3252 (736 in d9_555_E_p5 before its OOM kill on 12-16 18:26,
  2516 in d9_555_E_p5b).  9870 grids computed and 71183 forced by saturation, all with equal dims on ranks 9 and 10 (exact):
  **no separation**; 105364 grids SKIPPED above `--emax` (1846 components complete, 1075 partly, 331 with no grid tested).
  2026-12-23 16:45 UTC (d9_555_E_p5b started 12-16 18:30, nine parts: container restarts and the 12-21 move to a new container;
  last part 20217 s; RSS up to 5.3 GB before the cache fix of 12-16 23:50, up to 1.2 GB in its last part).  The grids between
  4e7 and 6e7 are left for a higher-emax pass, which needs about 6 GB at 6e7 and so fits only beside smaller jobs.

* **d9_455_dir1_B_p3** (4x5x5, source a C^5 factor, rank 8 vs 9; sources lam_1 >= 6; family B, aux 1): the 142 targets of
  compressed size <= 8000 (193 larger ones skipped; members per target after dropping saturated ones: 43 with 1, 32 with 2, 18 with
  3, 13 with 4, 18 with 5, 18 with 6), every subset of the members at the levels 1 and g (`--exhaust 14`), 3514 subsets: **no
  separation** (largest drop 0).  2026-11-09 02:32 UTC.

* **d9_555_B_p4_mid** (5x5x5, rank 9 vs 10; sources lam_1 >= 5 (11); family B, aux 1): the 18 targets of compressed size
  3000..4500 (members per target after dropping saturated ones: 8 with 2, 2 with 8, 4 with 9, 2 with 10, 2 with 11), every subset
  of at most 3 members at the levels 1 and g, 3248 subsets: **no separation** (largest drop 0).  2026-11-09 05:43 UTC, 12.7 h.

* **d9_455_dir0_B_p5_mid** (4x5x5, source the C^4 factor, rank 8 vs 9; sources lam_1 >= 4 (14); family B, aux 1): the 44 targets of
  compressed size 2000..3000 (members per target after dropping saturated ones from 5 to 14), every subset of at most 3 members at the
  levels 1 and g, 15288 subsets: **no separation** (largest drop 0).  2026-11-09 10:52 UTC, 5.1 h.

* **d9_455_dir0_B_p5_mid_all** (4x5x5, source the C^4 factor, rank 8 vs 9; sources lam_1 >= 4 (14); family B, aux 1): the same
  44 targets of compressed size 2000..3000 as d9_455_dir0_B_p5_mid (members per target after dropping saturated ones from 5 to
  14), now with EVERY subset of the members at the levels 1 and g (`--exhaust 14`, no `--maxsub`), 210700 subsets: **no
  separation** (largest drop 0).  2026-11-26 23:14 UTC (started 2026-11-22; paused 11-23 09:57..14:50 and idle during the
  11-25 00:59 .. 11-26 16:04 container outage).  With d9_455_dir0_B_p5_all: every subset for all lam_1 >= 4 dir-0 targets of
  size <= 3000.

* **d9_455_dir0_B_p5_mid2_all** (4x5x5, source the C^4 factor, rank 8 vs 9; sources lam_1 >= 4 (14); family B, aux 1): the 51
  targets of compressed size 3000..4000 of d9_455_dir0_B_p5_mid2 (sizes 3020..3984; 8 to 14 members), with EVERY subset of the
  members at the levels 1 and g (`--exhaust 14`, no `--maxsub`), 273995 subsets ("tested"; targets 12 and 13 include a few
  hundred re-walked at the 11-28 restarts, README 2026-11-29 05:20): **no separation** (largest drop 0).  2026-12-01 03:47 UTC
  (started 2026-11-26 23:05; 7 parts).  With d9_455_dir0_B_p5_all and _mid_all: every subset for all lam_1 >= 4 dir-0 targets
  of size <= 4000.

* **d9_455_dir0_B_p5_mid3_all** (4x5x5, source the C^4 factor, rank 8 vs 9; sources lam_1 >= 4 (14); family B, aux 1): the 30
  targets of compressed size 4000..5000 (sizes 4064..4908; members per target: 4 with 9, 4 with 10, 8 with 11, 2 with 12, 4 with
  13, 8 with 14), with EVERY subset of the members at the levels 1 and g (`--exhaust 14`, no `--maxsub`), 389628 subsets
  ("tested", summed over the 30 famB lines): **no separation** (largest drop 0).  2026-12-08 21:18 UTC (started 2026-11-30
  23:26; 8 parts, resumed after the container restarts of 12-02, 12-03, 12-04, 12-07 and 12-08 and while paused for the big
  jobs; most 14-member targets took 8-33 h each).  With d9_455_dir0_B_p5_all, _mid_all and _mid2_all: every subset for all
  lam_1 >= 4 dir-0 targets of size <= 5000.

* **d9_455_dir0_B_p5_mid4_all** (4x5x5, source the C^4 factor, rank 8 vs 9; sources lam_1 >= 4 (14); family B, aux 1): the 24
  targets of compressed size 5000..6000 (sizes 5100..6000; members per target: 4 with 11, 14 with 12, 3 with 13, 3 with 14), with
  EVERY subset of the members at the levels 1 and g (`--exhaust 14`, no `--maxsub`), 278970 subsets ("tested", summed over the 24
  famB lines): **no separation** (largest drop 0).  2026-12-10 20:08 UTC (started 2026-12-01 03:50; 9 parts, resumed after the
  container restarts and while paused for the big jobs; the 14-member targets took ~20-30 h each).  With d9_455_dir0_B_p5_all,
  _mid_all, _mid2_all and _mid3_all: every subset for all lam_1 >= 4 dir-0 targets of size <= 6000.

* **d9_455_dir0_B_p5_mid6_all** (4x5x5, source the C^4 factor, rank 8 vs 9; sources lam_1 >= 4 (14); family B, aux 1): the 36
  targets of compressed size 8000..11000 (sizes 8124..10616), with EVERY subset of the members at the levels 1 and g
  (`--exhaust 14`): 19 targets walked (members 11 (3), 12 (7), 13 (6), 14 (3); 57926 subsets "tested", most of them direct on
  rank 8 and skipped by --direct-skip / pruned), the other 17 SKIPPED as mirrors (--skip-mirror from 12-12 07:35): **no
  separation** (largest drop 0).  2026-12-15 03:58 UTC (started 2026-12-10 20:10; 10 parts; OOM-killed once at 12-12 19:08 (7.8 GB)
  and run with --enum-undo from then (peak RSS 2.85 GB), from 12-12 with --direct-skip --prune-sat, from 12-14 05:32 with
  --enum-cols; the two 13-member targets 51111|4311 and 51111|4221 (size 10592) took 76022 s and ~22 h, 16413 / 16411 subsets).
  With _all, _mid_all .. _mid5_all: every subset for all lam_1 >= 4 dir-0 targets of size <= 11000.

* **d9_455_dir0_B_p5_mid5_all** (4x5x5, source the C^4 factor, rank 8 vs 9; sources lam_1 >= 4 (14); family B, aux 1): the 57
  targets of compressed size 6000..8000 of d9_455_dir0_B_p5_mid5 (sizes 6024..7844), with EVERY subset of the members at the levels
  1 and g (`--exhaust 14`): 30 targets walked (members 11 (6), 12 (6), 13 (12), 14 (6); 169773 subsets "tested", 20 of them direct
  on rank 8 and skipped by --direct-skip), the other 27 SKIPPED as mirrors (--skip-mirror from 12-12 07:35): **no separation**
  (largest drop 0).  2026-12-14 02:18 UTC (started 2026-12-08 21:18; 12 parts; from 12-12 with --enum-undo --direct-skip
  --free-skip --prune-sat, from 12-13 05:38 with --enum-cols; the last walked target 42111|3222 (14 members) took 58397 s).
  With _all, _mid_all .. _mid4_all: every subset for all lam_1 >= 4 dir-0 targets of size <= 8000.

* **d9_455_dir1_A1** (family A of a C^5 source, all three sources (7,1,1), (8,1), (7,2)) (4x5x5, source a C^5 factor, rank 8 vs 9; family A aux 1, one pass without a flattening
  cache): 55 members (159 of 214 left out as saturated per the dir-1 B logs; 3 more saturated), all named groups, 1326 pairs,
  1000 triples, 100 random subsets and every all-but-one sum at levels 1 and g, 2616 subsets: **no separation** (largest drop 0;
  the sum of all members is S_(7,1,1) C^5, 1540).  2026-11-09 07:09 UTC, 4.6 h.
  Source (8,1): 46 members (61 of 107 left out per the B logs; 1 more saturated), 2254 subsets: **no separation** (largest drop
  0).  2026-11-09 14:10 UTC, 7.0 h.  Source (7,2): 48 members (161 of 209 left out; 3 more saturated), 2255 subsets: **no
  separation** (largest drop 0).  2026-11-09 19:36 UTC, 5.4 h.  Job finished: 17.0 h in all, peak about 3 GB.

* **d9_455_dir1_B_p4_mid** (4x5x5, source a C^5 factor, rank 8 vs 9; sources lam_1 >= 5 (11); family B, aux 1): the 20 targets of
  compressed size 3000..4500 (members per target after dropping saturated ones from 2 to 11), every subset of at most 3 members at
  the levels 1 and g, 4397 subsets: **no separation** (largest drop 0).  2026-11-09 18:48 UTC, 20.7 h.

* **d9_455_dir1_B_p5_mid** (4x5x5, source a C^5 factor, rank 8 vs 9; sources lam_1 >= 4 (16); family B, aux 1): the 22 targets of
  compressed size 2000..3000 (members per target after dropping saturated ones from 1 to 16), every subset of at most 3 members at
  the levels 1 and g, 6759 subsets: **no separation** (largest drop 0).  2026-11-10 02:22 UTC.

* **d9_455_dir1_B_p5_mid2** (4x5x5, source a C^5 factor, rank 8 vs 9; sources lam_1 >= 4 (16); family B, aux 1): the 11 targets
  of compressed size 3000..4000 (members per target after dropping saturated ones from 5 to 16).  The 8 targets with at most 14
  members: every subset of at most 3 members at the levels 1 and g.  The 3 targets with 15 or 16 members (5211|32211,
  6111|51111, 3321|333): every pair and every triple of full members, the all-but-one sums, the named groups, 300 random subsets
  and 2 greedy runs.  7728 subsets in all: **no separation** (largest drop 0).  2026-11-21 16:40 UTC (10 parts, 59151 s of
  computing; the 15-member target alone took ~18 h, with its subset dims saved across restarts).  With dir1_B_p5 and p5_mid
  every 4x5x5 dir-1 lam_1 >= 4 target of compressed size up to 4000 is covered.

* **d9_455_dir1_B_p5_mid3** (4x5x5, source a C^5 factor, rank 8 vs 9; sources lam_1 >= 4 (16); family B, aux 1): the 11 targets
  of compressed size 4000..5000 (sizes 4113..4808; members per target after dropping saturated ones: 72|3222, 3222|72, 711|333,
  333|711 with 5, 72|333, 333|72 with 4, 3222|522 with 14, and 5211|33111, 4311|51111, 4311|3222, 3222|432 with 15), every
  subset of at most 3 members at the levels 1 and g, 5052 subsets ("tested"): **no separation** (largest drop 0).  2026-12-05
  20:50 UTC (started 2026-12-03 18:56; 2 parts: resumed after the container restart of 12-04 ~01:03; the 15-member targets took
  4-15 h each, the small ones minutes).  With p5, p5_mid and p5_mid2 every 4x5x5 dir-1 lam_1 >= 4 target of compressed size up
  to 5000 is covered by subsets of at most 3 members.

* **d9_555_B_p5_mid** (5x5x5, rank 9 vs 10; sources lam_1 >= 4 (16); family B, aux 1): the 22 targets of compressed size
  2000..3000 (members per target after dropping saturated ones from 1 to 16), every subset of at most 3 members at the levels 1 and
  g, 5912 subsets: **no separation** (largest drop 0).  2026-11-10 03:50 UTC.

* **d9_555_B_p5_mid2** (5x5x5, rank 9 vs 10; sources lam_1 >= 4 (16); family B, aux 1): the 14 targets of compressed size
  3000..4000 (members per target after dropping saturated ones from 5 to 16), every subset of at most 3 members at the levels 1
  and g, 9680 subsets: **no separation** (largest drop 0).  2026-11-20 05:52 UTC (4 parts).  With p5 and p5_mid every 5x5x5
  lam_1 >= 4 target of compressed size up to 4000 is covered.

* **d9_555_B_p5_mid3** (5x5x5, rank 9 vs 10; sources lam_1 >= 4 (16); family B, aux 1): the 16 targets of compressed size
  4000..5000 (sizes 4113..4908; members per target after dropping saturated ones from 4 to 16: 72|3222, 3222|72, 711|333,
  333|711 with 5, 72|333, 333|72 with 4, 5211|22221, 22221|5211 with 11, 441|22221, 22221|441 with 10, 51111|3222,
  3222|51111 with 12, and 42111|32211, 32211|42111, 51111|51111, 3222|3222 with 16), every subset of at most 3 members at the
  levels 1 and g, 7513 subsets ("tested"): **no separation** (largest drop 0).  2026-12-03 18:55 UTC (started 2026-11-23;
  4 parts: OOM-killed on 11-23 14:48 at 7.8 GB while building its target 7 next to other jobs, then paused behind the
  every-subset fillers until the container restart of 12-02 02:10, resumed after the restarts of 12-02 ~23:45 and 12-03
  ~00:39).  With p5, p5_mid and p5_mid2 every 5x5x5 lam_1 >= 4 target of compressed size up to 5000 is covered by subsets of
  at most 3 members.

* **d9_455_dir0_B_p5_mid2** (4x5x5, source the C^4 factor, rank 8 vs 9; sources lam_1 >= 4 (14); family B, aux 1): the 51 targets of
  compressed size 3000..4000 (members per target after dropping saturated ones from 8 to 14), every subset of at most 3 members at
  the levels 1 and g, 22953 subsets: **no separation** (largest drop 0).  2026-11-10 13:13 UTC, 9.4 h.

* **d9_455_dir0_B_p5_mid3** (4x5x5, source the C^4 factor, rank 8 vs 9; sources lam_1 >= 4 (14); family B, aux 1): the 30 targets of
  compressed size 4000..5000 (members per target after dropping saturated ones from 9 to 14), every subset of at most 3 members at
  the levels 1 and g, 18408 subsets: **no separation** (largest drop 0).  2026-11-10 23:20 UTC, 10.5 h.

* **d9_455_dir0_B_p5_mid4** (4x5x5, source the C^4 factor, rank 8 vs 9; sources lam_1 >= 4 (14); family B, aux 1): the 24 targets of
  compressed size 5000..6000 (members per target after dropping saturated ones from 11 to 14), every subset of at most 3 members at
  the levels 1 and g, 15758 subsets: **no separation** (largest drop 0).  2026-11-10 23:54 UTC, 10.6 h.

* **d9_455_dir0_B_p5_mid5** (4x5x5, source the C^4 factor, rank 8 vs 9; sources lam_1 >= 4 (14); family B, aux 1): the 57 targets of
  compressed size 6000..8000 (members per target after dropping saturated ones from 11 to 14), every subset of at most 3 members at
  the levels 1 and g, 40459 subsets: **no separation** (largest drop 0).  2026-11-18 14:58 UTC (6 parts across the container
  stops and restarts since 2026-11-11; the last part 9.9 h).

* **d9_455_dir0_B_p5_mid6** (4x5x5, source the C^4 factor, rank 8 vs 9; sources lam_1 >= 4 (14); family B, aux 1): the 36 targets of
  compressed size 8000..11000 (members per target after dropping saturated ones from 11 to 14), every subset of at most 3 members
  at the levels 1 and g, 25688 subsets: **no separation** (largest drop 0).  2026-11-19 06:36 UTC (7 parts since 2026-11-11).
  With mid..mid6 every dir-0 lam_1 >= 4 target of compressed size up to 11000 is covered.

* **d9_455_dir0_B_p5_mid7** (4x5x5, source the C^4 factor, rank 8 vs 9; sources lam_1 >= 4 (14); family B, aux 1): the 42 targets of
  compressed size 11000..15000 (sizes 11033..14152; 13 or 14 members per target after dropping saturated ones), every subset of
  at most 3 members at the levels 1 and g, 37222 subsets ("tested"; targets 31 and 32 include a few hundred re-walked at the
  11-28 restarts, README 2026-11-29 05:20): **no separation** (largest drop 0).  2026-11-30 23:23 UTC (started 2026-11-20
  05:56; 14 parts across the container stops; one OOM kill at 16:12 on 11-30, README).  With mid..mid7 every dir-0 lam_1 >= 4
  target of compressed size up to 15000 is covered by subsets of at most 3 members (433 of 510 targets; the 77 above 15000,
  up to 35124, are not tested with lam_1 >= 4 sources).

* **d9_555_A1, sources (7,1,1), (8,1) and (7,2)** (5x5x5, rank 9 vs 10; family A aux 1, one pass without a flattening cache): 63 members (206 of
  269 left out as saturated per the 5x5x5 B logs; 7 more saturated), all named groups, pairs, 1000 triples, 100 random subsets
  and every all-but-one sum at levels 1 and g, 2892 subsets: **no separation** (largest drop 0).  2026-11-10 23:59 UTC, 11.1 h.
  Source (8,1): 61 members (72 of 133 left out per the B logs; 7 more saturated), 2759 subsets: **no separation** (largest drop
  0).  2026-11-11 11:39 UTC, 9.8 h (rebuilt after the container restart of 01:46).  Source (7,2): 97 members (163 of 260 left out per the B logs; 7 more saturated, 90 tested), the sum of all
  members at levels 1 and g, the 90 all-but-one sums, all named groups, 4000 pairs, 1000 triples and 100 random subsets, 5481
  subsets: **no separation** (largest drop 0).  2026-11-19 04:38 UTC (members built 2026-11-17 23:57 .. 2026-11-18 09:00 with
  per-member checkpoints, subset tests 09:03 .. 04:38 with saved subset dims, across the restarts of 00:50, 05:03 and 01:15).
  So family A of the C^5 source finds no separation for 5x5x5 on any of the sources (8,1), (7,2), (7,1,1).

## Running / queued (no separation so far)

* Running (2027-01-01 16:18 UTC; at 16:18: 101 of 106 lattices in its logs, maxdrop 0: the 100th, target 621|621 (members 81, 72, 711, size 19588, 26 subsets tested, all dims equal), finished ~11:01 after 14838 s (RSS up to 9.9 GB, machine up to 10.5 GB at 10:34); the 101st, target 432|432 (same members and size, 26 subsets, all dims equal), finished ~16:15 after 18861 s (flattenings 11:01..12:42, lattice checkpoint 12:51, testing 12:51..16:15; RSS up to 10.0 GB, machine up to 10.5 GB at 15:46); since then the 102nd, target 3321|3321 (live/cache 2.9 GB, 57 GB disk free)): d9_555_B_big (5x5x5, family B, aux 1, every subset of at most 3 members, sources lam_1 >= 7, sizes 6000..25000, --skip-mirror), started by the runner at 06:53:19 right after the last family E job, as part 15 (PID 12469), skipping 99 of its 106 lattices (the 7 left are the largest, some > 10 GB; memory hint 12.0 of the 13.5 GB budget, so it runs alone); d9_455_dir1_B_big waits for it (memory).  mem.log has one rss column (12469) from 06:53.
* The 5x5x5 emax-1e8 pass is complete (2027-01-01 06:53 UTC, no separation; totals in the d9_555_E_emax1e8_f entry of Finished).  Its running log as kept during the pass, newest first: (2027-01-01 06:28 UTC; d9_555_E_emax1e8_g finished 06:28, d9_555_E_emax1e8 05:36 and d9_555_E_emax1e8_d 05:05 (no separation, see Finished), their cores left idle; only _f runs, on the last component (531|4221|4311 since 05:36); d9_555_E_emax1e8_e finished 03:51 (no separation, see Finished); its core went at 03:52 to the new d9_555_E_emax1e8_g (PID 2052, skipping 4182), which does 3 of the 5 components _d had left (the most work of the three remaining jobs; split_job.py, logs/resume/splitd_skipKeep.log, jobs_d9.txt comment 2027-01-01 03:52), while _d (PID 13024, on 531|42111|4311 since 02:57, kept in its half with 531|4311|4221) is stopped right after that component (boundary_kill.sh) and relaunched by the runner as part 3 skipping those 3 (stopped 04:00:43 right after 531|42111|4311, relaunched 04:00:59 as part 3, PID 4749, skipping 4111, on 531|4311|4221; mem.log from line 76278 (04:01:13) has the rss columns 2052 (_g), 4749 (_d), 23824 (_f), 28809 (d9_555_E_emax1e8)); left at 03:53: d9_555_E_emax1e8 3, _d 2, _f 4, _g 3 (at 04:45: 1, 1, 3, 2; at 05:05: 1, finished, 3, 2; at 05:38: finished, finished, 1, 1; at 06:28: _g finished too, _f 1) (12, all of source 531); mem.log from line 76270 (03:53:13) has the rss columns 2052 (_g), 13024 (_d), 23824 (_f), 28809 (d9_555_E_emax1e8); earlier today: d9_555_E_emax1e8_b finished 01:26 (no separation, see Finished); its core went at 01:28 to the new d9_555_E_emax1e8_f (PID 23824, skipping 4173), which does half of the 12 components d9_555_E_emax1e8 had left (all of source 531; split_job.py, logs/resume/splita_skipKeep.log, jobs_d9.txt comment 2027-01-01 01:28), while d9_555_E_emax1e8 (PID 13022, on 531|531|531 since 01:17, kept in its half) is stopped right after that component (boundary_kill.sh) and relaunched by the runner as part 8 skipping that half (stopped 01:44:58 right after 531|531|531, relaunched 01:45:13 as part 8, PID 28809, skipping 3724, first component 531|4311|531 from its own half; mem.log from line 76130 (01:46:05) has the rss columns 13024 (_d), 13025 (_e), 23824 (_f), 28809 (d9_555_E_emax1e8)); left at 01:30: d9_555_E_emax1e8 6, _d 8, _e 6, _f 6 (at 03:14: 4, 5, 2, 4; see above for 03:53); mem.log from line 76111 (01:29:04) has the rss columns 13022 (d9_555_E_emax1e8), 13024 (_d), 13025 (_e), 23824 (_f); before that: container restart at ~21:32 on 12-31 (files kept): runner and memlog restarted 21:32, the four jobs resumed on the components they were on (lost: about 15 to 45 minutes of work each): d9_555_E_emax1e8 part 7 (PID 13022, skipping 3710), _b part 6 (PID 13023, 3290), _d part 2 (PID 13024, 4096), _e part 2 (PID 13025, 4137); mem.log from line 75853 (21:33:50) has the rss columns 13022 (d9_555_E_emax1e8), 13023 (_b), 13024 (_d), 13025 (_e); rough estimate of what is left per job at 01-01 01:00 (remaining_est.py, low): d9_555_E_emax1e8 13 components ~6 h, _b 1 ~0.4 h, _d 8 ~4 h, _e 7 ~3 h (at 12-31 17:41: 29 ~11 h, 16 ~5 h, 19 ~7 h, 21 ~7 h), so when _b ended, the rest of d9_555_E_emax1e8 (its half of 531; 441, 72, 4221 were done) was split the same way (01-01 01:28, above); d9_555_E_emax1e8_c finished 13:07 (no separation, see Finished), so the remaining components of d9_555_E_emax1e8_b (621, 5211, 432; 57 left, the longest job: about 16 h at 09:30 by a rough estimate, remaining components times the mean time of the 15 largest done of each source, so low) were split the same way as source 531 at 06:00: split_job.py dealt them alternately by size into two halves of 29 and 28 (the component _b was on, 5211|5211|4221, kept in its half and swapped with 5211|4311|42111, so that no component is done twice); the new d9_555_E_emax1e8_e (--resume over every 5x5x5 emax-1e8 log so far and logs/resume/splitb_skipNew.log; started 13:08:17, PID 12358, skipping 4089) does one half, _b the other (its line got --resume logs/resume/splitb_skipKeep.log; its process, PID 4240, was stopped by boundary_kill.sh right after its current component (5211|5211|4221, done 13:24:30) and the runner relaunched it at 13:24:53 as part 5, PID 17207, skipping 3270); mem.log from line 75317 (13:25:03) has the rss columns 12358 (_e), 14750 (_d), 17207 (_b), 27348 (d9_555_E_emax1e8); from line 75299 (13:09:02) to 75315 4240 (_b), 12358 (_e), 14750 (_d), 27348 (a); line 75298 (13:08:02) only _b, _d, a; from 75293 (13:04) to 75297 _b, _d, _c, a; rough estimate of what was left per job at 09:30: d9_555_E_emax1e8 48 components ~10 h, _b 67 ~16 h, _c 9 ~2.5 h, _d 31 ~6.4 h; d9_455_dir1_E_emax1e8_b finished 12-31 05:57 (no separation, see Finished): with the first half the whole 4x5x5 dir-1 family E pass at emax 1e8 is done; its core then took half of what was left of source 531 of the 5x5x5 pass (76 components, about half of the remaining 5x5x5 work, the critical path): split531.py deals them alternately by size into two halves of equal work; the new d9_555_E_emax1e8_d (--sources 531, --resume over every 5x5x5 emax-1e8 log so far and logs/resume/split531_skipD.log; started 06:00, PID 14750, skipping 4029) does one half, d9_555_E_emax1e8 the other (its line got --resume logs/resume/split531_skipA.log; its process (PID 730) was stopped by boundary_kill.sh right after the component it was on (531|4221|32211, a component of its own half, done 06:42:19) and the runner relaunched it at 06:42:42 as part 6, PID 27348, skipping 3675); mem.log from line ~74830 (06:00) to 74873 has the rss columns 730 (d9_555_E_emax1e8), 4240 (_b), 14750 (_d), 25210 (_c), line 74874 (06:42:38) only the last three, and from line 74875 (06:43:38) 4240 (_b), 14750 (_d), 25210 (_c), 27348 (d9_555_E_emax1e8) (they follow ascending PID); earlier, d9_455_dir1_E_emax1e8 (the first dir-1 half) finished 12-29 12:42 (no separation, see Finished), leaving one core idle (the big B jobs still do not fit), so the 5x5x5 pass (706 components left: 365 in the first half, 341 in _b) was split three ways by source at 12:46 (see jobs_d9.txt; about 34 h each by the time per source of the largest components done so far, rough): d9_555_E_emax1e8 now 531, 441, 72, 4221 (--resume also over the _b parts), d9_555_E_emax1e8_b 621, 5211, 432, and the new d9_555_E_emax1e8_c 4311, 522, 54, 63, 711 (--resume over both; started 12:46, PID 25210; 81, 6111, 51111, 42111 had nothing left); the first two kept their running processes until the component each was on ended (the 441 one since 09:25, done 13:03:56; the 5211 one, done 13:16:18), then a watcher sent SIGTERM (logs/jobs/boundary_kill.out) and the runner relaunched them from the new lines: d9_555_E_emax1e8 part 5 (13:04, PID 730, skipping 3480) and d9_555_E_emax1e8_b part 4 (13:16, PID 4240, skipping 3060), so nothing was lost; 4 x 2.5 = 10 of the 13.5 GB; mem.log from line 72143 (13:17:00) has the rss columns d9_555_E_emax1e8 (PID 730), d9_455_dir1_E_emax1e8_b (PID 4017), d9_555_E_emax1e8_b (PID 4240), d9_555_E_emax1e8_c (PID 25210) (from line 72110 (12:46:58) to then: 4014 (the old first job), 4016 (the old _b), 4017, 25210); container restarts at ~08:25 on 12-26 and ~03:27 on 12-27 (files kept each time): runner and memlog restarted, the four jobs resumed after the second as d9_555_E_emax1e8 part 4 (skipping 2716), d9_555_E_emax1e8_b part 3 (2725), d9_455_dir1_E_emax1e8 part 4 (2253), d9_455_dir1_E_emax1e8_b part 3 (2233); the components in progress were lost; mem.log from line 68333 (12-27 03:29:13) has the rss columns d9_555_E_emax1e8 (PID 4014), d9_455_dir1_E_emax1e8 (PID 4015), d9_555_E_emax1e8_b (PID 4016), d9_455_dir1_E_emax1e8_b (PID 4017); d9_455_dir0_E_emax1e8 finished 12-26 07:28 (no separation, see Finished); the big B jobs (~12 GB each) still do not fit, so to use the two idle cores the two remaining emax-1e8 passes were split by source at 07:31 (SIGTERM, relaunched with --resume, see jobs_d9.txt): d9_555_E_emax1e8 part 2 (sources 81, 531, 522, 4311, 54, 441, 72, 6111, 51111) and d9_555_E_emax1e8_b (621, 5211, 432, 63, 4221, 711, 42111); d9_455_dir1_E_emax1e8 part 2 (81, 621, 5211, 522, 63, 54, 72, 6111, 51111) and d9_455_dir1_E_emax1e8_b (432, 4311, 4221, 531, 441, 711, 42111); the halves take about equal time by the time per source in part 1, which had done 198 and 132 components (the two components in progress at the stop were lost, under an hour each); 4 x 2.5 = 10 of the 13.5 GB reserved; mem.log from line 67018 (07:31:44) has the rss columns d9_555_E_emax1e8_b (PID 20877), d9_455_dir1_E_emax1e8_b (PID 20878), d9_555_E_emax1e8 (PID 20884), d9_455_dir1_E_emax1e8 (PID 20885); d9_555_B_p5_mid3_all finished 12-25 22:47 (no separation, see Finished) and d9_455_dir0_E_emax1e8 started 22:47 in its slot (`--etrim --emax 1e8`, @2.5, the 64 dir-0 components that still have grids above the earlier emax; 3497 already complete skipped by --resume; finished 12-26 07:28 with all 64 components: 943 grids computed, 12645 sat, 176 still above emax 1e8; all equal, RSS up to 2.2 GB); the two big B jobs (~12 GB each) stay blocked by memory (7.5 of the 13.5 GB reserved), so three jobs run and one core idles; mem.log from line 66441 (22:47:29) has the rss columns d9_455_dir1_E_emax1e8 (PID 22998), d9_455_dir0_E_emax1e8 (PID 30272), d9_555_E_emax1e8 (PID 30740); d9_455_dir0_E_trim5 finished 12-24 19:56 (no separation, see Finished) and d9_455_dir1_E_emax1e8 started in its place (1177 components with skipped grids); d9_455_dir0_E_emax1e8 (the 64 dir-0 components that still have grids above emax) queued until d9_555_B_p5_mid3_all ended (it started 22:47); mem.log from line 64671 (19:57:32) has the rss columns B, d9_455_dir1_E_emax1e8, d9_555_E_emax1e8; d9_555_B_p5_mid3_all: 42111|32211 finished 17:29, 131104 subsets tested with no drop, 72|333 at 17:34 (direct, no drop possible), 51111|51111 at about 19:05 (131101 subsets, no drop), 51111|3222 at 12-25 01:12 (8214 subsets, no drop), 441|22221 at 03:43 (2063 subsets, no drop), 3222|3222 at 22:47 (131102 subsets, no drop), the end of the job; d9_455_dir0_E_trim4 finished 10:28 with every grid of its 1414 components tested (no separation, see Finished); with two cores idle, a higher-emax family E pass started: d9_555_E_emax1e8 (started 12-24 10:31, @2.5; 198 components by the split at 12-26 07:31, 3 to 52 minutes each, about 15 on average; in two halves since, so perhaps 8 to 10 days for the other 1619; since the split 625 (finished) + 702 (_b, finished) + 219 (_c, finished) + 35 (_d, finished) + 29 (_e, finished) + 5 (_f) + 3 (_g, finished) components by 01-01 06:28 (small ones first; about 15 an hour for both halves together from 12-26 08:25, slower lately; split three ways at 12-29 12:46 and source 531 in two at 12-31 06:00 and _b in two at 13:08, see above); in all 1816 components (1 left; at 12-31 06:00 76 of them from source 531, about 27 CPU-hours by the sizes done so far, the rest about 30 CPU-hours spread over the other sources), 7765 grids computed, 67867 sat, 80375 still above emax 1e8; all equal, RSS up to 3.0 GB (the first half, 12-27 morning)) and d9_455_dir1_E_emax1e8 (@2.5, started 19:56 when d9_455_dir0_E_trim5 ended; 132 components by the split at 12-26 07:31, about 16 minutes each; in two halves since, so perhaps 6 to 7 days for the other 1045; since the split 489 + 556 components (about 9 an hour together from 12-26 08:25; the first half finished 12-29 12:42 and _b 12-31 05:57, see Finished); in all 1177 components, 5469 grids computed, 50037 sat, 59584 still above emax 1e8; all equal, RSS up to 2.8 GB (the first half, 12-27 01:00s)), `--etrim --emax 1e8`, each over only the components that still have skipped grids (5x5x5: 1817 components, 113446 skipped grids; 4x5x5 dir 1: 1177, 73880; the fully tested ones are listed in logs/resume/complete_*.log and skipped by --resume); mem.log from line 64049 (10:31:11) has the rss columns B, trim5, d9_555_E_emax1e8; d9_455_dir1_E_p5 finished 07:23 (no separation, see Finished); its slot stays empty: the queued big jobs need ~12 GB and the three running jobs reserve 11.5 of the 13.5 GB; mem.log from 07:24 has three rss columns: d9_555_B_p5_mid3_all, trim5, trim4; d9_455_dir0_E_p5 finished 04:55 (no separation, see Finished), leaving two cores idle (the queued big jobs need ~12 GB), so two new family E jobs started 04:58 in its slot and the one free since 12-23 16:45: d9_455_dir0_E_trim5 and d9_455_dir0_E_trim4 (4x5x5 dir 0, `--etrim --emax 4e7`, @1.5 each, sources 54;531;522;5211 (1641 ordered components) and 441;432;4311;4221 (1742)), d9_455_dir0_E_trim4 finished 10:28 and d9_455_dir0_E_trim5 19:56 (no separation, see Finished), re-running with trimmed samples the lam_1 = 4, 5 components that d9_455_dir0_E_p5 ran with plain samples (109344 of its grids skipped); mem.log from line 63682 (04:57:54) has four rss columns: dir1_E_p5, d9_555_B_p5_mid3_all, trim5, trim4; d9_555_E_p5b finished 16:45 (no separation, see Finished), and its slot stays empty: the two jobs still queued, d9_555_B_big and d9_455_dir1_B_big, need about 12 GB each and the three running jobs reserve 12.0 of the 13.5 GB budget, so mem.log now has three rss columns (dir1_E_p5, dir0_E_p5, d9_555_B_p5_mid3_all); restarted 12-23 11:08 after the move to a new container (the jobs had stopped between 12-21 20:42 and 21:33, see README): opt_einsum reinstalled with pip, the logs of the 12-21 20:42 snapshot copied back from logs/jobs_snapshot/ to logs/jobs/, runner and memlog started; the same four jobs resumed: d9_455_dir0_E_p5 part 8 skipping 3519, d9_455_dir1_E_p5 part 9 skipping 3114, d9_555_E_p5b part 9 skipping 4123, d9_555_B_p5_mid3_all part 2 skipping 5 (its 3 targets and 2 mirrors); the cache was lost, so 42111|32211 is rebuilt and walked from the start; mem.log samples of this run start at line 62507 (the earlier ones came back with the snapshot); d9_455_dir1_B_p5_mid3_all (every subset of the 11 dir-1 targets of size 4000..5000) finished 12-21 09:33 (no separation, see Finished); d9_555_B_p5_mid3_all (every subset, `--exhaust 16`, of the 5x5x5 targets of compressed size 4000..5000, sources lam_1 >= 4, mirrors skipped, `--enum-undo --direct-skip --prune-sat --enum-cols`; the maxsub-3 run d9_555_B_p5_mid3 had 16 such targets with 4 to 16 members) started 09:34 in its slot (hint lowered from @9 to @8.5 on 12-21 03:25 so that it fits beside the three family E jobs, see jobs_d9.txt), 9 targets done by 12-25 22:47 (72|3222, size 4113, 5 members, 8 subsets after pruning, 160 s; 711|333, size 4508, 5 members, direct on rank 9, 156 s; 5211|22221, size 4733, 11 members (621, 6111, 531, 522, 5211, 51111, 441, 432, 4311, 4221, 42111; none reported equal), 4116 subsets, 15597 s (members 09:40..10:55, walk 10:55..about 14:00); 42111|32211, size 4733, 16 members (81, 72, 711, 63, 621, 6111, 54, 531, 522, 5211, 51111, 441, 432, 4311, 4221, 42111; four equal at the full level: [621]=[63], [54]=[63], [4311]=[432], [4221]=[432]), 131104 subsets tested, members 12-23 11:08..16:11 in part 2 and walk 12-23 16:11..12-24 17:29 (25.3 h; details below); 72|333, size 4758, 4 members (531, 432, 4311, 4221), direct on rank 9 (the sum of the 4 members has dim 4750, the sum of their dims, at the full level and at level 1, so no subset can drop), 271 s; 51111|51111, size 4908, 16 members (81, 72, 711, 63, 621, 6111, 54, 531, 522, 5211, 51111, 441, 432, 4311, 4221, 42111; six equal at the full level and at level 1: [711]=[63]=[621]=[54]=[531]=[441]=[72], so their subsets are not walked; all 16 together span 2420), 131101 subsets tested, 5416 s (members and walk 17:34..about 19:05); 51111|3222, size 4908, 12 members (621, 6111, 54, 531, 522, 5211, 51111, 441, 432, 4311, 4221, 42111; none equal; all 12 together span 4295), 8214 subsets tested (both levels in full, 4095 + 4095), 22072 s (members about 19:05..20:07, full level 20:07..about 22:45, level 1 to 12-25 01:12); 441|22221, size 4908, 10 members (54, 531, 522, 5211, 51111, 441, 432, 4311, 4221, 42111; none equal; all 10 together span 4300), 2063 subsets tested (both levels in full, 1023 + 1023), 9067 s (members 01:12..01:45, full level to about 02:56, level 1 to 03:43); 3222|3222, size 4908, 16 members (two equal at the full level: [531]=[621]), 131102 subsets tested, 68617 s (details below); maxdrop 0; their mirrors 3222|72, 333|711, 32211|42111, 22221|5211, 333|72, 3222|51111 and 22221|441 skipped), the ninth and last, 3222|3222 (size 4908, 16 members in the maxsub-3 run), members built 12-25 03:43..06:34 (1 to 44 minutes each, 531 the slowest), its subsets walked 06:34..22:47 (the full level, 65535 subsets, 06:34..12:08: about 20450 covered by 07:01 (about 750 per minute), 31230 by 07:53, 40960 by 08:49, 56320 by 09:45, 63490 by 10:34 and 64510 by 11:21 (150 to 275 per minute from 07:01 to 10:34, about 22 per minute at the end, where the subsets use only the later members), no drop, two members equal at the full level ([531]=[621]); then level 1, 65535 subsets, about 7630 covered by 12:18, 18430 by 13:10, 24460 by 14:01, 30560 by 14:52, 31710 by 15:43, 44540 by 16:31, 49152 by 17:25, 56170 by 18:16, 57200 by 19:06, 61440 by 20:03, 63840 by 20:53, 64512 by 21:41 and 65408 by 22:39 (the rate swung between about 15 and 760 per minute), finished 22:47 with no drop (131102 subsets tested in all, 68617 s); its mirror 22221|441 skipped.  42111|32211 in detail: in the first run members built 12-21 14:00..17:41 and walk 17:41..20:42 or a little later, 97969 subsets tested with no drop, lost with the cache (the walk does the full level first, every subset of the members' whole spaces, then level 1, one generic functional per member; the slow part, at 14 to 49 per minute, is the level-1 walk, where the subsets that do not reach the full dim 4725 must each be computed); in part 2 all 16 members rebuilt 12-23 11:08..16:11 (5.0 h against 3.7 h in the first run; 531 alone 1738 s + 2479 s), the full level (about 65500 subsets) done 18:28 with no drop and the same four members equal, then the 65535 level-1 subsets in 16 top-level branches by first member (81 done between 20:29 and 21:26, 72 by 12-24 06:40, 711 by 11:55, 63 by 14:30, 621 by 15:17, 6111, 54 and 531 by 17:09), finished 12-24 17:29 with 131104 subsets tested, maxdrop 0; job RSS up to 5.4 GB, machine peak since the restart 10.5 GB (01-01 10:34, d9_555_B_big alone at 9.9 GB; before it 10.4 GB on 12-25 15:24, with B at 4.9 GB and the two E jobs at 2.5 and 2.5 GB); d9_455_dir1_D_mid3 finished 12-20 03:14 (no separation, see Finished); container restart at ~19:51 on 12-19: runner and memlog restarted 19:52, the same four jobs resumed (d9_455_dir0_E_p5 part 7 skipping 3266, d9_455_dir1_E_p5 part 8 skipping 2707, d9_455_dir1_D_mid3 part 3 skipping 22 (the twenty-third target, 3321|432, started over; about 1.5 h of it lost), d9_555_E_p5b part 8 skipping 3496); peak used memory 23:37..19:51 8.4 GB; container restart at ~23:37 on 12-18: runner and memlog restarted 23:37, the same four jobs resumed (d9_455_dir0_E_p5 part 6 skipping 3117, d9_455_dir1_E_p5 part 7 skipping 2482, d9_455_dir1_D_mid3 part 2 skipping 4, d9_555_E_p5b part 7 skipping 3261); peak used memory 08:23..23:37 9.4 GB; d9_555_D_mid3 finished 20:44 (no separation, see Finished); d9_455_dir1_D_mid3 (family D, 4x5x5 dir 1, aux 2, the 28 targets of size 12000..16000 among 242 targets / 530 ordered components, @8) started 20:45 in its slot, all 28 targets done by 12-20 03:14 (4311|42111 of size 12608, 5211|42111, 621|531, 621|5211, 531|621, 531|5211, 531|432, 531|4311, 5211|621, 5211|531, 5211|4311, 5211|4221, 432|531, 432|4221, 432|3321, 4311|531, 4311|5211, 4311|3321, 4221|5211, 4221|432, 3321|432 and 3321|4311 of size 13813, 3321|4221, 4221|3321, 432|4311, 4311|432, 4311|4221 and 4221|4311 of size 15353 (no mirror skipping in dir 1); 7 to 18 subsets each, maxdrop 0; 300 s to 6854 s each, 4221|5211 3877 s, 4221|432 5930 s, 3321|432 1623 s after the 19:52 restart, 3321|4311 3578 s, 432|4311 4607 s, 4311|432 4629 s, 4311|4221 6854 s, 4221|4311 5252 s; finished 12-20 03:14, see Finished), RSS up to 7.4 GB (23:25, while 4311|432 ran); container restart at ~08:23 on 12-18: runner and memlog restarted 08:23, the same four jobs resumed (d9_455_dir0_E_p5 part 5 skipping 2985, d9_455_dir1_E_p5 part 6 skipping 2178, d9_555_D_mid3 part 3 skipping 19, d9_555_E_p5b part 6 skipping 2966); d9_555_E_trim finished 02:40 (no separation, see Finished); d9_455_dir0_E_p5 resumed 02:40 in its slot as part 4 (skipping 2921 components), d9_455_dir1_D_mid3 (@8) does not fit yet; container restart at ~01:21 on 12-18: runner and memlog restarted 01:22, the same four jobs resumed (d9_455_dir1_E_p5 part 5 skipping 1976, d9_555_D_mid3 part 2 skipping 8, d9_555_E_p5b part 5 skipping 2799, d9_555_E_trim part 6 skipping 930), d9_455_dir0_E_p5 still waiting; container restart at ~20:18 on 12-17: runner and memlog restarted 20:18; reading jobs_d9.txt in order, the runner filled the fourth slot with d9_555_D_mid3 (family D, 5x5x5, aux 2, the 304 targets / 662 ordered components of compressed size 12000..16000, @8, ~8.4 GB expected; finished 12-18 20:44 (see Finished); 18 targets done (3321|32211, 621|531, 621|5211, 531|5211, 531|432, 531|4311, 5211|4311, 5211|4221, 5211|42111, 432|4221, 432|3321, 4311|42111, 4311|3321, 4221|42111, 4221|32211 (size 13813 each), 432|4311 and 4311|4221 and 4221|3321 (size 15353 each), 7 to 18 subsets tested, maxdrop 0), the 8 targets above 16000 and 18 mirrors skipped; the 18th, 4221|3321, done 20:44 (member flattenings by 19:13, subset walk ~1.5 h); RSS up to 7.4 GB (hint 8); peak used memory 01:22..08:23 8.4 GB; peak used memory 20:18..01:21 8.8 GB) rather than d9_455_dir0_E_p5, which now waits (1988 new components done; it resumes as part 4 when a slot frees); resumed: d9_455_dir1_E_p5 part 4 skipping 1858, d9_555_E_trim part 5 skipping 921, d9_555_E_p5b part 4 skipping 2694; container restart at ~01:13 on 12-17: runner and memlog restarted 01:14, all four jobs resumed with the pm_tgt fix (d9_455_dir0_E_p5 part 3 skipping 2667, d9_455_dir1_E_p5 part 3 skipping 1395, d9_555_E_trim part 4 skipping 857, d9_555_E_p5b part 3 skipping 2049); d9_455_dir1_E_trim finished 13:27 (no separation, see Finished); d9_455_dir1_E_p5 (family E with --etrim, 4x5x5 dir 1, sources lam_1 >= 4: 16 sources, 4600 ordered components, the 727 pattern:3 components skipped by --resume) started 13:28 in its slot, finished 12-24 07:23 after 2456 new components (no separation, see Finished; restarted 12-16 23:52 as part 2 with the pm_tgt fix, skipping 1372; RSS since then up to 1.6 GB, was 3.3 GB); d9_455_dir0_E_trim finished 02:50 (no separation, see Finished); d9_555_E_p5 (family E with --etrim, 5x5x5, sources lam_1 >= 4: 16 sources, 5947 ordered components, the 933 pattern:3 components skipped by --resume) started 02:51 in its slot, OOM-killed 18:26 by the 14.34 GB cgroup limit (anon RSS 5.87 GB) after 736 new components (all equal); the runner learned hint 7.2 GB, too big next to the other three jobs, so it was continued at 18:30 as d9_555_E_p5b (same, --emax 4e7, resuming over d9_555_E and d9_555_E_p5_part1: 1669 components skipped), finished 12-23 16:45 after 2516 new components (no separation, see Finished; RSS since the restart 0.16..0.44 GB; before it grew steadily to 5.3 GB, partly from the per-target point-minor cache that comb_search now frees after each family E component (2026-12-16 23:50); restarted 23:52 as part 2 with that fix, skipping 1989); container restart at ~00:44 on 12-16: runner and memlog restarted 00:44, all four jobs resumed (d9_455_dir0_E_p5 part 2 skipping 1868 components (its own 935 and the 933 of d9_455_dir0_E_p3), d9_455_dir0_E_trim part 2 skipping 907, d9_455_dir1_E_trim part 3 skipping 656, d9_555_E_trim part 3 skipping 670); d9_455_dir0_E_p3 finished 19:51 (no separation, see Finished); d9_455_dir0_E_p5 (family E, dir 0, sources lam_1 >= 4: 14 sources, 5147 ordered components, the 933 of d9_455_dir0_E_p3 skipped by --resume) started 19:51 in its slot, finished 12-24 04:55 after 2628 new components (no separation, see Finished; waited from the 20:18 restart until 12-18 02:40, then resumed as part 4); d9_455_dir1_D_mid2 finished 18:46 (no separation, see Finished); d9_455_dir0_E_trim started 18:46 in its slot; d9_455_dir0_B_p5_mid6_all finished 12-15 03:58 (no separation, see Finished); container restart at ~01:14: runner and memlog restarted 01:14, all four jobs resumed (mid6 part 10 from its checkpoint, 7836 subsets of 51111|4221; d9_455_dir0_E_p3 part 2, d9_555_E_trim part 2 and d9_455_dir1_E_trim part 2 skipping the 801, 283 and 135 components already done); d9_555_D_mid2 finished 22:12 (no separation, see Finished); d9_455_dir1_B_p5_mid2_all finished 08:09 (no separation, see Finished); d9_455_dir0_B_p5_mid5_all finished 02:18 (no separation, see Finished); d9_555_E finished 11:32 (no separation among the 299 grids it could test; 11663 skipped by --emax, see Finished); d9_555_D, d9_455_dir1_D, d9_555_D_mid, d9_455_dir1_D_mid (04:36) and d9_555_D_mid2 (22:12) finished (no separation, see Finished); d9_455_dir1_E finished 14:00 (494 grids tested, no separation; 8826 skipped by --emax, see Finished); d9_555_E_trim (family E with --etrim, 5x5x5) started 12-14 14:01 and finished 12-18 02:40 (see Finished); d9_455_dir0_E_p3 (family E, dir 0, sources lam_1 >= 6) finished 12-15 19:51 (see Finished); d9_455_dir1_E_trim (family E with --etrim, 4x5x5 dir 1) finished 12-16 13:27 (see Finished); d9_455_dir0_E_trim (family E with --etrim, 4x5x5 dir 0) finished 12-16 02:50 (see Finished); queued next: d9_555_D_mid3 (aux 2, 12000..16000, ~8.5 GB; started 12-17 20:18, see above) and d9_455_dir1_D_mid3 (dir 1, the same band, @8), the latter started 12-18 20:45 when D_mid3 finished; then d9_455_dir1_B_p5_mid3_all and d9_555_B_p5_mid3_all (every subset, 4000..5000, @9), then the big jobs; mid6 (d9_455_dir0_B_p5_mid6_all) finished 12-15 03:58 (no separation, see Finished); d9_455_dir1_D_mid2 (family D, 4x5x5 dir 1, aux 2, 9000..12000) started 12-15 03:58 in its place and finished 18:46 (see Finished); mid6 restarted on the new code at 04:18 as part 8 (64 tested; right after a checkpoint of its non-direct target 51111|4311); mid5 restarted on the new code at 01:17 as part 11, right after a checkpoint; at 00:41 555 and dir1 restarted with the dominant and equal-member prunings and pruning below done paths (README 2026-12-13 00:45) as parts 14 and 13; at 23:08 all four restarted with --enum-undo --direct-skip --free-skip --prune-sat (README 2026-12-12 23:10) as 555 part 12, dir1 part 11, mid5 part 10, mid6 part 7; 555 and dir1 again at ~23:58 as parts 13 and 12 with the absorbed-member pruning and without --free-skip; mid5_all and mid6_all restarted with --direct-skip at 21:08 as parts 9 and 6; all four resumed at 01:43 from their checkpoints after a container restart at ~01:42; mid5_all, mid6_all and 555 restarted with --skip-mirror at 07:33, 07:36 and 07:41 as mid5_all part8, mid6_all part4 and 555 part11; dir1 part10 untouched; mid6_all OOM-killed at 19:08 and relaunched with --enum-undo at 19:27 as part 5, runner restarted then):
  the every-subset fillers (d9_555_B_p5_mid2_all finished 10:48, see Finished; its notes in README 2026-12-01..12-13)
  (d9_455_dir1_B_p5_mid2_all finished 2026-12-14 08:09, see Finished), both resumed from their checkpoints, and, since d9_455_dir0_B_p5_mid3_all finished at
  (d9_455_dir0_B_p5_mid5_all finished 2026-12-14 02:18, see Finished),
  (d9_455_dir0_B_p5_mid6_all finished 2026-12-15 03:58, see Finished).  (4 CPUs; memory is the limit.)
* Since 2026-12-12 07:35 the dir-0 and 5x5x5 jobs run with --skip-mirror (a target (nu, mu) is skipped once its mirror (mu, nu)
  is done: the swap of the two C^5 target factors is a symmetry; README 2026-12-12 07:35); this halves their remaining work.
* Queued 2026-12-13 10:55 (before the big jobs): family D (family B with --aux 2: the sum over the sources of a fixed target
  through a shared Y = C^2 on the target side; so far only on 4x5x5 dir 0, no separation) for 5x5x5 (d9_555_D, running since
  10:56, done 15:36) and 4x5x5 dir 1 (d9_455_dir1_D, 15:36..21:29): sources lam_1 >= 7, every subset at every combination of the levels 1 and g, sizes
  <= 6000 at aux 2; --direct-skip, and --skip-mirror for 5x5x5 (all 141 aux-2 mirror pairs of d9_455_dir0_B agree).
* Queued (since 2026-12-07 09:20 at the end of jobs_d9.txt, after the fillers): d9_555_B_big (running since 2027-01-01 06:53, see above) and d9_455_dir1_B_big, each alone (sources lam_1 >= 7, size 6000..25000, ~12 GB each).
* Dropped: d9_455_dir0_B_p4_mid (dir 0, sources lam_1 >= 5, size 3000..6000, subsets of at most 3 members): subsumed by the
  finished lam_1 >= 4 bands d9_455_dir0_B_p5_mid2..mid5 (same test on a superset of members; see README, 2026-11-20).
