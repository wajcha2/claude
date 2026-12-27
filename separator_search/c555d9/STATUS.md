# c555d9: combine DEFICIENT 555 d=9 isotypic components (rank 9 vs 10) -- wave 5 -- FINAL 2026-12-27 19:40Z

**Result: no separator.** 47 combined lattices (family A: fixed source, sums over targets; family B: fixed target, sums over
sources), every subset walked exhaustively except A 621 (stopped at 32564 subsets after 4 h): every combined flattening has the
same rank on the random rank-9 and rank-10 tensors (seed 5, p = 524287). No near-miss: maxgap 0 everywhere, so no hit needed
re-checking with other seeds / the second prime.

## Method
- Deficient lines: `parse_def.py` over all 555 d=9 sweep logs (s555a, s555b, isotypic_flattenings/hwv5_d9_*): 1415 components,
  7324 flattenings, 514 deficient (rank on r=10 below min(rows, cols)), none separating; grouped per source (`planA.txt`) and per
  target (`planB.txt`).
- Same Context / LatticeFamily / tensors / disk cache as combined/combflat.py (branch claude/project-thread-xi7m9v).
- New driver `kcs.py`: dim(sum V_s) = ncols - dim(cap Ann V_s). Deficient members have small annihilators, so each subset costs a few
  small products; depth-first walk over ALL subsets (levels 1 and g, one level per member), pruning only (a) branches saturated on
  both ranks and (b) members already inside the current sum on both ranks (those branches repeat the one without the member). So
  "complete" = every subset covered. Family A with kcap = n1 (target samples K = min(n23, n1)+8, exact by Context.exact).
- Calibration: 444 d=6 family B (321|222) {51,42,411}: 196/316/320 (comb_search and kcs.py); 445 d=8 single 62 (332|3221) 663/675.
- Job groups (`jobs_k.txt`): A_<lam> = strictly deficient targets of lam (both orientations); A2_<lam> = those plus every
  target-capped target (g*n23 < n1, the regime of the C^5 d=5 7|8 hit); B_<mn> = deficient sources of a target; B2_<mn> = every source
  that does not saturate a small target (n23 <= 8000), including lam_1 <= 5 sources never combined before at d=9.

## Results (one line per lattice; logs/<job>_part*.log, summary line `famA ...`/`famB ...`)
| lattice | members | subsets walked | status | maxgap | dim of the full sum r9/r10 |
|---|---|---|---|---|---|
| famA lam=4311 | 11 | 208 | complete | 0 | 720/720 |
| famA lam=4311 | 2 | 8 | complete | 0 | 720/720 |
| famA lam=432 | 13 | 662 | complete | 0 | 1120/1120 |
| famA lam=432 | 2 | 8 | complete | 0 | 1120/1120 |
| famA lam=441 | 18 | 580 | complete | 0 | 980/980 |
| famA lam=441 | 9 | 65 | complete | 0 | 980/980 |
| famA lam=51111 | 4 | 35 | complete | 0 | 25/25 |
| famA lam=5211 | 15 | 1511 | complete | 0 | 945/945 |
| famA lam=5211 | 4 | 35 | complete | 0 | 240/240 |
| famA lam=522 | 13 | 1035 | complete | 0 | 1200/1200 |
| famA lam=522 | 8 | 204 | complete | 0 | 1200/1200 |
| famA lam=531 | 20 | 25079 | complete | 0 | 2430/2430 |
| famA lam=6111 | 20 | 296 | complete | 0 | 360/360 |
| famA lam=6111 | 27 | 676 | complete | 0 | 560/560 |
| famA lam=621 | 40 | 32564 | STOPPED: node/time budget | 0 | 2625/2625 |
| famA lam=711 | 56 | 12145 | complete | 0 | 1540/1540 |
| famA lam=81 | 54 | 6190 | complete | 0 | 1560/1560 |
| famA lam=9 | 10 | 1023 | complete | 0 | 665/665 |
| famA lam=9 | 11 | 76 | complete | 0 | 665/665 |
| famB mn=22221|32211 | 7 | 74 | complete | 0 | 225/225 |
| famB mn=22221|3222 | 6 | 63 | complete | 0 | 345/345 |
| famB mn=22221|33111 | 6 | 63 | complete | 0 | 250/250 |
| famB mn=22221|333 | 6 | 40 | complete | 0 | 875/875 |
| famB mn=22221|42111 | 8 | 601 | complete | 0 | 525/525 |
| famB mn=22221|51111 | 10 | 275 | complete | 0 | 350/350 |
| famB mn=32211|32211 | 8 | 338 | complete | 0 | 2025/2025 |
| famB mn=3222|32211 | 7 | 135 | complete | 0 | 3150/3150 |
| famB mn=33111|32211 | 7 | 236 | complete | 0 | 1950/1950 |
| famB mn=33111|3222 | 7 | 145 | complete | 0 | 3500/3500 |
| famB mn=33111|33111 | 10 | 1768 | complete | 0 | 2500/2500 |
| famB mn=3321|22221 | 2 | 3 | complete | 0 | 1400/1400 |
| famB mn=333|33111 | 3 | 11 | complete | 0 | 8680/8680 |
| famB mn=42111|22221 | 3 | 17 | complete | 0 | 455/455 |
| famB mn=42111|333 | 2 | 3 | complete | 0 | 3570/3570 |
| famB mn=4221|22221 | 6 | 41 | complete | 0 | 2400/2400 |
| famB mn=4311|22221 | 6 | 88 | complete | 0 | 3600/3600 |
| famB mn=432|22221 | 2 | 3 | complete | 0 | 3570/3570 |
| famB mn=441|32211 | 2 | 3 | complete | 0 | 3570/3570 |
| famB mn=51111|22221 | 6 | 44 | complete | 0 | 205/205 |
| famB mn=51111|32211 | 11 | 1067 | complete | 0 | 2845/2845 |
| famB mn=51111|3222 | 6 | 90 | complete | 0 | 2480/2480 |
| famB mn=51111|33111 | 12 | 1735 | complete | 0 | 2900/2900 |
| famB mn=51111|432 | 2 | 3 | complete | 0 | 3570/3570 |
| famB mn=51111|51111 | 10 | 245 | complete | 0 | 1715/1715 |
| famB mn=5211|22221 | 8 | 485 | complete | 0 | 4725/4725 |
| famB mn=5211|3222 | 3 | 17 | complete | 0 | 2080/2080 |
| famB mn=6111|22221 | 2 | 3 | complete | 0 | 120/120 |

Observations: the structural kernels coincide rather than mix. E.g. all 20 deficient targets of source 6111 span the same 360 of
560 dimensions, the 10 deficient targets of source 9 span 665 of 715, the 7 deficient sources of target 33111|32211 span 1950 of 2250,
all at both ranks. Two-member groups far from the target size are direct sums (63+54: 2200+1370 = 3570).

## Not done
- Family A for sources 54, 72, 63 (A2_54/72/63 in jobs_k.txt; 49-68 members, flattenings ~5-10 h per source on one core);
  source 621 walk unfinished (32564 subsets, no drop).
- Family B: 30 groups far from the target size skipped (`dropped_B.txt`), 9 lattices > 18000 postponed, 3321|3222 (7+ GB) skipped;
  B 42111|32211 unfinished; B2: 22 of 31 small targets not run (22221|3321, 32211|32211, 33111|33111 were running).
- Koszul blocks sharing a target and d=8: not started.

## Restart
    git worktree add --detach /home/user/xi origin/claude/project-thread-xi7m9v; pip install numpy sympy opt_einsum
    mkdir -p /home/user/c555d9 /home/user/work/logs; cp separator_search/c555d9/*.py separator_search/c555d9/*.txt separator_search/c555d9/w.sh /home/user/c555d9/
    cp separator_search/c555d9/logs/* /home/user/work/logs/   # then delete part logs without 'FOUND (printed lines)'
    cd /home/user/work && setsid nohup python3 /home/user/c555d9/runner.py 4 /home/user/c555d9/jobs_k.txt > runner.out 2>&1 &
    # keep the session busy with foreground waits: /home/user/c555d9/w.sh 570 ; watch memory (A2_621 walk ~4-9 GB)
