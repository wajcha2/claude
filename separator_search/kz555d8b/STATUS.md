# kz555d8b: Koszul flattenings of isotypic tensors, 555 rank 9 vs 10, degree d=8 (part B = odd positions)

Agent kz555d8b (Opus), started 2026-12-24 07:09 UTC. Partner kz555d8a takes the even positions.

## Scope
Components (la|lb|lc) of T^{(x)8}, C^5, g>0.  Order: the 195 priority components of
../kz555d8a/priority_table.txt (copy: priority_table_d8a.txt; each factor = a factor of a d=6 hit (222|222|3111) or
(3111|3111|51) plus two boxes, up to S3, sorted by g*prod(dims)) -- I take its ODD positions (97); then the remaining
534 g>0 components (rows 'R' of prio_d8.txt, from prio.py, same cost order) -- ODD positions there (267).
Distributed round-robin to 4 workers: lams_w0..3.txt.
Flattenings (big555/big.py): place gen + M merged into factor 0/1/2 for g>=2; single-factor Koszul dp=1,2,3
(V -> Lambda^{1+dp}V (x) Lambda^dp V^*) and two-factor wedges dp=(1,1); both orientations, plain factors on the small side
kept full; S=6000, S2=12000, E=1e8, minside 1000.  Rank at q=9; if not full, climb to r=10.

## Calibration (2026-12-24 07:12, PRIME=524269, seeds 11 and 12) -- reproduced
(222|222|3111) gen Koszul p=2 on B m=(46,11,70) 3850x7590: 3780 (r=7) / 3850 (r=8), both seeds.
(3111|3111|51) gen Koszul p=1 on B m=(70,11,350) 3850x3850: 3553 / 3850, both seeds.  Logs: logs/cal_*.log

## Result (final, 2026-12-24 18:20 UTC): NO separator, no 9|10
- 82 of my 97 priority components (part A's table, odd positions) and 20 of the 267 other components (rows R of prio_d8.txt)
  complete for single-factor Koszul dp=1,2,3 (gen + stacked places 0/1/2 for g>=2).  ~3550 flattening ranks in all
  (1361 gen, 2190 stacked; incl. a first all-config pass with two-factor wedges dp=(1,1) on the first 14 components).
- Every flattening is FULL at r=9 except 77 with a CONSTANT deficit (rank(9) = rank(10)): structural, from a wedged factor
  quotiented to <= 5-9 dims or 10/15-dim factors (e.g. (5111|3221|22211) V0+1,V1+1 deficit 450 at r=9 and 10).
  No flattening has rank(9) < rank(10).  So the d=6 7|8 Koszul hits do NOT extend by two boxes to a 9|10 at d=8 within this scope.
  (Full at 9 says nothing about r=8: the 8|9 profile was not computed.)
- Settings history: first ~2 h S=6000/S2=12000 (all cfgs), then S=4000/S2=8000 (as big555 d=6; the deficit is intrinsic, size
  irrelevant once plain factors on the small side are full; flattenings that cannot keep them full are skipped).
- Stacked-place bug (found by kz555d7): big.py's true-dims rank row-reduced the cached Y4(q+1) in place.  bigf.py has the fix
  (np.array copy); all stacked-place lines computed before 09:30 UTC were discarded and recomputed (originals in logs/buggy_stacked/).
- Caveat: for big components (g*prod(dims) > 3e7, e.g. (5,2,1|3221|3221) g=9 NQ=140, (422|3221|3221) g=7 NQ=160) the factors are
  pre-quotiented to NQ < dim, i.e. a plain factor is NOT full: by lesson (1) these may hide an intrinsic kernel.  Raising --ygrid
  costs memory (Y4 is g*prod(min(dim,NQ)) float64).
- Cost: building Y4 dominates for g>=3 components with 175-315-dim factors (35-85 min per rank level, iso4fast with CAP 2^25;
  CAP raised to 2^26 in iso4fast.py for future runs, untested at scale).

## Remaining
- 15 priority components (all large, g 2-9): table positions 141,149,151,157,159,165,167,173,175,181,183,185,189,191,193.
- 247 of the other components; two-factor wedge pass (run.sh W multi) on everything after the first 14 components.

## Code
bigf.py = big555/big.py + kz555d8a iso4fast (iso4_fast, pick_fills_cheap) + stacked-place fix.  run.sh W [koszul|multi].

## Restart
    cd separator_search/kz555d8b && mkdir -p /home/user/kzrun && cp logs/scan_w*.log /home/user/kzrun/ 2>/dev/null
    for w in 0 1 2 3; do (setsid nohup ./run.sh $w koszul > /dev/null 2>&1 &); done   # resumes from /home/user/kzrun/scanK_wW.log + scan_wW.log
    # then the wedge pass: ./run.sh W multi (log scanM_wW.log).  Watch memory: <= 4 workers on 15 GB.
