# kz555d8a: Koszul flattenings of isotypic tensors, 555 rank 9 vs 10, degree d=8, part A

Agent kz555d8a (Opus), started 2026-12-24 07:10 UTC, 4 workers (OPENBLAS_NUM_THREADS=1).  Partner: kz555d8b (odd positions).

## Scope
- Priority list (genlist.py, priority_table.txt): 195 components (la|lb|lc) of T^{(x)8}, C^5, g>0, every factor = a factor
  of a d=6 7|8 hit ((222|222|3111) or (3111|3111|51)) plus 2 boxes, up to S3, sorted by g*prod(dims).
  kz555d8a = even positions (98 components, 4 interleaved queues q0..q3), kz555d8b = odd positions.
- Flattenings (big.py, copy of big555/big.py): k=1 Koszul p=1,2,3 on one factor, two-factor wedges dp=(1,1), place
  'gen' (generic functional on the multiplicity space) and M merged into factor 0/1/2 for g>=2; quotients by choose2
  (rule (1): plain factors on the small side kept full, both orientations), S=6000, S2=12000, E=7e7, minside 1000.
  Rank at r=9 first; if not full: r=10 (climb) and r=8 (profile); a 9|10 candidate gets a second rank-9 tensor.
- Phase 1 (from 08:45): single-factor Koszul + 'gen' only (the type of both d=6 hits) on all 98 components.
  Phase 2: two-factor wedges + stacks.  The first ~14 components were scanned with ALL configs before phase 1.

## Code changes
- iso4fast.py: Y4 by ONE tensor network with separate point indices a, b, c (stackkk.iso4 paired b, c into nb*nc
  columns), and pick_fills_cheap: tableau fillings tried in order of opt_einsum flop estimate (random fillings of one
  component differ 5.8e9 .. 3.5e12 flops).  Same Y4 entries as iso4 for the same fillings (checked); Y4 for
  (2222|3221|5111) 797 s -> 9 s.
- big.py: --climb mode also computes the r=q-1 profile when rank(q) is not full (--lo 1).
- NQ raised 400 -> 2000 (from 08:30): factors up to dim 2000 are no longer pre-quotiented (they were pre-quotiented
  to 400 before, i.e. not full; the 3 components affected are in redo_nq.txt and will be rescanned).

## Calibration (2026-12-24 07:15, PRIME=524269, seeds 11 and 12, both reproduced exactly, also after iso4fast)
- (222|222|3111) gen Koszul p=2 on B m=(46,11,70) 3850x7590: r=7 3780 (2nd tensor 3780), r=8 3850, r=6 2120.
- (3111|3111|51) gen Koszul p=1 on B m=(70,11,350) 3850x3850: r=7 3553 (3553), r=8 3850, r=6 2035.

## Results (running)
see the table below (updated at each push).

## Restart
    mkdir -p /home/user/kzrun && cp separator_search/kz555d8a/run/* /home/user/kzrun/ && cp separator_search/kz555d8a/logs/*.log /home/user/kzrun/
    cd /home/user/kzrun && for w in 0 1 2 3; do (setsid nohup ./keep1.sh $w > /dev/null 2>&1 < /dev/null &); done   # phase 1
    # phase 2 (all configs, resumes from w$w.log and skips keys already in p1_w$w.log): ./keep.sh $w with RES extended
    python3 summ.py      # summary: END count, non-full lines, VAR = rank changes between r=8,9,10
