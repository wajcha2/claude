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

## Results
### Phase 1 (single-factor Koszul p=1,2,3 on each factor, generic functional, both orientations): DONE 2026-12-24 15:40
- 95 of 98 components (all except the three giants ((4211|4211|62), (4211|4211|521), (4211|422|422)), g=5..13,
  dims 450x450x1440-ish: their Y4 needs factor pre-quotients far below the concise dimension, which rule (1) says
  kills the effect; stopped after ~1 h of Y4 building each).
- ~1000 Koszul flattenings (logs p1_w*.log + the gen lines of w*.log), sides 1000..6000 (big side <= 12000):
  EVERY flattening has FULL rank already at r=9.  No 9|10, and (since K(r) is decreasing) also no 8|9 among them at
  r=9-full ones; the r=8 profile was only computed when r=9 was not full (never, in phase 1).
- Only non-full lines anywhere: constant structural deficits of two-factor wedges on the 10/15-dim (22211)/(2222)
  factors (e.g. (22211|22211|3221) V1:{1}+1;V2:{1}+1 m=(10,5,59) 5450 at r=8,9,10), identical at r=8,9,10.
- Comparison: kz555d7 (d=7, 117/297 components at 13:40) also has no 8|9; the "one level per degree" law of
  big555 (d=5 6|7, d=6 7|8) does not continue for this flattening family at d=7 or d=8 near the d=6 hits.
### Phase 2 (two-factor wedges dp=(1,1) + stacks M->factor 0/1/2 for g>=2), from 15:40, running
see the end of this file.

## Restart
    mkdir -p /home/user/kzrun && cp separator_search/kz555d8a/run/* /home/user/kzrun/ && cp separator_search/kz555d8a/logs/*.log /home/user/kzrun/
    cd /home/user/kzrun && for w in 0 1 2 3; do (setsid nohup ./keep1.sh $w > /dev/null 2>&1 < /dev/null &); done   # phase 1
    # phase 2 (all configs, resumes from w$w.log and skips keys already in p1_w$w.log): ./keep.sh $w with RES extended
    python3 summ.py      # summary: END count, non-full lines, VAR = rank changes between r=8,9,10
