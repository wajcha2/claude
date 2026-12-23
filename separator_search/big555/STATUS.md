# big555: LARGE-matrix Koszul and multi-factor-wedge flattenings of isotypic tensors, 555 rank 9 vs 10

Agent big555 (Opus), started 2026-12-23 19:25 UTC, shared machine (1 compute process, OPENBLAS_NUM_THREADS=1).

## Scope
k=1 flattenings of the isotypic tensor Y(T) of a component (la|lb|lc) of T^{(x)d} (generic functional on M, or M merged
into factor s when g>=2): exterior shifts dp_i in {0,1,2} on 1, 2 (or 3) factors, V_i -> Lambda^{1+dp}V_i (x) Lambda^dp V_i^*,
J and I of a shifted factor on opposite sides, each side spanning >= 2 factors.  Y4 is evaluated on a BASIS of orbit points
(exactly dim points, no orbit-point quotient), then generic random quotients per flattening.  NEW compared to the old
sweep (koszul5_d*_done.log: wedged factor m = 5..12, plain factors full, Lambda^p side always the small side, all full rank):
large wedge quotients, the other orientation (Lambda^{p+1} side small, plain factor on that side quotiented), and multi-factor wedges.

## Code (this directory)
- fastrank.py: two-level blocked exact rank mod p (outer panel 512 + inner 32, triangular inverse + one GEMM per panel):
  6000^2 11 s, 12000^2 64 s on one core (isoflat.modrank: 31-39 s at 6000^2).  Checked against modrank.
- big.py: driver.  Quotient choice choose2(): for each mask and each orientation (dom small / cod small): plain factors on
  the SMALL side kept full (a quotient there restricts the domain and kills special kernel vectors -- verified on 444),
  then small side as large as possible (log buckets), then keep plain factors full; small <= S, big <= min(S2, ratio*small).
  Rank at q first, q+1 only if not full, then q-1 (profile) and a second rank-q tensor when rank(q) < rank(q+1).
- run.sh NAME d lamsfile [args]: resumable runner (logs in /home/user/big555_run, copied to logs/).

## Calibration (444, rank 6 vs 7, d=5 (311|221|221), gen)
- Koszul p=2 on B, m=(36,8,20): 692/996/996/1008 (r=5/6/6'/7); m=7: 700 = full (does not separate) -- reproduced.
- Larger matrices keep the separation: Koszul p=2 m=(36,20,16) 11200x4320: 3084/4308/4308/4320; m=(36,10,13) 2860x2808:
  1992/2796/2796/2808; m=(36,20,12) 4400x2376: 1680/2364/2364/2376.
- Multi-factor wedge V1:{1}+1; V2:{1}+1, m=(36,8,20) 5320x5760: 3730/5094/5094/5124 (gap 30); m=(36,11,15) 5775x5940:
  3860/5274/5274/5304 (gap 30).
- Quotienting a plain factor on the small side (e.g. A 36->25 or 32) or the wrong orientation kills the separation.
(logs/cal444_*.log)

## Key observation (2026-12-23 21:30): the rank deficit is INDEPENDENT of the quotient size once the kernel side is the
## small side -- big matrices do not buy anything by themselves
- 555 d=5 (221|221|221) gen, Koszul p=1 on C with A, B full: m=(75,5,52) 3900x6630 ranks 3829/3899/3900 at r=5/6/7;
  m=(75,5,75) 5625x13875 (old sweep: m=12): 5554/5624/5625 -> deficits 71 (r=5), 1 (r=6), 0 (r=7) for both sizes.
  Koszul p=2 m=(75,56,10) 6720x3375: 2726/3365/3375 at r=5/6/7 (deficit 10 at r=6).  => these separate 555 rank 6|7 only.
- 444: the same (deficit 12 at m=8, 10+3 and 16; multi-wedge deficit 30 at (8,20) and (11,15)).
- So a k=1 flattening has an intrinsic kernel dimension K(r) (kernel on the small side, plain factors there kept full),
  decreasing in r; quotient sizes only have to make the kernel side the smaller one.  The old sweep (Lambda^p side small,
  plain factors full, m = 5..12) therefore already measured K(9) = 0 for single-factor Koszul p = 1, 2 of all computed
  components; what is new here is the multi-factor wedges, the other orientation, and the size-skipped components.
- Sensitivity level so far: 555 d=4 (211)^3, (22|31|31): every k=1 flattening (1 or 2 wedged factors, S=4000) FULL at r=7.
  555 d=5 (221)^3, (311)^3: FULL at r=7 (probe_d5_q7.log); (221)^3 Koszul deficits only at r<=6.

## First 555 hits of the "right orientation" (2026-12-23 22:30) -- only 7|8
- d=6 (222|222|3111) gen, Koszul p=2 on B (222, 50-dim), small side Lambda^2 B' (x) C (C = 3111, 70-dim, full),
  m=(46,11,70) 3850x7590: ranks 3780 (r=7) / 3850 (r=8): deficit 70 = dim C at r=7, none at r=8.  Same flattening with
  p=3, m=(50,9,70) 5880x6300: 5439 / 5880 (r=7/8).  => separates 555 rank 7|8, not 8|9.  This is the 555 analogue of
  the 444 d=6 Landsberg-Manivel (salmon) Koszul separator (3111|222|222), which detects n+2 in both formats.
  The old sweep missed it because with m=6 the Lambda^2 B' (x) C side was the LARGER side (1050 vs 1000).
- d=6 (3111)^3 Koszul p=1/p=2: big deficits at r=6 (855/3648/3990 at r=5/6/7), none at r=7.
