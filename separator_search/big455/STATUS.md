# big455: large Koszul / multi-factor-wedge flattenings of (stacked) isotypic tensors, 455 rank 8 vs 9

Agent big455 (Opus), started 2026-12-23 19:25 UTC, shared machine (2 processes, OPENBLAS_NUM_THREADS=1).

## Code (this directory)
- fastrank.py: exact rank mod p of big dense matrices: random compression R M to a square matrix when the shape is
  unbalanced (> 1.3), then recursive in-place LU (column splitting, column skipping for rank deficiency, first-nonzero
  row pivoting) with float64 BLAS matmuls (<= 2^12-term sums, operands |x| < 2P) and floor-based mod.  Checked against
  isoflat.modrank on random / low-rank / structured / zero matrices.  Speed (1 thread): 2808^2 0.8 s, 4000^2 2.0 s,
  8000^2 11.6 s (isoflat.modrank 4000^2: 12.9 s).
- big.py: concise (stacked) isotypic tensor Z (kk455/stackkk.py iso4/stack3, each factor projected to its true dim),
  k=1 KK matrices (kk_tensor), ranks via frank.
- one.py: rank profile of one flattening for a list of quotient dims.
- bigscan.py: scan driver (see rule below); run.sh: resumable driver (logs /home/user/big455_run/NAME.log).

## Calibration (444 r6|7, d=5 (311|221|221) gen, Koszul p=2 on B, Y concise (36,20,20))
one.py, ranks at r=5,6,7 and a random tensor of the concise shape:
  m=(36,8,20) 1120x1008: 692/996/1008/1008 (reproduced); m=(36,7,20): 510/700/700/700; m=(36,6,20): 354/400/400 (fail).
  Bigger B quotient: m=(36,10,20) 1608/1620, (36,14,20) 3264/3276, (36,20,20) 22800x6840: 6828/6840 (r=6/7):
  the defect is a constant 12, visible as soon as the side Lambda^2 B' (x) A^* is the SMALLER side.
  Quotienting the plain factor of the SMALL side kills it: (30,8,20) 840x1120 rank 840 (A cut), (24,8,20) 672,
  (36,8,16) 896x1008 rank 896 (small side now Lambda^3 B' (x) C with C cut), (36,9,12) 1008x1296 rank 1008 (same),
  (20,10,20), (12,12,20): full rank.
  But quotienting the plain factor on the BIG side is fine as long as it stays big: bigscan finds
  m=(36,13,11) 2808x3146: 2796/2808  *** SEPARATES (logs/cal444_d5.log).
RULE used by bigscan: plain factors on the small side at FULL concise dim; wedged factors m as large as the size limit
allows; plain factors on the big side cut to the minimum keeping big >= small + margin.  The earlier 455 scans (kk455)
cut every factor to tiny quotients (e.g. m=(12,3,26) of (40,60,60)), which by this calibration hides defects.

Scanner check on 444 d=6 (3111|222|222) (logs/cal444_d6.log, smax 1500): 17 separating k=1 flattenings found, incl.
3-wedge V0+1,V1+1,V2+1 m=(10,4,8) 1440x1680 1296/1320 and V0:{1}+2;V2:{1}+1, V1+1;V2+1 1000x2025 879/955.

## Runs (455, q = 8: rank at r=8, then r=9 if r=8 is not full; logs/*.log; summary: python3 summ.py logs/X.log)
- d5: all 82 d=5 components (g=2: placements gen,0,1,2), k=1 configs: 1 wedge dp 1,2; 2 wedges dp in {1,2}^2;
  3 wedges dp (1,1,1); all masks with J/I of a wedged block on opposite sides; both orientations; smax 3000, ent 3e7.
  Stopped at 23:05 after 57 components (cost order); the remaining 25 components were done single-wedge only (d5k1,
  smax 6000).  d=5 COMPLETE: 4686 + 892 flattenings, 0 hits.  Y-special (rank(8)=rank(9) < random tensor of the shape)
  only where the wedged factor is 4-dim ((2111) on C^4), and those saturate at r=6 (one.py: 454/489/489/489/489, gen 504).
- d6k1: all 250 d=6 components (g>=2: gen,0,1,2), single-wedge Koszul dp 1,2, both orientations, smax 6000, ent 6e7.
- d7k1: d=7 (639 components, cost order), single-wedge, smax 4000 (started ~00:00 UTC, partial).
