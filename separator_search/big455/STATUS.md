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

## Runs (455, q = 8: rank at r=8, then r=9 only if r=8 is below the small side; logs/*.log; summary: python3 summ.py logs/X.log)
Families: k=1, one wedge dp in {1,2} on each factor (all masks with J/I of the wedged block on opposite sides, both
orientations); d5 additionally 2 wedges (dp in {1,2}^2) and 3 wedges (1,1,1).  g >= 2: placements gen,0,1,2 (stacked).
| log | components | flattenings | small side max | hits |
| d5 (k=1 1/2/3 wedges) | 57 of 82 (cost order) | 4686 | 3000 | 0 |
| d5k1 (1 wedge)        | remaining 25 -> d=5 COMPLETE | 892 | 6000 | 0 |
| d6k1 (1 wedge)        | 234 of 250 COMPLETE except 16 skipped (Y4 grid cost > 2e7: (42|411|411), (42|321|411), (42|51|51), (42|42|51), (321|321|411), (321|42|42), (321|321|42), (51|321|321), (51|51|51), (51|42|51), (51|42|42), (411|321|321), (321|321|321), (42|321|42), (42|321|321), (42|42|42)) | 9722 | 6000 | 0 |
| d7k1 (1 wedge)        | 274 of 639 (cost order) | 13859 | 4000 | 0 |
| d8k1 (1 wedge)        | 175 of 1578 (cost order) | 6770 | 3000 | 0 |
Total ~36000 flattenings, NO 8|9 separator.

Y-special flattenings (rank(8) = rank(9) < rank of a random tensor of the concise shape): 221, all with the wedge
on a small factor (4-, 5-, 6-, 10-, 15-, 20-dim: S_{2111}C^4, S_{21111}C^5, S_{2211}C^4, S_{22111}C^5, S_{31111}C^5,
stacked 2x10) or the known (8|22211|22211) family (800/800 vs 900, as kk455).  Profiles checked (one.py, r=5/6..9, gen):
  (2111|2111|5) V1+1 m=(2,24,21): 454/489/489/489/489, gen 504 (saturated from r=6)
  (222|222|6) V0+1 m=(9,50,204): 980/1610/1610/1610, gen 1800 (r=6..9; saturated from r=7)
  (511|31111|31111) V2+1 m=(94,14,15): 0/450/1200/1200/1200, gen 1410 (saturated from r=7)
  (2221|421|511) V0+1 m=(4,400,272): 1160/1260/1260/1260, gen 1600 (saturated from r=7)
  (511|22111|31111) place 1, V1+1 m=(96,20,11): 720/1455/1510/1510, gen 1920 (r=6..9): separates 7|8, saturated at 8.
So these flattenings see rank <= 7 (or <= 6) structure but are blind between 8 and 9.

## Hits
None.

## Conclusions / what remains
- The plain-factor rule matters (444 calibration) and the scanner finds every known 444 Koszul-of-isotypic separator
  (d=5 and the d=6 family, incl. multi-wedge), but for 455 r8|9 no k=1 flattening (single wedge for d=5..8, multi-wedge
  for most of d=5) separates; deficient flattenings have rank(8) = rank(9) (usually = the structural/generic rank).
- Not done: d=6 16 big g>=2/large-dim components (grid cost), d=7 365 and d=8 1403 costlier components (single wedge),
  multi-wedge for d>=6, sides > 6000 (fastrank handles 8000^2 in ~12 s; memory was the limit on the shared machine).

## Restart (resumes from the logs' #END lines)
    cd separator_search/big455 && nohup setsid sh run.sh d7k1 4,5,5 7 8 --smax 4000 --ent 4e7 --nwedge 1 >/dev/null 2>&1 &
    cd separator_search/big455 && nohup setsid sh run.sh d8k1 4,5,5 8 8 --smax 3000 --ent 3e7 --nwedge 1 >/dev/null 2>&1 &
(run.sh writes /home/user/big455_run/NAME.log; copy the logs there first: cp logs/d7k1.log /home/user/big455_run/.)
Single profile: python3 one.py 4,5,5 'lam' place 'cfg' 'm0,m1,m2' mask r1,r2,.. [seed] [Nmax]
Verification of a hit: same one.py with seeds 11,12 and PRIME=524269.
