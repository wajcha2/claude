# kz555d7: 555 (rank 9 vs 10, and 8|9) Koszul / two-factor-wedge flattenings of isotypic tensors, degree d=7

Agent kz555d7 (Opus), started 2026-12-24 07:05 UTC, own container (4 cores; an orphaned big555 d=6 keep.sh loop also runs here).

## Scope
All 297 components (la|lb|lc) of T^{(x)7}, T in C^5(x)C^5(x)C^5, with big.py (since 11:10 = kz555d8a copy of big555/big.py: same fix + iso4fast.py fast Y4 + cheapest fillings; big_kz.py = my earlier minimal fix; first 50 min with the buggy big555 version, stacked lines redone):
k=1 flattenings of Y(T): single-factor Koszul p=1,2,3 on each factor, two-factor wedges dp=(1,1); places gen and
M merged into factor 0/1/2 for g>=2; both orientations, plain factors on the small side kept full (lesson (1));
S=4000 (small side), S2=8000, E=1e8, minside 1000.  Rank at r=8 first; if not full climb r=9, 10
(q=8 --climb 9; second rank-9 tensor automatically if rank(9) < rank(10)).
Order: 26 components that extend the two d=6 hits by one box per factor (lams_pri.txt), then the remaining 271 by
cost g*dim(A)dim(B)dim(C) (lams_rest.txt); split round-robin over 4 workers (lams_w0..3.txt).

## !!! BUG in big555/big.py (affects every thread using it: big555, kz555d8a, kz555d8b, kz455) -- found 2026-12-24 10:00
For a stacked place (M merged into factor 0) the line
    fr = [fastrank.rank2(np.moveaxis(Zh, i, 0).reshape(nz0[i], -1), P) for i in range(3)]
passes a transposed VIEW of the cached Y4(q+1) to fastrank.rank2, which (shape[0] > shape[1] branch:
np.ascontiguousarray(A.T) returns the same memory) row-reduces it IN PLACE.  From then on Ycache[q+1] is garbage for
place 0 and for the later places 1, 2 of the same component (gen comes first and is NOT affected; the calibration hits
are gen and stay valid).  Symptom: for g>=2 components in stacked places the rank at r=q+1 is too high, e.g.
(22111|31111|511) place 0, Koszul p=1 on B, m=(20,13,120) 1560x1560: 910 / 1534 / 910 / 910 at r=8/9/10/11 (non-monotone;
fixed code: 910 at all r).  Consequences: in stacked places a flattening that is NOT full at q+1 looks full there
(climb stops, false "q|q+1 separation", missed q+1|q+2 deficits); with q=9 this produces FALSE 9|10 hits in stacked places
(the q2 second-seed check uses an uncorrupted tensor and would expose them).  Results with rank(q) = full are valid.
FIX (kz555d7/big.py): copy before ranking: fastrank.rank2(np.array(np.moveaxis(Zh, i, 0).reshape(nz0[i], -1), dtype=np.float64), P).
Reproduce: python3 big555/big.py 5,5,5 7 8 --lams '((2,2,1,1,1),(3,1,1,1,1),(5,1,1))' --place 0 --cfgs koszul \
   --only 'V0:{1}; V1:{1}+1; V2:{1}' --msfix 20,13,120 --minside 1000 --climb 10 --seed 11   (vs kz555d7/big.py)
kz555d7 dropped all its stacked-place lines of g>=2 components and recomputes them with the fixed copy.

## Calibration (reproduced 2026-12-24 07:08, logs/cal_*.log)
- d=6 (222|222|3111) gen Koszul p=2 on B, m=(46,11,70) 3850x7590: 3780/3850 (r=7/8) for seeds 11, 12 and PRIME=524269.
- d=6 (3111|3111|51) gen Koszul p=1 on B, m=(70,11,350) 3850x3850: 3553/3850 for seeds 11, 12 and PRIME=524269.

## Result (final, 2026-12-24 19:00 UTC, ~12 h): NO separator, no 8|9 and no 9|10
- 258 of 297 d=7 components finished (all 26 priority extensions of the d=6 hits + the 232 cheapest others),
  ~10000 flattenings (logs/d7_w0..3.log, logs/summary.txt).  39 largest components left (remaining.txt; dims 540-840,
  g up to 9, e.g. (421|421|421), (52)^3, (511)^3).
- EVERY flattening is full at r=8 except ~400 CONSTANT structural deficits (same rank at r=8, 9, 10, e.g.
  (31111|31111|511) gen Koszul p=1 on B 1725x1575: 1400/1400/1400; these come from det-twisted small factors
  (31111) = S^2 (x) det, (22111) = Lambda^2 (x) det, and from Z factor ranks < dim).  No rank increase between r=8, 9, 10
  anywhere => no K(8)>0 and no K(9)>0 in this family at d=7.
- The degree law does NOT continue by "one box per factor": probe (logs/probe_q6.log, gen, Koszul only, q=6):
  (2221|2221|4111) and (2221|2221|3211) separate only 6|7, e.g. Koszul p=1 on B m=(27,24,160) 3840x7452:
  2400 / 3840 (r=6/7); p=2 on B m=(40,9,160) 5760x3360: 3330 / 3360 (r=6/7).  So the d=7 extensions of the d=6
  7|8 hits are LESS sensitive (6|7) than the d=6 hits themselves.  The only "8|9" signals seen were the big.py bug below.
- Caveat: for factors with dim > NQ the stored Y4 is pre-quotiented (NQ 150-400 for the big components), so on those
  components the plain factor is not quite its full concise dimension (lesson (1)); affects mostly the largest comps.

## Restart
    cd /home/user/kzrun && for w in 0 1 2 3; do nohup setsid ./worker.sh $w > /dev/null 2>&1 & done
    # (copy worker.sh and lams_w*.txt from this directory to /home/user/kzrun; logs d7_w*.log resume via #END / key lines;
    #  copy logs/d7_w*.log back to /home/user/kzrun to resume after a container restart; clone at /home/user/kz555d7)
    # summary: python3 summ.py /home/user/kzrun/d7_w*.log
