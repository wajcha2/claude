# kk455: Kronecker-Koszul flattenings of (stacked) isotypic tensors, 455 rank 8 vs 9

Agent kk455 (Opus), started 2026-12-23 08:15 UTC, shared machine (1 process).

## Scope
Kronecker-Koszul flattenings (Dolezalek-Michalek arXiv 2602.12762) applied not to T but to the (stacked) isotypic tensor
Y(T) of a component (la|lb|lc) of T^{(x)d}: Y4[j,a,b,c] (j = multiplicity index, g = Kronecker coefficient) with the
multiplicity space grouped with factor s = 0,1,2 ("place s") or a generic functional ("gen", the only choice for g = 1).
Each factor of the 3-tensor is first projected to its true (concise) dimension, then to a random quotient C^{m_i}
chosen per flattening so that both sides are <= cap.
Config families: k = 1 with exterior shifts dp_i in {0,1,2} on any subset of the three factors (26 configs; dp on one
factor = classical Koszul), and k = 2 "tang1": exactly one 2-block {12} with dp = 1 on one factor, singletons dp <= 1
(30 configs; contains the tangency flattening).  Up to 4 (444) / 3 (455) most balanced masks per config.  For g >= 2 places 0/1/2 the
plain Koszul configs (k = 1, one dp) are skipped (agent kstack does them).

## Code (this directory)
- stackkk.py: KK tensor T_pi of an arbitrary dense 3-tensor (wedge tensors W: V^{(x)m} -> L^{m+dp}V (x) L^dp V^*,
  exact float64 mod-p contraction via hwv_fast.execute), isotypic 4-tensor builder (iso4, any factor dims), stacking,
  quotients, choice of quotient dims per flattening.  kkenum.py copied from combined/kk (set partitions, chromatic, vanishes).
- scan.py: component scan; per flattening rank at q first; if not full: ranks at q-1 and q+1.  '*** SEPARATES' =
  rank(q) < rank(q+1).
- verify.py: re-check a flattening with fresh seeds (two rank-q tensors), PRIME env for a second prime.
- ctrl_T.py: KK of T itself (calibration a).  run455.sh: resumable 455 driver.

## Calibration
(a) KK of T itself, 444, k=2 dp<=1 (ctrl444_k2.log): tangency V0:{12}+1; V1:{1},{2}; V2:{1},{2} 64x64 ranks 40/60/64
    at r=5/6/7 -- reproduced (the only separating family at k=2 dp<=1 is V0:{12}+1 with singletons).
(b) Koszul of isotypic, 444 r6|7: d=6 (3111|222|222) V1:{1}+1 (Koszul p=1, true dims 10, matrix 450x100):
    ranks 48/98/100 (r=5/6/7); re-checked seeds 11,12 and P=524269: 40/98/98/100.  With the factor embedded in C^12 (as
    in koszul4 logs) 118/120 = 98 + 2*10 (padding adds 2 copies of the plain flattening).
    d=5 (311|221|221) Koszul p=2, m=8: 692/996/1008 reproduced in scan mode (logs/s444_d5.log).
(c) 444 KK scan d=3 (partial, first component) and d=4 (all 15 components, g=1 only, cap 1000): no 6|7 separator.
    Many flattenings separate 5|6 but saturate at 6 (e.g. ranks 40/64/64, 751/888/888).
    444 d=5 (311|221|221): only the classical Koszul p=2 separates; none of the k=1 multi-shift or k=2 tang1 flattenings.
    444 d=5 g=2 components (221|311|311), (311|311|32), placements gen/0/1/2, cap 1200 (logs/s444_d5.log; the last
    ~20 s of output incl. the final #END were lost): no 6|7 separator.  So for 444 stacking + KK (k<=2 tang1) does not
    separate below the known Koszul-of-isotypic degree 5.

## 455 runs
run455.sh stages: d=5 g>=2, d=6 g>=2, d=7 g>=2, d=5 g=1, d=6 g=1 (cap 1000, tang1, 4 masks), logs/s455_*.log.

## Hits
None so far.

## Restart
    cd separator_search/kk455 && nohup setsid sh run455.sh > logs/run455.out 2>&1 &
(stages resume from their logs via #END lines).
