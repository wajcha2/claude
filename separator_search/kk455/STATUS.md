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

## 455 runs (logs/s455_*.log, summary logs/SUMMARY.txt via summ.py)
Columns of a scan line: component | placement | config | quotient dims m | mask | sides | ranks [r=7, r=8, r=9(, gen=rank of
a random tensor of the same shape when rank(8) = rank(9) < side)]; '-' = not computed (rank(8) already full),
'.' = r=7 skipped (side > 300 and no hit).
- d=5 g>=2 (4 components, placements 0/1/2, cap 1000, 3 masks; plain Koszul skipped = kstack): 1800 flattenings, no hit;
  only 12 have full rank at r=8, all others have rank(8) = rank(9) (deficiency independent of the rank).
- d=6 "small" g=1 (concise dims product <= 2e4): 5 of 22 components (logs/s455_d6small_1.log), no hit.  The
  components ((6)|(21111)|(21111)), ((5,1)|..) have a 4x5x5 concise Y and reproduce the KK profile of T itself
  (e.g. 90/94/94, 360/376/376), so they carry nothing new; stage dropped in favour of:
- "mid" components (all concise dims >= 8, product <= 3e4; d=7: 28, d=8: 64, d=6: 4), all placements: running.
  So far every deficient flattening has rank(Y(T_8)) = rank(Y(T_9)) = rank(random tensor of the same shape):
  the KK flattenings (k=1 multi-shift, k=2 tang1, sides <= 1000-1500) do not see rank 8 at all in these components.

Size matters (calibration): 444 d=5 (311|221|221) Koszul p=2 on B separates at m=8 (1120x1008: 692/996/1008) but NOT
at m=7 (756x700: 510/700/700) or m=6 (354/400/400).  So cap 1000 can be blind; from 13:00 the driver run455b.sh scans
the mid components with k=1 configs only (26 multi-shift configs), the 2 most balanced masks, sides <= 2500.

Insight from 444 (logs/cal444_d6_k1.log): for (3111|222|222) d=6 not only plain Koszul but also the k=1 multi-shift
flattenings separate 6|7, with larger gaps: V1:{1}+1; V2:{1}+1 (945x700) 259/585/655, V0:{1}+1; V1:{1}+1; V2:{1}+1
548/866/888, V0:{1}+1; V2:{1}+2 270/439/450, Koszul p=2 139/334/360 (vs p=1 40/98/100).

## Results so far (455)
- d=7 mid (28 components, all placements, cap 1000, k=1 + tang1): ~6000 flattenings, no hit, and no flattening where
  Y(T_8), Y(T_9) differ from a random tensor of the same shape.
- d=8 mid, k=1 multi-shift, cap 2500, 2 masks (run455b): 41 of 64 components done by 19:10 UTC (~3200 flattenings), no hit.
  Near-miss family: (8|22211|22211), (7,1|22211|22211), (5,3|22211|22211) (Y concise 20x10x10).  Here Y(T) is special:
  e.g. Koszul V2:{1}+2 (1200x900) ranks 360/705/800/800/800 at r=5..9 vs 900 for a random tensor, double Koszul
  V1:{1}+1; V2:{1}+1 (2025x2000) 765/1415/1575/1575 at r=5,6,7,8(,9), random 1810.  These SEPARATE 455 rank 6|7 but
  saturate at r=7: the whole image of T -> Y(T) is 'rank-7-like' for these flattenings, so 8|9 cannot be seen there
  (smaller quotients m=9,8 behave the same: 630/630, 480/480).  (tgt.py reproduces: see command below.)
      python3 tgt.py 4,5,5 '((8,),(2,2,2,1,1),(2,2,2,1,1))' gen '((0,(0,),0),(1,(0,),0),(2,(0,),2))' '20,10,10' 0110 5,6,7,8,9
- Second family of the same kind: (5,1,1,1|2222|41111) d=8, Koszul V2:{1}+2 m=(25,15,11) (2475x1375): ranks
  825/1210/1210/1210 at r=6..9, random 1375 -> separates 455 rank 6|7, saturated from r=7 (seed 3, tgt.py).
- Mask selection fix (15:10): masks where a shifted block has its Lambda^{m+dp} and Lambda^dp* on the same side give trivial
  ranks; scan.py --oppose 1 (default now) drops them.

## Hits
None (final, 2026-12-23 19:15 UTC, ~11 h).

## Final summary
- Scope covered: 444 calibration (KK of T; Koszul / multi-shift Koszul of isotypic d=5,6; KK scans d=4 all, d=5 the g=2
  and the known component); 455 r8|9: d=5 g>=2 (all placements, k=1 + tang1, cap 1000), d=6 5 small g=1 components,
  d=7 all 28 "mid" components (concise dims >= 8, product <= 3e4, all placements, cap 1000), d=8 41/64 mid components
  (k=1 multi-shift configs, cap 2500).  ~12000 455 flattenings, no 8|9 separator.
- In almost all 455 flattenings Y(T_8), Y(T_9) and a random tensor of the same shape have the same rank.  The exceptions
  (Y special) are components (8|22211|22211), (7,1|..), (5,3|..), (5,1,1,1|2222|41111) at d=8, where the Koszul and
  double-Koszul flattenings separate 455 rank 6|7 but saturate from r=7 on (image of T -> Y(T) is rank-7-like).
- Remaining: d=8 mid components 42-64 (restart run455b.sh; stages d7midK/d6midK queued after it), larger caps for the
  Y-special components with stacking/other shifts, d=9 components (none have small concise dims).

## Restart
    cd separator_search/kk455 && nohup setsid sh run455b.sh > /home/user/kk455_runs/logs/run455b.out 2>&1 &
(logs are written to /home/user/kk455_runs/logs and copied here by sync_push.sh; never write running logs into the git
tree: a `git pull --rebase` replaces the file and the output goes to a deleted inode.)
(stages resume from their logs via #END lines).
