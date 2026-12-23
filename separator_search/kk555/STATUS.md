# kk555: Kronecker-Koszul flattenings of (stacked) isotypic tensors, 555 rank 9 vs 10

Agent kk555 (2026-12-23). Scope: Kronecker-Koszul (KK, Dolezalek-Michalek arXiv 2602.12762) flattenings, k=2, and
Koszul (k=1) flattenings, applied to the isotypic tensor Y(T) of a component (lam|mu|nu) of T^{(x)d}, stacked over the
full multiplicity space M (dim g) merged into factor s=0,1,2 (or one generic functional 'gen' when g=1), with each plain
factor restricted to m_i random orbit points (= generic quotient).  Exact mod p=524287.

## Code (this directory)
- kkgen.py: KK tensor T_pi(Y) of an ARBITRARY 3-tensor Y (kkeval.py with the rank-one vectors replaced by the standard
  basis: T_pi(Y) = sum prod_t Y[x_t,y_t,z_t] prod_b E_b), stacked isotypic tensor Y4 (g, mA, mB, mC) (koszul.iso_tensor
  per filling), merge of M into a factor.  KK code imported from kk/kkeval.py (project files
  flattening_candidates/opus/kk, env KKDIR).  PRIME env selects the prime.
- kkscan.py: scan driver.  For each component/merge/config/mask: rank at r_mid; if not full, rank at r_hi; if
  r_mid < r_hi, second r_mid sample + r_lo -> '*** SEP'.  Families: tang1 = exactly one 2-block (dp 0..2), singletons
  with total shift <= 1 (default for the scans), tang, tang2, all.  --maxmasks = most balanced masks per config.
- calib_tangency.py: control on T itself.

## Calibration (444, rank 6 vs 7)
- KK tangency on T (V0:{12}+1; V1:{1},{2}; V2:{1},{2}): 40/60/64 at r=5/6/7  (calib_tangency.py)  -- reproduced.
- Koszul of isotypic d=5 (311|221|221), Y (36,8,20), wedge B p=2: 692/996/996/1008 (lo/mid/mid2/hi) -- reproduced
  (logs/calib444_d5_koszul.log).
- Koszul of isotypic d=6 (3111|222|222), Y (10,3,10), wedge B p=1: 12/26/26/30 -- reproduced.
- KK on isotypic tensors (positive control): 444 d=6 (3111|222|222), Y (10,3,10) / (10,4,10) / (10,10,10): many k=2
  tang1 flattenings separate 6|7, e.g. [V0:{1},{2}+1; V1:{1},{2}; V2:{12}] 1350x1000: 192/920/920/1000 (r=5/6/6'/7)
  (logs/ctrl444_d6_*.log).  So KK of an isotypic tensor works where Koszul does.
- 444 d=5: KK does NOT give anything below the Koszul separator: (311|221|221) with ms (10,3,10), (3,10,10), (8,4,8),
  (12,3,12), (6,6,6), (20,3,20), (36,3,20), (36,20,3), (36,4,20): no 6|7 (only classical Koszul p=2 m=8 separates);
  g=2 components (311|311|221), (32|311|311), merges gen/0/1/2, ms 444/366/636/663/555, family tang1: no 6|7.

## Key finding: small-quotient KK flattenings of 555 isotypic tensors are INSENSITIVE
kkprof.py rank profiles (r = 5..10) on 555 d=5 (32|311|311): Y (10,5,5) merge 0 and Y (20,3,20) gen: every k=1 and k=2
tang1 flattening has the SAME rank from r=5 to r=10 (logs/prof555_*.log) -- a rank-5 T (one GL^3 orbit) already gives
a "generic" Y in small quotients.  d=7 (4111|31111|22111), Y (5,15,10): ranks grow r=6 -> 8 and are constant 8,9,10.
Reason: KK of Y(T) is a flattening of T^{(x)2d}; its rank on rank-r T is ~ (flattening rank of Y(T))^2 >> cap unless
the quotients are tiny, and tiny quotients saturate.  The "sensitive to r_lo|r_mid" counter in kkscan (rank at r=8 <
rank at r=9) has been 0 for every 555 component/merge scanned so far.

## 555 scans (r = 8,9,10), family tang1, k=1,2, cap 3000, 4 balanced masks
- d=5 g=2 (32|311|311), (311|311|221), merges 0/1/2, ms 555, 388, 838 (logs/s555_d5_*): 0 SEP, 0 sensitive.
- small-factor components (2nd smallest dim <= 45, smallest >= 4; largest factor -> 4 points, others min(dim,24)),
  merges gen + 0/1/2 when g>=2: d=5 (4 comps), d=6 (16), d=7 (54), d=8 (121, one skipped: no nonzero filling found
  for (32111|32111|22211)) all DONE: 0 SEP and 0 flattenings sensitive even to 8|9 (logs/s555small_d{5,6,7,8}_auto4_24.log).
  d=9 (61 comps, incl. g up to 15) DONE: 0 SEP, 0 sensitive (logs/s555small_d9_auto4_24.log).  Quotient variant (largest factor -> 5 points, others <= 16): d=5, 6, 7 DONE, d=8 102 of ~292 lines (logs/s555small_*_auto5_16.log):
  0 SEP; only sensitive components: (6|21111|21111), (51|21111|21111) (see near-miss below).

## Side study: level-1 commutator covariant (METHODS sec. 7), C(T) = ([X_i,X_j]) in L^2 L (x) M (x) M', X_i = T_i T_0^-1
sigma_9 maps into R_4 = sigma_4 of {Alt_L(u (x) v)} (codim 6).  Generalised KK flattenings (gkk.py: blocks may wedge
both L slots and several copies; level1g.py on C(T), level1r.py on random points of R_1..R_5 and C(T) at r=9,10):
- the Lambda^2-Koszul map L (x) M^* -> Lambda^3 L (x) M' (20x20, block {0.1,1.1}+1) has rank exactly 6k on R_k
  (6/12/18/20/20) -- would separate if its size were > 24, but it is capped at 20 (C(T): 12/18/20/20 at r=7/8/9/10).
- all k=1 configs (438 flattenings, dp<=2/3) and k=2 configs with L-blocks of size >= 3 (partial): saturate by R2-R3 /
  r=8 or 9; 0 SEP (logs/level1g_*.log, level1r_*.log, level1kk_L2_k2.log).
  Open idea: a Lambda^2-type flattening with rank c*k on R_k and generic rank > 4c would be a separator.

## Only sensitive case found (near-miss, classical barrier)
d=6 (6|21111|21111) (and (51|21111|21111)), g=1, S_{21111}C^5 = C^5 (x) det: Y(T) in S^6A (x) C^5 (x) C^5 behaves like a
5x5x m tensor.  Profiles r=7/8/9/10 (kkprof, logs/prof_6_21111_m6.log, m8): Koszul V1:{1}+2 42/48/50/50,
KK [V0:{12}+1; V1:{1},{2}; V2:{1},{2}+1] 750x1000: 524/605/625/625, [V0:{1},{2}; V1:{12}+1; V2:{1},{2}+1] 399/480/500/500.
Separates 8|9 but every flattening is capped by the 5-dim B, C factors (625 = 25^2) exactly at r=9 -- the same barrier
as the Koszul flattenings of T itself.  Cannot be enlarged (B, C are fixed 5-dim).

## Summary (2026-12-23 19:20 UTC)
No separator.  KK (k=2 tang1) and Koszul (k=1) flattenings of (stacked) isotypic tensors, restricted to quotients small
enough for exact ranks (sides <= 3000), are insensitive for 555: in ~460 component/merge/quotient scans at d=5..9 not a
single flattening even separates 8|9, except the (6|21111|21111)-type tensors whose B, C factors are only 5-dim and which
hit the classical 9|10 barrier.  On 444 the KK-of-isotypic flattenings reproduce the Koszul separators at d=6 but never
beat Koszul in degree (nothing at d=5 with small quotients).  Reason: the KK flattening of Y(T) is a flattening of
T^{(x)2d}; its rank on rank-r T is roughly the square of a flattening rank of Y(T), so detection needs sides far beyond
the cap, and small quotients make Y(T) look generic already at r=5..8.
Level-1 commutator side study: the Lambda^2-Koszul map of C(T) has rank exactly 6k on R_k but is a 20x20 matrix (needs
> 24); no larger linear or quadratic analogue found among generalised KK flattenings.

## Restart
    cd separator_search/kk555 && nohup setsid timeout 7100 ./run_555s.sh > /dev/null 2>&1 &
(resumes from live/*.log; remaining: d=8 auto 5,16).  Single profiles: python3 kkprof.py 5 6 "6|21111|21111" 7,8,9,10 --ms 6,5,5 --merge gen
Logs written by running jobs go to live/ (gitignored: a git pull --rebase replaces tracked files under running processes);
copy to logs/ before committing.
