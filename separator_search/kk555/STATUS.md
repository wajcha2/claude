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
