# specialU: special (non-generic) functionals / subspaces of the multiplicity space

Agent prompt: separator_search/prompts/specialU.md.  Code: `spline.py` (+ `sflib.py` = sweep_fast's evaluator,
`run.sh` resumable 4-worker driver, `summarize.py`, `push.sh`).  Logs: `logs/<tag>_w<worker>_<run>.log` (one line
per component and direction) and `logs/<tag>.jsonl` (full records: every line, every drop point, ranks).

## Scope and what was already done elsewhere (not repeated)
- 555 rank 9|10, special U at d = 5, 6, 7, 8 (all g >= 2 components, all directions; line, flag, pflag, Grassmannian
  pencils) was done by the earlier special agent (branch claude/trusting-bohr-hdnmbv,
  isotypic_flattenings/special/RESULTS.md): no separation.  So 555 d <= 8 is NOT rerun here.
- 455 = C^4 (x) C^5 (x) C^5, rank 8|9: special U had never been tried (specialscan.py is cubic-only).  This is the
  main scope: d = 5, 6, 7, 8, all components with g >= 2, all distinct directions.

## Method (spline.py)
For a component lam (g >= 2) and direction t: g fillings with independent functionals, flattening matrices of three
rank-8 tensors Ta, Tb, Tc and one rank-9 tensor Th (= general tensor of 455).  On random lines a + t b of P(M^*):
det(R F_T(a + t b) S) (random rho x N1 / K x rho projections, rho = generic rank) via det(B') charpoly(-B'^-1 A')
in python-flint; gcd over Ta, Tb = tensor-independent drop points; each irreducible factor (degree <= 3) is tested
over F_{p^e} on Ta, Tb, Tc, Th.  rank(Ta)=rank(Tb)=rank(Tc) < rank(Th) would be a separating special 1-dim U.
When drop points exist: U = <drop point, generic>, spans of equal-signature drop points (g+1 lines for g >= 3;
finds the linear drop components) as H- and V-stacks, compared with generic U of the same dimension.
Exact mod p = 524287.

Calibration (logs/control_444_d8.log): C^4 d=8 ((6,2),(3,2,2,1),(3,2,2,1)) dir 1, rank 6|7: drop polynomial degree
146 (= pencil.py), rational drop points 220/220/220 vs 225 (separates; generic 225/225) and 84/84/84/84; the
220-locus is a hyperplane (span dim 3), U = that hyperplane: H 285/290, V 220/225 -- all as in the earlier work.

## Results (455, rank 8 vs 9)
| d | components g>=2 | directions | done | with tensor-independent drop points | separating |
|---|---|---|---|---|---|
| 5 | 2 | 6 | 6 | 0 | 0 |
| 6 | 52 | 140 | 140 | 7 | 0 |
| 7 | 269 | 762 | 762 | 53 | 0 |
| 8 | 887 | 2535 | 2535 | 136 | 0 |

Every tensor-independent drop point found (also over 555 d=9/10 below; 0 extension-field points of degree 2-3 occurred) lowers the rank-8 and the rank-9 tensor by the same amount
(e.g. d=7 ((3,3,1),(4,2,1),(3,1,1,1,1)) dir 2: generic 610, drop points 430/430/430/430 and 200/200/200/200).
Since rank-9 tensors are general in 455, these are loci where the functional degenerates on every tensor.

## Restart
`cd separator_search/specialU; pip install numpy sympy opt_einsum python-flint; rm -rf claims_<tag>;`
`NOGENHV=1 STACKGB=1.0 ./run.sh 4,5,5 <d> 8 s455_d<d> 4` (resumes from logs/s455_d<d>_w*.log).
Single component: `OPENBLAS_NUM_THREADS=1 DIRS=1 python3 spline.py 4 8 6 "((6,2),(3,2,2,1),(3,2,2,1))"`.

## 555 rank 9|10 beyond the earlier special agent (promising lists, g >= 2)
| d | components | directions | done | drop points | separating |
|---|---|---|---|---|---|
| 9 | 20 (only555_d9.txt) | 51 | 51 | 20 | 0 |
| 10 | 26 (only555_d10.txt) | 70 | 55 (largest 15 dir-1 cases left, n1 ~ 4000) | 17 | 0 |

## Notes
- Every drop point in every log (455 d=5..8, 555 d=9, 10) has IDENTICAL rank on all four test tensors (two/three rank-r
  and one rank-(r+1)): the drop loci on lines are loci where the functional degenerates on every tensor (rank r+1 is the generic
  rank in both formats: 9 for 455, 10 for 555).  So the codim-1 part of the
  special locus of P(M^*) never sees sigma_r here.
- Small special U (<v, generic>, spans of drop points, H and V) were tested in the first 1149 d=8 directions and
  all d<=7 (STACKGB=1); none separates.  The remaining d=8 directions (and 555) ran single-functional only (STACKGB=0)
  for speed, since all drop points were uniform anyway.
- Not covered: codim >= 2 special loci for g >= 3 (plane resultants), Grassmannian pencils of 2-dim U.

## Final (2026-12-23 ~20:15 UTC, ~12 h)
No separator.  455 r8|9: d=5..8 complete, all g>=2 components and distinct directions (3443 directions; 196 with
tensor-independent drop points, every one equal on rank 8 and rank 9).  555 r9|10: d=9 promising g>=2 list complete
(51), d=10 list 55/70.  Remaining: 555 d=10 last 15 directions -- restart with
`rm -rf claims_s555_d10; ONLY=only555_d10.txt NOGENHV=1 STACKGB=0 ./run.sh 5 10 9 s555_d10 4` (resumes from logs).
