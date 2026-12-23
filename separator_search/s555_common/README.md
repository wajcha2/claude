# 555 d=9 shared lists (pushed by s555a, 2026-12-23)
sweep_fast's worker scheme claims components dynamically through CLAIMDIR, which two containers cannot share, so the
8 slices are fixed files instead (built by `PYTHONPATH=. python3 ../separator_search/s555_common/make_lists.py` in
isotypic_flattenings/; deterministic).
- 1598 components with g>0. Already complete and excluded: 147 with gN/HN/VN in hwv5_d9_V_done.log (not in prom5_d9),
  49 of prom5_d9.txt with gN/HN (29 have g=1, 8 also have VN in hwv5_d9_V_done.log).
- `only_d9_new.txt` (1402): need gN+HN+VN, run without noV. Max Weyl dim <=400: 91, <=1000: 279, <=3000: 1032, none larger.
- `only_d9_promV.txt` (12): prom5_d9 components with g>=2 lacking VN: run with VONLY=1.
- Slices `only_d9_{new,promV}_k<k>.txt`, k = position mod 8 in the order (max Weyl dim, g*sum dims, index); `comps_d9.tsv`
  lists pos, k, list, g, dims, lam. **s555a: k = 0,2,4,6. s555b: k = 1,3,5,7.**
- Command (one per core, from isotypic_flattenings/):
  `OPENBLAS_NUM_THREADS=1 ONLY=../separator_search/s555_common/only_d9_new_k<k>.txt CLAIMDIR=<own dir> MAXDIM=<400|1000|3000> RESUME=<own logs> python3 sweep_fast.py 5 9 9,10 5 <k> 8`

2026-12-23 11:35Z (s555a): `separator_search/s555a/sweep_fast_sat.py` = sweep_fast.py + `SAT=1`: when gN, HN and VN of the
rank-9 tensor all reach their a-priori bounds in a direction, the rank-10 flattenings are skipped (marked `sN:1/1`); up to 2x
faster on the big components, identical ranks otherwise (444 d=8 hit still 304/309). Run with `PYTHONPATH=<isotypic_flattenings>`.
