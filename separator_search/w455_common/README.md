# Shared lists for wave 4 (455 singles/stacks at d=11): w455d11a = even positions, w455d11b = odd positions

Made by w455d11b, 2026-12-24 19:00Z, with `PYTHONPATH=isotypic_flattenings python3 make_prom455.py 11 2` (and `11 3`).
* `prom455_d11.txt` (292 components): g > 0 and, in some direction, source with <= 2 rows, targets with >= 3 rows on C^4 and
  >= 4 rows on C^5, 2 dim(source) >= dim(target)  (make_prom5.py criteria in all three directions).
* `prom455_d11_rows3only.txt` (710 more): the same with 3-row sources. Second priority ("if cheap").

Split: `ONLY=<list> SLICE=k/2` in sweep_fast.py takes positions = k mod 2 of the cost-sorted list (sort key (cost proxy, index),
deterministic): **w455d11a SLICE=0/2, w455d11b SLICE=1/2**, for both lists.

**No deficiency filter is applied to the lists, on purpose.** The non-deficiency screen (generic rank = full source or target
dimension) would throw away the known 444 calibration hit: d=8 ((6,2),(3,2,2,1),(3,2,2,1)) H1 = 304/309 at r = 6/7 with bound
min(n1, g n23) = 360, i.e. the H-stack is DEFICIENT at the generic rank 7 and still separates 6|7. (The 445 hit 663/675 and the
444 d=9 hit 396/400 are target-capped.) The sweep computes both ranks anyway, so deficiency can be read off the logs afterwards.

Command (calibrations 444 d=8 H 304/309, 444 d=9 g 396/400, 445 d=8 g3 663/675 reproduced with these options):
`MEMCAP=67108864 ONLY=prom455_d11.txt SLICE=1/2 CLAIMDIR=<dir> MAXFLOPS=<stage> MAXTRYMULT=20 POOLMULT=5 RESUME=<logs> python3 -u sweep_fast.py 4,5,5 11 8,9 5 <k> 4 noV`
