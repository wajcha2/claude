# c455d12: combined deficient isotypic flattenings, 455 (C^4 x C^5 x C^5), rank 8 vs 9, degree d = 12

Wave 5 worker (prompt ../prompts/c455d12.md). Started 2026-12-27 08:13 UTC. Input: the w455d12 sweep logs
(separator_search/w455d12/logs/{noV,V}_results.log on branch claude/project-thread-93ywct, seed 5, p = 524287).

## Method
* `groups.py` / `mkjobs.py` read the sweep logs and take every flattening with rank(r=9) below its bound
  (g: min(n1, n23), H: min(n1, g n23), V: min(g n1, n23)): 308 deficient lines, all with r8 = r9.
* Groups: family B = same direction t, same target (the two other partitions), >= 2 distinct sources (44 groups);
  family A = same direction, same source, >= 2 targets (13 groups). `groups.txt` lists members and ranks.
* Jobs (`jobs.txt`, 95, cheapest first): every B group with aux 1 (levels 1 and g on the source side = gN / V-stacks,
  all subsets with all level mixtures for <= 6 members) and, if a member is H-deficient, also aux = max g of those
  members (family D: shared Y = C^aux on the target side, combines H-stacks); every A group with aux 1 (levels 1, g on
  the target side = H-stacks), members restricted to the deficient targets (`--a-targets`, new in comb12.py).
* Code: `comb12.py` = combined/comb_search.py of branch claude/project-thread-xi7m9v (low-memory combflat.py) plus
  `--ncap` (source sample points capped at the rank bound aux * n23 of the group: 10-30x faster at d = 12, exactness
  still checked by Context.exact), dot notation for parts >= 10 in --only-mn, and `--a-targets`.
  Same tensors as sweep_fast for seed 5, ranks 8,9 (singles reproduce the sweep ranks).

## Calibration (comb12 / comb_search, seed 5, p = 524287)
* 444 d=6 family B target (321|222), sources {51, 42, 411}: 196/316/320 at r = 5/6/7 (logs/calib444.log).
* 445 d=8 dir 2 target (332|3221), source 62: 663/675 (logs/calib445.log).

## Results so far
See summary.txt (one line per lattice: largest single dim, dim of the whole sum, max drop r8 -> r9).
No separation. In most lattices the sum of the deficient blocks has the dimension of the LARGEST single block (row spaces
nested in one common target subspace, the same at r = 8 and r = 9); in a few (e.g. B 5511|33321: singles 2135, 1960 -> sum 4095;
B 543|33222 1750 -> 2100; A 11.1 dir 1 1320 -> 1695) the sum grows, but equally at r = 8 and 9.

## Run / restart
```
pip install numpy sympy opt_einsum
git worktree add ../xi origin/claude/project-thread-xi7m9v  # comb12.py expects /home/user/xi/isotypic_flattenings
mkdir -p /home/user/c12 && cp comb12.py mkjobs.py worker.sh summ12.py jobs.txt /home/user/c12/ && cp logs/[AB]_*.log /home/user/c12/logs/
cd /home/user/c12 && rm -rf /home/user/run/claims && for i in 1 2 3 4; do setsid nohup ./worker.sh jobs.txt >/dev/null 2>&1 & done
```
(a worker skips jobs whose log has the final 'FOUND (printed' line.)
