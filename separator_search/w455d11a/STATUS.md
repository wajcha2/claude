# w455d11a: 455 (C^4 x C^5 x C^5, rank 8 vs 9) single / stacked isotypic flattenings at d = 11, even half

Started 2026-12-24 18:40 UTC. Scope: even positions of the cost-ordered promising lists in ../w455_common
(make_prom455.py: g > 0; in some direction the source has <= 2 rows (tier 1, 481 components) or 3 rows (tier 2, 2092),
targets with >= 3 rows on C^4 and >= 4 rows on C^5, g dim(source) >= dim(target)/2). Mine: 241 of tier 1, 1046 of tier 2.
The non-deficiency screen is folded into the sweep (the r = 9 rank is in every result line).

Calibration (this container, same code and options): `sweep_fast.py 4 8 6,7 5 0 1 noV` on ((6,2),(3,2,2,1),(3,2,2,1)):
H1:304/309 SEPARATES; `sweep_fast.py 4,4,5 8 7,8 5 0 1` on ((3,3,2),(3,2,2,1),(6,2)): V3:663/675 g3:663/675 SEPARATES.

Tool: `sweep_fast.py 4,5,5 11 8,9 5 k 4 [noV]`, seed 5, p = 524287, MEMCAP=2^26, MAXTRYMULT=20, POOLMULT=5,
V pass with ONLYV=1 VSAT=1; MAXFLOPS stages 1e11, 1e12, 1e13 (queue in jobs.txt, cheapest first).

Restart (resumes from the logs; copy logs/*.log back to /home/user/run/logs first if the container was rebuilt):
`setsid nohup bash separator_search/w455d11a/runner.sh > /home/user/run/runner.out 2>&1 &`; status `st.sh`; push `sync.sh`.

## Progress
(see the end of this file; updated at each push)
- 2026-12-24 20:01 UTC: the session stopped (turn failure); workers died. State then: t1 noV stage 1e11 76 checked / 165
  above the cap, t1 V stage 1e11 46 checked, t1 noV stage 3e11 8 checked. No separator.
- 2026-12-26 21:05 UTC: relaunched from the logs (runner2.out).
