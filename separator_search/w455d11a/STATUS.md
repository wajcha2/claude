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

## FINAL (2026-12-27 07:17 UTC, end of the 12 h window; workers stopped)
**No separator.** Every computed flattening has the same rank on the random rank-8 and rank-9 tensor (summ.py: rank
differences NONE; no near-miss either, since r=8 and r=9 ranks are equal in all 233 components, deficient or not).

| list (even half) | pass | components | complete | left |
|---|---|---|---|---|
| tier 1, 2-row sources (241) | gN + HN (noV), MAXFLOPS up to 1e12 | 241 | 141 | 100 (one flattening needs 1.0e12 .. 1.1e13 flops, median 1.7e12) |
| tier 1, g >= 2 | VN (ONLYV, VSAT), stage 1e11 done, stage 1e12 partly | 189 | 74 | 115 |
| tier 2, 3-row sources (1046) | gN + HN, only cost <= 1e7 and MAXFLOPS 1e11 | 183 | 92 | 91 above the flop cap, 863 above the cost cap (not started) |

Sum of component times 26 core-hours (the rest of the window went into path searches of components above the caps and
into unfinished large components: the last ones have 5700-6600 dimensional sources and take 1-2 h each).
226 flattenings in a promising direction are deficient at r=9 (rank below the source/target bound); closest to full:
((4,3,3,1),(7,4),(3,3,3,2)) H2 5745/5745 (bound 5775), ((8,2,1),(5,2,2,2),(3,2,2,2,2)) H1 914/914 (924),
((5,2,2,2),(8,3),(3,3,3,1,1)) g2 980/980 (1000). All flat between r=8 and r=9.

What remains: the 100 tier-1 components above 1e12 flops (queue jobs_b.txt: t1_V_f1e12 unfinished, then t1_noV_f1e13,
t1_V_f1e13, then tier 2 at higher caps). Estimated 1-3 h per component per core for the noV pass, i.e. roughly 2-3 days on 4 cores.

Restart (resumes from the logs, which are in logs/ here; copy them to /home/user/run/logs on a new container):
`JOBS=$PWD/separator_search/w455d11a/jobs_b.txt setsid nohup bash separator_search/w455d11a/runner.sh > /home/user/run/runner.out 2>&1 &`
