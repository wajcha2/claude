# Isotypic flattenings on C^4 ⊗ C^5 ⊗ C^5: rank 8 vs rank 9 — final report (degrees 2–10)

Agent `d10`, 2027-01-01 05:00 UTC. Shared branch `claude/wonderful-fermat-1v76ux`, mirror `claude/tender-hopper-mcnmta`.

> **Status (2027-01-01 04:40 UTC): complete.** The job queue `t455_jobs.txt` is finished. gN and HN are checked for
> every component of every degree 2–10 (7244 of 7244 at d = 10), and VN for every component of degree ≤ 8. After the
> first version of this report (2026-10-23) the user allowed raising the cost caps. Four further d = 10 passes
> (`c3e7`, `c1.25e8`, `c3e8`, `crest`) then covered the 4162 components that had been left unchecked.

## Question and result

Is there an isotypic flattening of a component S_λ1(C^4) ⊗ S_λ2(C^5) ⊗ S_λ3(C^5) of S^d(C^4 ⊗ C^5 ⊗ C^5) whose rank on a
generic tensor of rank 8 is smaller than on a generic tensor of rank 9 (i.e. a degree-d equation separating σ_8 from σ_9)?

**No separator was found in any component of degree 2–10.** Every flattening tested has the same rank on the rank-8 and the
rank-9 tensor. No `*** SEPARATES` line occurs in any log, so there are no hits to verify.

## Method

* `sweep_fast.py 4,5,5 d 8,9 5 …`: random rank-8 and rank-9 tensors (seed 5), exact arithmetic mod p = 524287.
* For every isotypic component λ = (λ1, λ2, λ3) of multiplicity g and every direction N (source S^{λN}(C^{nN})^*):
  * **gN**: flattening of a generic element of the multiplicity space (g independent fillings, random combination);
  * **HN** (g ≥ 2): the stack of all g flattenings (full multiplicity space), compressed by a random matrix;
  * **VN** (g ≥ 2, V-stack passes only): the vertical stack U ⊗ S^{λN}V^* → S^{λi}V ⊗ S^{λj}V.
* Evaluation at random points with ROWCAP (samples capped by the rank bounds); `span` = number of independent fillings found.
* Workers claim components cheapest first; logs `hwv455_d<d>[_<job>]_w<k>.log` (gN/HN, "noV") and `hwv455V_d<d>*.log` (VN).

## Coverage per degree

| d | components | gN, HN checked | VN checked | core-h (gN/HN) | core-h (VN) |
|---|---|---|---|---|---|
| 2 | 3 | 3 | 3 | 0.0 | 0.0 |
| 3 | 8 | 8 | 8 | 0.0 | 0.0 |
| 4 | 28 | 28 | 28 | 0.0 | 0.0 |
| 5 | 82 | 82 | 82 | 0.0 | 0.0 |
| 6 | 250 | 250 | 250 | 0.2 | 0.3 |
| 7 | 639 | 639 | 639 | 2.5 | 5.8 |
| 8 | 1578 | 1578 | 1578 | 36.3 | 186.7 |
| 9 | 3339 | 3339 | — (skipped, user decision) | 565.9 | — |
| 10 | 7244 | **7244** | — (not planned) | 5170.7 | — |

Total compute over finished components: about 5776 core-h for gN/HN (605 for d ≤ 9, 5171 for d = 10) and 193 core-h
for VN, roughly **5968 core-h**. Not counted: work redone after restarts and aborted runs. The capped d = 10 passes
(2026-10-23 to 2027-01-01) needed some 50 runner relaunches (machine reboots, container restarts, code updates). Each
resumed from the in-direction checkpoints and lost at most one contraction per in-flight component. Three moves to a fresh container (2026-11-07,
11-23, 12-23) lost the checkpoint files, so in-flight components resumed from the last pushed `#partial` line (up to
~17 h of redone work per component). Idle periods of the session (no compute) add wall time but no core-h.

### Degree 10 in detail

| job | selection | components | core-h | largest single component |
|---|---|---|---|---|
| d10_max3000_adj | adjoint-type C^5 factor (3,2,2,2,1), all factor dims ≤ 3000 | 406 | 63.1 | 3.0 h |
| d10_max400 | all factor dims ≤ 400 | 666 | 19.6 | 0.2 h |
| d10_max1000 | all factor dims ≤ 1000 | 782 | 64.7 | 0.7 h |
| d10_adj | remaining adjoint-type components (dims up to 4725) | 68 | 48.0 | 10.0 h |
| d10_c1e7 | ROWCAP cost ≤ 1e7 among the rest | 1160 | 85.4 | 1.0 h |
| d10_c3e7 | 1e7 < cost ≤ 3e7 (2026-10-23 – 11-02) | 1614 | 369.8 | 2.2 h |
| d10_c1.25e8 | 3e7 < cost ≤ 1.25e8 (2026-11-02 – 11-27) | 1833 | 1554.0 | 9.4 h |
| d10_c3e8 | 1.25e8 < cost ≤ 3e8 (2026-11-27 – 12-15) | 534 | 1629.6 | 11.2 h |
| d10_crest | cost > 3e8, the rest (2026-12-15 – 2027-01-01) | 181 | 1336.6 | 35.6 h |
| **total** | | **7244 of 7244** | **5170.7** | |

ROWCAP cost proxy: g·Σ_N (min(nN, g·n_other)+8)(min(nN, n_other)+8). The four cost tiers were queued cheapest first, with
no overlap and no gap. The earlier fit (secs ≈ 1.5e-6 · cost^1.22) overestimated them: it predicted ~490, ~2440, ~2670 and
~2770 core-h, against 370, 1554, 1630 and 1337 measured (the code got faster along the way, see below).

### Not checked

* **VN at d = 9 and d = 10** (VN is checked through d = 8; d = 9 was skipped by user decision, d = 10 was not planned).
* **Degrees ≥ 11.**

Nothing is left unchecked for gN and HN in degrees 2–10.

## Remarks

* **span < g** (fewer independent fillings than the multiplicity) occurred in 5 components, all at d = 10:
  ((6,4),(6,1,1,1,1),(6,1,1,1,1)), ((7,3),(7,1,1,1),(7,1,1,1)) and ((6,3,1),(7,1,1,1),(6,1,1,1,1)) (g = 2, `max1000`),
  ((6,3,1),(6,2,1,1),(6,1,1,1,1)) (g = 7) and ((7,2,1),(8,1,1),(7,1,1,1)) (g = 2) (`c3e7`). All five are harmless. In
  every direction with span < g, gN already has rank equal to the source dimension on both tensors, so the full stack
  has that rank as well (checked automatically by `t455_spancheck.py`).
* **Hardest component:** ((4,3,2,1),(6,3,1),(4,3,2,1)), g = 54, dims (64, 4725, 1024), cost 1.27e9 (the only component
  above 1e9). It took 35.6 h on one core, almost all of it in direction 2 (108 contractions of up to 8·10^12 flops). All ranks
  are full: H1 = g1 = 64/64, H2 = g2 = 4725/4725, H3 = g3 = 1024/1024, span 54 in every direction.

## Method changes made during this sweep (`[method]` commits, results unchanged)

| change | effect | verification |
|---|---|---|
| per-direction checkpoints (`#partial` lines) | a restart resumes at the next direction | identical results resuming after either direction |
| VONLY / VLOCK_GB | V-stack memory ~4S → ~2S; large V ranks serialised | d = 4, 5 V reruns identical |
| noV streaming of the g flattenings | peak memory ~2g·N1·K → ~7·N1·K doubles | d = 5 (82 comps) and d = 7, 8 (24 comps, g = 3..10) identical |
| optional in-direction checkpoints (CKPT_SECS) | a restart loses at most one contraction | 76 runs killed at random, all lines identical |
| adopted c9c1f7d: `minors_of_points` on C(n, l) row subsets only | ~14% faster on components with 5-row C^5 factors | bit-identical output; two components rerun identical |
| adopted 6590942: faster pairwise contraction, in-place modrank panels, LOWMEM row-chunked noV streaming | ~14% less CPU on c3e7 components | 3 components side by side and d = 5 (82 comps) identical; 22 random kills with checkpoint resumes identical |
| `isoflat.MODRANK_BLOCK` 64 → 32 (user request) | faster rank steps on large matrices (4733 × 4741: 34 → 27 s) | ranks identical for 256/64/32 and equal to `modrank_ref`; d = 5 rerun identical |
| fresh-container restores (python 3.11, numpy 2.4.6 / OpenBLAS 0.3.31) | none | d = 4 rerun identical on all 28 components |

## Reproduction

Logs: `hwv455_d*.log` (gN/HN) and `hwv455V_d*.log` (VN). Job queue: `t455_jobs.txt`. ONLY lists: `only455_adj.txt`,
`only455_c1e7.txt`, `only455_c3e7.txt`, `only455_c1.25e8.txt`, `only455_c3e8.txt`, `only455_crest.txt`. Status and per-component tables: `agents/d10.md` (regenerated by `t455_report.py`). Restart
instructions are in the "Restart" section of `agents/d10.md`.
