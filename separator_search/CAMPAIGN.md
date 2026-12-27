# Campaign: separator for 455 (sigma_8, rank 8 vs 9) or 555 (sigma_9, rank 9 vs 10) with isotypic / stacked isotypic flattenings

Started 2026-12-23 by thread "Find separator for 455 or 555". Goal set by the user: find a separator, do not quit, do not
repeat computations already done. NO low-degree equation (HIL) sweeps: they are done and the user rules them out.
Separator = flattening built from isotypic components of T^{(x)d} (single, stacked over the multiplicity space, combined
across components, or Koszul / Kronecker(-Koszul) flattenings of such stacked isotypic tensors) whose rank on a random
rank-r tensor is lower than on a random rank-(r+1) tensor, verified with 2 more seeds and a second prime.

## Already done (do NOT repeat) -- details: isotypic_flattenings/agents/d10.md, d13.md, d7d8.md, PROGRESS.md (this branch)
- 455 singles (sweep_fast.py, gN = generic functional, HN = full multiplicity stack, 3 directions): d=2..9 complete,
  d=10 7181/7244 (outside d10 agent is running the rest, job "crest" -- don't touch d=10 singles).
- 455 V-stacks (VN, U on the source side): d=2..8 complete. d>=9 NOT done.
- 555 singles: d=8 all 729 (gN/HN; V-stacks run by d7d8 agent, check hwv5*V* logs), d=9 only the 49-component promising list
  (prom5_d9.txt), d=10..12 promising lists partial, d=13/14 promising lists partial (outside d13 agent RUNNING d=10, 13, 14 --
  don't touch those).
- Koszul flattenings of the (1-dim functional) isotypic tensor: 555 d=4..8 (koszul5_d*_done.log), 444 d<=7.
  koszul_stack.py (Koszul of stacked isotypic tensors) was only queued for C^5 d=5..7 -- check logs (kstack5_*) before running.
- Combined flattenings (several components stacked, families A/B/D/E, combined/ on branch claude/project-thread-xi7m9v):
  455/555 d=5..10 family B up to lattice size 13000, many D/E/A partial; 555 d=11/12 small-target singles. No hit.
- Koszul-of-isotypic (kz_scan, thin m=3..6), Kronecker-Koszul k=2 on T itself (kk/, ~1200 flattenings for 455): no hit.
- 3-row sources C^5 d=9-11 generic-rank screen (separator_search/screen3row on the project files): partial, no hit.
- HIL equation sweeps 455 D<=11, 555 D<=11: no equations (ruled out by the user anyway).
Known separators for calibration: 444 r6|7: d=8 ((6,2),(3,2,2,1),(3,2,2,1)) H-stack 304/309; d=9 g=1 ((8,1),(3,3,3),(3,3,2,1))
396/400; Koszul-of-isotypic d=5 (311|221|221) 996/1008, d=6 (3111|222|222) 118/120; combined d=6. 445 r7|8: d=8 source 62
dir 2 target (332|3221) 663/675.

## Who does what (one directory per agent: separator_search/<agent>/ with STATUS.md + logs; commit only there)
See the table at the end; agents append their final line there.
| partial | generic k-dim partial multiplicity stacks (H and V, all k=1..g), 455 d6-9, 555 d6-8, g>=3, pruned by sweep logs | 662 k-profiles: no separation, no near-miss (r and r+1 profiles identical for every k); 455 d8 rest 23 and d9 V queues partly left; restart: bash separator_search/partial/launch.sh |
| kstack | Koszul flattenings of stacked isotypic tensors (W/V/H, p=1,2), 455 r8|9 stacked d5-7 + g=1 d4-5, 555 size-skipped d5-7 components, 444 control | no separator: 455 stacked d5 4/4, d6 51/52, d7 135/269; g1 d4 28/28, d5 82/82; 555 skipped list 48/108; keys saturate at r, best near-misses r-1|r (455 d7 W101 2400/2484/2484); 444 stacked gives 5|6 only; restart: separator_search/kstack/STATUS.md |
| v455c | 455 d=9 V-stacks, slices 2,5,8,11 of 12 | 389 of 764 components, no separator (VN rank equal on r=8/9 everywhere); ~375 left (heavy); restart: separator_search/v455c/STATUS.md |
| kk455 / kk555 | Kronecker-Koszul (k<=2) of stacked isotypic tensors, small quotients | no separator; small quotients make Y(T) look generic (constant ranks); near-misses 6|7, 7|8 only |
| commcov | flattenings of the level-1 commutator covariant C(T) and words in X, C | no separator; linear flattenings of C capped at generic rank <= (10/3) dim G < 4 dim G (observed) |
| big455 / big555 | large-matrix Koszul and multi-factor wedges of isotypic tensors (fastrank.py, ~11 s for 6000^2) | no 8|9 / 9|10. NEW 555 7|8 separators at d=6: (222|222|3111) Koszul p=2 on B 3780/3850, (3111|3111|51) p=1 on B 3553/3850. Rule: a Koszul defect K(r) is intrinsic; it shows only if the plain factor on the SMALLER side keeps its full dimension. 555 sensitivity grows ~1 level per degree: d=5 6|7, d=6 7|8 |

## Wave 3 (2026-12-24): follow the 555 degree law -- Koszul of isotypic tensors at d=7 (expect 8|9) and d=8 (expect 9|10)
| kz455 | 455 Koszul-of-isotypic degree law (d=6 analogues, d=7/d=8 neighbour families, all configs incl. stacks with fixed big.py) + big455 d7/d8 queues | no 8|9. 455 d=6 gives 7|8 ((222|222|3111) V1+1 3493/3500), but at d=7/8 the neighbours only reach 7|8 with deficits 8/1/3 and d=8 is mostly full at r=7: the law stops at the classical 7|8. big455 queues now d7 392/639, d8 385/1578; restart: separator_search/kz455/STATUS.md |
| kz555d7 / kz555d8a / kz555d8b / kz455 (wave 3) | Koszul + 2-factor wedges of isotypic tensors near the 555 d=6 7|8 hits: 555 d=7 258/297, d=8 98 neighbours; 455 d=6..8 families | no 8|9, no 9|10. The "one level per degree" law breaks: neighbours of the hits are LESS sensitive (d=7 neighbours give 6|7). Stacked-place bug in big555/big.py (in-place rank2 on cached Y4(q+1)) fixed in kz555d8a/big.py, affected lines recomputed |

## Wave 4 (2026-12-24): 455 singles/stacks at d=11, 12 (never run for 455), screened promising lists
| w455d11b | 455 d=11 singles + full stacks, odd half of w455_common lists (tier 1: 2-row sources 240; tier 2: 3-row sources 1046), seed 5 | no separator, no near-miss (all rank pairs equal at r=8/9): gN+HN tier 1 131/240 (MAXFLOPS 1e11 complete, 1e12 partial), VN (g>=2) 56/181, tier 2 gN+HN 75/1046 (first 145 positions). Rest costs 1-3 h per component. Note: the non-deficiency screen would discard the 444 d=8 calibration hit (H1 304/309 < bound 360), so it was not used as a filter; restart: separator_search/w455d11b/STATUS.md |
| w455d11a | 455 d=11 singles + full stacks, even half of w455_common lists (tier 1: 241; tier 2: 1046), seed 5 | no separator, no near-miss (all rank pairs equal at r=8/9): tier 1 gN+HN 141/241 (rest needs > 1e12 flops per flattening), VN 74/189; tier 2 92 cheap ones; restart: separator_search/w455d11a/STATUS.md |
| w455d11a / w455d11b / w455d12 (wave 4) | 455 singles + H/V stacks d=11 (two-row sources ~272/481, some three-row) and d=12 (296/478 single/H, 134/269 V; results on branch claude/project-thread-93ywct) | no separator, no unequal pair; many DEFICIENT flattenings (rank below both dims) flat between r=8 and 9 |

## Wave 5 (2026-12-27): COMBINE deficient components (stack several isotypic components sharing source or target)
Idea: a single deficient flattening (rank(r)=rank(r+1) < min dims) has a structural kernel. Stacking several components
with the same source module (V/H combined, family B of combined/combflat.py) mixes kernels; the 444 d=6 combined separator
arose this way. Seeds: the deficient lines of the d=9..12 sweeps.
| c555d9 (wave 5) | 555 d=9 combined deficient components: family A (fixed source, sums of deficient + target-capped targets) for 12 sources, family B (fixed target, deficient sources) 25 targets + all non-saturating sources on 6 small targets; exhaustive subset walk via annihilator intersections (kcs.py) | no separator, maxgap 0 in all 47 lattices (A 621 walk partial); structural kernels coincide (e.g. 6111: all deficient targets span the same 360/560). Left: A 54/72/63, B2 22 small targets, Koszul stacks; restart: separator_search/c555d9/STATUS.md |
| c455d9 | 455 d=9: combine deficient components (family B shared target, family A shared source) + all-source family B on 220 small targets | no separator, maxdrop 0 everywhere: 92/148 deficient groups, 86/220 all-source targets (146k subsets); deficient blocks at one target share their kernel / structural cap; restart: separator_search/c455d9/STATUS.md |
| c455d9 / c455d11 / c455d12 / c555d9 (wave 5) | combined stacks of deficient components sharing source/target | no separator, no unequal pair; deficient blocks sharing a module lie in one common subspace of equal dimension at both ranks, so combining adds nothing |

## Wave 6 (2026-12-27): 455 V-stacks at d=10 (never run; 444 separators were V-stacks at d=8 = 2n) and the d=9 V-stack remainder
