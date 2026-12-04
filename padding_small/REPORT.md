# Embedding + rank-one padding: small formats (333, 334, 344, 444 into 444, 555, 666)

Thread "Pad small formats into 444 and 555", 2026-12-04.  All ranks exact mod p, on random tensors.

**Test.** Embed T (small format) in the big format and add X = k random rank-one tensors. Padding "separates
r|r+1 in the small format" when a big-format test for sigma_{r+k}(big) is violated by T_{r+1} + X. Here T_{r+1} is a
generic rank-(r+1) small tensor, and the threshold is the maximum of the test on generic rank-(r+k) big tensors
(2 samples). The sanity check T_r + X never exceeds that maximum, and it held in every case.
X modes: `gen` = generic rank-ones in the big space; `in` = inside the small space; `out` = only new coordinates
(a direct sum; valid only for k <= the number of new coordinates).

## 1. Linear tests (Koszul flattenings, plain flattenings): padding never helps
Proof (also found by the 777 thread): rank M(T+X) <= rank M(T) + k rho, with rho the rank on a rank-one tensor.
Numerically (kz_pad.py, every Koszul p, every restriction A -> C^m, all 3 directions, 333/334/344/444 into
444/555/666, k = 0..3): the padded best is never above the native best (333 4|5, 334 4|5, 344 5|6, 444 5|6).
- `in` padding loses exactly k levels. T_{r+1} + X is just a generic rank-(r+1+k) small tensor, so in-padding is
  the same as separating r+k | r+k+1 natively.
- `gen` and valid `out` padding reach the native level when the big format has room, and lose levels in 444.

## 2. Non-linear tests: padding does work in principle
| big-format test (separates in big) | separated by padding | fails |
|---|---|---|
| 444 combined d=6, sources {51,42,411} -> (321,222), 316/320 (6\|7) | 334 4\|5 (k=2, 316 vs **318**), 344 4\|5, 443 4\|5, 444 5\|6 (k=1), all 3\|4 | 333 4\|5 (k=2: 286/286), 344 5\|6 (k=1: 240/240), 433 4\|5 (296/298 < 316) |
| 555 combined d=5, sources {32,5} -> (2111,2111), 232/252 (7\|8) | 444 5\|6 (k=2: 221 / **236** > 232), 444 4\|5, 443 4\|5 (k=3) | 333, 334, 344, 433 4\|5 or 5\|6; 444 6\|7 (k=1: 116/116) |
| 555 isotypic d=2 ((2),(11),(11)), 10/15 (5\|6) | **433 4\|5 (k=1: 10 vs 13)** | 333, 334 (other orientation) |
| 555 isotypic d=3 ((3),(111),(111)), 20/35 (6\|7) | 433 4\|5 (k=2: 17 vs 23) | 333, 334 4\|5; 344/443/434 5\|6 (k=1) |
| 555 isotypic d=5 ((4,1),(2111),(2111)), 122/124 (7\|8) | none | 333 (k=3), 344/443/434 5\|6 (k=2), 444 5\|6 (k=2), **444 6\|7 (k=1: 84/84)** |
| 555 isotypic d=6 ((4,2),(222),(21111)), 246/250 (8\|9) | none | 444 6\|7 (k=2: 198/198) |
| 666 isotypic d=8 ((5,3),(3,2,1^3),(2,2,1^4)) H-stack, 2775/2835 (10\|11) | 334/343/433 4\|5 (k=6: 2799/2808/2811), 344 4\|5 (k=6), 444 5\|6 (k=5) | **333 4\|5 (k=6: 2772 < 2775)**, 344/434/443 5\|6 (k=5: 2685/2747/2682), **444 6\|7 (k=4: 2589 for both T_6 and T_7)** |
| 444 isotypic d=3 ((3),(111),(111)), 10/16 (5\|6) | none | 333, 334 4\|5 (k=1) |

The 444 and 555 combined rows were checked with 3 tensor seeds and gave the same numbers each time. The 666 runs
take about 6 min per profile.

Native best (all four formats are fully resolved natively, up to their generic rank): 333 4|5, 334 4|5, 344 5|6,
444 6|7. **Padding never beat it.** It reproduces separations up to the top level only for 334 (4|5, through 444
d=6, 555 d=2/d=3, 666 d=8). It always stops one level short for 333 (4|5), 344 (5|6) and 444 (6|7).
Orientation matters: 433 (C^4 as the source factor) works through 555 d=2/3, and 334 works through 444 d=6.

## 3. Mateusz's question: does padding ever lower the isotypic degree?
Smallest degree of a single isotypic component that separates natively (native.py with combflat singles,
H/V/generic levels, all directions; 444 and 555 from the rankscan tables):
333 4|5: **d=5**; 334 4|5: d=2; 344 5|6: **d=5**; 444 6|7: **d=8** (444 5|6: d=3; 555: 5|6 d=2, 6|7 d=3,
7|8 d=5, 8|9 d=6).

Every padded test below the native degree failed:
- 333 4|5 (native d=5): d=2 (555, k=1), d=3 (444 k=1; 555 k=2), all with gen and out modes.
- 344 5|6 (native d=5): d=3 (555, k=1) in orientations 344, 443 and 434, gen and out modes.
- 444 6|7 (native d=8): d=5 (555, k=1, gen and out), d=6 (555, k=2). The same-degree d=8 test in 666 (k=4) also fails.

The only padded successes are at a degree >= native: 334 4|5 at d=2, the same as native. **So no case of degree
lowering.** These are the only separating components in the rankscan tables at those degrees, so this covers
all single-component candidates up to 555 d=6. Combined flattenings in the big format were tested only for the two
known separators above.

A pattern: near the top, the padded value barely depends on T. For 444 + 4 in 666, T_6 and T_7 both give 2589,
far below the sigma_10 value 2775. The new rank-one terms fill the generic directions, and the small part cannot
push the flattening past what its subspace allows.

## Files
padlib.py (embedding, padding, Koszul), kz_pad.py (section 1), combpad.py (combflat on custom tensors, section 2),
padiso.py / rspad.py (rankscan.Direction on custom tensors), native.py (native minimal degree). Raw outputs in raw/.
Code paths: combflat from branch claude/project-thread-xi7m9v, rankscan from claude/trusting-bohr-hdnmbv.
