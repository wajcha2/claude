# Rank-one padding and minor flattenings (thread "Test padding with minor flattenings", 2026-12-05)

Question: can embedding plus rank-one padding (T in a small format, plus s generic rank-ones X in 555 or 666; compare
S(r;s) with S(r+1;s) at fixed X) help **minor flattenings**? The earlier subadditivity argument covers linear flattenings
only. Minor flattenings are nonlinear, so they need a separate check.

Definition used (arXiv 2602.12762, Sec. 3): the k-minor flattening Phi^C_{M,k}(T): Lambda^k A* (x) Lambda^k B* -> S^k C is
the flattening of the isotypic component (1^k, 1^k, (k)). Its rank is the dimension of the span of the k x k minors of T,
viewed as an a x b matrix of linear forms on C*. More generally I tested every column-type (Kronecker-Young) component
(lambda, lambda', 1^k), in all coarse directions.

## Theory

1. **Rank-r bound.** If T = sum_{i<=r} a_i b_i c_i, then by Cauchy-Binet every k-minor is
   sum_{|I|=k} det(U^T A_I) det(V^T B_I) prod_{i in I} c_i. So rank Phi_k(T) <= C(r, k), and by closure the same holds for
   border rank r. Numerically the generic value on sigma_r(nnn) is exactly min(C(r,k), caps):
   - 555: k=2..5 give 15, 35, 25, 1
   - 666: k=4 is 1, 5, 15, 35, 70, 126 at r = 4..9

   This behaves like a linear flattening. In 666 the best case is k=4, which separates up to 8|9.
2. **Laplace bound for padding.** If X has rank s with C-vectors c_1..c_s, a Laplace expansion of
   det(U^T (T+X) V) gives span Minors_k(T+X) contained in sum_j span{c_L : |L|=j} * span Minors_{k-j}(T). Hence
   **rank Phi_k(T+X) <= sum_{j=0}^{min(k,s)} C(s,j) rank Phi_{k-j}(T).**
3. **Direct-sum case (s <= every complement dimension).** Here the free pad is GL-equivalent to T (+) unit_s, the pencil
   is block diagonal, and the bound holds with equality. The padded test is then exactly a positive combination of the
   **native** minor flattenings Phi_k, Phi_{k-1}, ..., Phi_{k-s} of T, so it separates only if a native one does: **no gain.**
   I checked this numerically on 333 in 666, s=3: 18/29/24/9/1 for k=2..6, exactly as the formula predicts.
   For the general column-type components, the torus-grading reduction (rank-one-padding note) gives the same answer:
   the blocks are native GL(small)-equivariant flattenings of degree <= k.
   - 455 and 555 into 666 at s=1 are direct sums. Native isotypic flattenings of degree <= 6 do not separate 455 r8|9 or
     555 r9|10, so these cases are excluded **by proof**.
   - Every case of 455 into 555 is non-direct, because the B and C complements are 0.
4. **Non-direct case (s > a complement dimension).** Only the upper bound in 2 holds, so separation is not ruled out.
   It must be checked numerically.

## Experiments (exact mod 524287, 2 seeds; files in this folder)

**k-minor flattenings** (kminor.py, padk.py; every placement of the small dims, every choice of the C factor, k = 2..n):

| case | into | s | result |
|---|---|---|---|
| 333 r4\|5 | 555 / 666 | 0..4 / 0..5 | equal everywhere |
| 444 r6\|7 | 555 / 666 | 0..3 / 0..4 | equal |
| 445 r7\|8 | 555 / 666 | 0..3 | equal |
| 455 r8\|9 | 555 / 666 | 0..3 | equal |
| 555 r9\|10 | 666 | 0..3 | equal |

The padded values sit exactly on the Laplace bound of item 2. The native values are already at the small-format caps, so
the bound is the same for r and r+1. For example, for 455 in 666 with s=1 on the A side, k=4 gives 25 + 20 = 45 for both.

**Column-type Kronecker-Young components** (lambda, lambda', 1^d), coarse directions (rankscan, cs/padscan.py with
MINOR=1, NEEDROWS=0):
- 333 into 555 d=3,4 and into 666 d=3..6
- 444 into 555 d=4,5 and into 666 d=4..6
- 445 and 455 into 555 d=4,5 and into 666 d=4..6
- 555 into 666 d=5,6

That is 664 flattenings in all.
- **One hit, a control:** 333 r4|5 in 666 at d=5 with ((4,1),(2,1^3),(1^5)), direction 0 (S^{41} alone), s=5.
  The ranks are 370/371, the same for 3 seeds. Nothing separates at s=3,4,6. The generic 666 profile of this flattening is
  224/459/504 at r=8/9/10, so this is a below-generic join separation. It appears only beyond the direct-sum range
  (complement 3). The flattening is identically 0 on 333 (1^5 needs 5 rows), and its degree is the native minimum for
  333 4|5 (d=5), so the degree is not lowered.
- **444, 445, 455, 555: no separation for any s.**

## Verdict
- Padding gives **provably nothing** for minor flattenings in the direct-sum range. There it equals the native k-, (k-1)-,
  ..., (k-s)-minor flattenings.
- Beyond that range it can revive column-type components that vanish on the small format (333 control). It did not help
  444 r6|7, 445 r7|8, 455 r8|9 or 555 r9|10.
- The k-minor flattening is also weak in itself. Its rank is at most C(r,k), so in 666 it stops at 8|9. Even the generic
  rank-9 and rank-10 points needed for padded 455 and 555 are out of its reach.

Code: kminor.py (paper's fast evaluator), padk.py, minorflat.py (isotypic blocks of Lambda^p of a Koszul flattening;
exploratory), cs/ (padscan with MINOR/ONLY filters), scans/ (jsonl + logs), padk_results.jsonl.
