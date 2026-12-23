# commcov: flattenings of the level-1 commutator covariant C(T) (555 r9|10, 455 r8|9, calibration 444/445)

Scope: flattenings built from C = ([X_i, X_j]) in Lambda^2 L (x) End(M) (X_i = T_i T_0^{-1}, L = C^4, M = C^5 for 555),
and from words in X, C; rank profiles on R_k = {C : C_ij = U_j V_i - U_i V_j, inner dim k} (k = r - 5) and on
C(T) for random rank-r T.  Exact mod 524287.  Logs: logs/ (copied from /home/user/commcov_logs).

## 1. Linear flattenings of C = "module flattenings" (complete theory + scans): no separator possible in practice

Every linear map C -> Hom(F (x) M, H (x) M) has the form Phi(C) = sum_{i<j} B_ij (x) C_ij.  Writing the block matrix
B^ = [B_ij] (4F x 4H), rank Phi(C) <= k * rank(B^) on R_k.  If rank B^ = g then B_ij = P_i Q_j with Q_j : F -> C^g,
P_i : C^g -> H and P_i Q_j = -P_j Q_i, i.e. (F, C^g, H) is a 3-step graded module over the exterior algebra Lambda(L)
and Phi = Phi_{Q,p}(C) = sum E_i E_j (x) C_ij : Q_p (x) M -> Q_{p+2} (x) M  (for C = C(T): Phi = K_Q(X)^2 with
K_Q(X) = sum E_i (x) X_i, a Young-type flattening of T).  Bound on R_k: k * dim(L.Q_p).
The Lambda^2-Koszul map of kk555 (rank 6k, 20x20) is Q = Lambda(L), p = 1 (= Schur complement of the classical
Koszul flattening Lambda^2 A (x) B^* -> Lambda^3 A (x) C).

lammod.py (graded Lambda(C^n)-modules: free, syzygies Omega^j(k), cosyzygies, duals, Hopf tensor products, random
submodules/quotients) + modscan.py: 648 module flattenings for 555 (logs modscan_{basic,random,tensor}.log),
41 for 444 (n=3, m=4), 70 for 445 (n=4, m=4); ungraded.py: ungraded anticommuting families (wedge+contraction on
Lambda(C^w), multiplication by odd elements of Lambda(C^w)).  Findings, without exception:
* rank on R_1 = dim(L.Q_p) =: G, R_k grows by <= G per step;
* generic rank (R_5 and C(T), r = 10) = 5 * rank(mu(omega)), mu(omega) = sum omega_ij E_i E_j, omega a generic 2-form;
* rank(mu(omega)) <= (2/3) G, with equality for Lambda(L), p = 1.
Hence generic <= (10/3) G < 4G and every module flattening is saturated at R_4 (r = 9): never a 9|10 separator.
Same for 444 (R_2 vs R_3) and 445 (R_3 vs R_4): only classical drops.  dimscan.py: GL(L) x GL(M)-equivariant
single-path maps S_sigma L (x) S_alpha M -> S_rho L (x) S_beta M (any Schur functor on the M side): max of
min(dim S, dim T) / (bottleneck) = 10/3, attained only by the Lambda^2-Koszul map (and its det-twists).
So linear flattenings of C (any Schur functors on L and M, any non-equivariant module) cannot separate R_4 from W.

## 2. Ideal-based KK flattenings (degree d covariants vanishing on R_j -> only multilinear terms with >= j+1
distinct summands survive on R_k): no equations in reach
r1ideal.py (torus weight spaces) and r4eq.py (HIL fillings, copy from opus/):
* I_2(R_1) = Lambda^4 L (x) S^2 M (x) S^2 M' (225-dim, one hwv): the quadric Psi(C) = S^2(x)S^2 part of C ^ C.
  (444: R_1 has no quadrics.)
* R_2: no equations in degrees 3, 4 (logs r2eq_d3/d4); R_3: none in degrees 4, 5, 6 (r3eq_d4/5/6; types with
  >= 3 L-rows, >= 4 M-rows, since R_3 contains Lambda^2 L_0 (x) M (x) M' (dim L_0 = 2) and Lambda^2 L (x) M_0 (x) M').
* Psi on R_k is a sum of C(k,2) cross terms, but one cross term already saturates every flattening of Psi
  (psi.py, psikz.py: 658 gkk/Koszul flattenings of Psi as a 4-tensor, e.g. 15x15: 0/6/15/15/15).

## 3. Copy-degree 2 KK of C (calibration on 444: L = C^3, M = C^4, k = 2 vs 3)
level1rn.py (= kk555/level1r.py with general n): k=1 2381 flattenings, k=2 1400 flattenings (partial), all
saturate at R_2: no 6|7 separation of 444 by (KK-)flattenings of C.  (log calib444_kk2.log)

## 4. Projected Kronecker products of module flattenings (kronmod.py, log kronmod.log)
(Phi_{Q,p} (x) Phi_{Q',p'})(C) restricted to (Q_p (x) Q'_p') (x) S^2M or Lambda^2 M (and S^2 / Lambda^2 of Q_p (x) Q_p
for Q = Q'), Q, Q' in {Lambda_0,1,2, Omega^1, Omega^2}: all saturate by R_2/R_3 (e.g. Lam_1 (x) Lam_1, S^2M, all:
35/132/240/240/240).  As expected: on R_k the Kronecker factors through (G (x) G') (x) (K (x) K) and the projections
to S^2/Lambda^2 do not see Lambda^2 K (the K-legs carry different L-indices).

## 5. Word covariants (C_ab C_cd, C_ab X_c, X_c C_ab, X_a X_b X_c, X_a C_bc X_d) with gkk blocks on the L slots
wordscan.py (L-slots of the word wedged in arbitrary blocks with Koszul shifts, M, M' Koszul shifts; T-points only).
* 444 (n=4, XX): 3557 flattenings, no 6|7.
* 445 calibration (sliced along C^5: L = C^4, M = M' = C^4, r = 6,7,8; the d=8 separator 332|3221 of sec. 8 has
  the shape of a quadratic in the commutators): CC dpmax 1 DONE (1445 flattenings), CX (340), XX, XXX (91) DONE,
  CC dpmax 2 partial (173 printed), XCX partial: every flattening saturated at r = 7 (e.g. 48/64/64, 380/384/384,
  624/704/704): no 7|8.  So the known 445 separator is NOT reproduced by Koszul/KK-type flattenings of words in X, C.
* 555: XX partial (dpmax 2), chain run_words.sh queued after the 445 chain.

## 6. 455 r8|9
Level 1 is vacuous for 455 r8 (METHODS sec. 7: codim 0; for L = C^3, M = C^5, k = 3, R_3 = W), so NO polynomial
in C(T) (A-slicing) can separate 8|9; padding 455 into 555 (X_4 = 0) does not help (U_4 V_i = U_i V_4 relaxes it
further).  Slices along C^5 are 4x5 (no X).  Any 455 separator from commuting extensions must use level-2 blocks
(TR: K(X)K(U) = -K(U)K(W)), i.e. it is not a flattening of C.

## 7. Structural remarks
* C-flattenings only use commutativity of the extension Z (not diagonalisability), so they vanish on every tensor
  whose X_i are compressions of commuting 9x9 matrices; for 4-tuples (555) this variety is reducible (Hilb^8,9(A^4)
  reducible), but level 1 already has codim 6 in X-space, so C-separators are not excluded by this - they would be
  equations of the level-1 variety Y_1, which have C-degree >= 9 (METHODS: none <= 8).
* Linear C-flattenings: R_k-rank <= k G and generic = 5 rank mu(omega) <= (10/3) G (sec. 1) - the 10/3 is attained by
  the Lambda^2-Koszul map; this is why kk555 found it capped.
* Quadratic: the only quadric vanishing on R_1 is Psi (S^2M (x) S^2M' part of C^C); R_2, R_3 have no equations up to
  degree 4 resp. 6, so KK-style 'kill the diagonal' tricks (rank ~ C(k, j+1) c) are not available in low degree.
* randmod3.py: random low-rank 3-step modules give Phi = 0 (structure is necessary); no hit.

## Restart
    cd separator_search/commcov && nohup setsid timeout 7100 ./run_words445.sh > /dev/null 2>&1 &
(resumes: skips words with a .done marker in /home/user/commcov_logs; then runs the 555 chain run_words.sh)
