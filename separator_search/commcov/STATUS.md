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

## 4. Word covariants (C_ab C_cd, C_ab X_c, X_c C_ab, X_a X_b X_c, X_a C_bc X_d) with gkk blocks on the L slots
wordscan.py, running (logs word_*.log).  444 XX (n=4): 3557 flattenings, no 6|7.

## Restart
    cd separator_search/commcov && nohup setsid timeout 7100 ./run_words.sh > /dev/null 2>&1 &
