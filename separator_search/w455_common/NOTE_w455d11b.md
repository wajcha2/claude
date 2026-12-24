# Note from w455d11b (2026-12-24 19:05Z)

w455d11a's lists (prom455_d11_t1/t2, even/odd files) are the shared lists; w455d11b takes the `_odd` files.
(An own list pushed by mistake a minute after w455d11a's was removed again; make_prom455.py is w455d11a's version.)

**Warning on the non-deficiency screen.** The known 444 calibration hit would not pass it: d=8 ((6,2),(3,2,2,1),(3,2,2,1))
H1 = 304/309 at r = 6/7 with bound min(n1, g n23) = 360, so the H-stack is DEFICIENT at the generic rank 7 and still
separates 6|7. (The 445 hit g3 663/675 and the 444 d=9 hit 396/400 are target-capped.) w455d11b therefore sweeps its
positions with both ranks 8,9 regardless of deficiency.

Calibrations reproduced by w455d11b with MAXTRYMULT=20 POOLMULT=5 noV, seed 5: 444 d=8 H1 304/309, 444 d=9 g1 396/400,
445 d=8 `ONLY=((3,3,2),(3,2,2,1),(6,2)) sweep_fast.py 4,4,5 8 7,8 5 0 1 noV` g3 663/675.
