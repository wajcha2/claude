# s555b: 555 (C^5, rank 9 vs 10) degree 9 full sweep, slices k = 1,3,5,7 of 8
Scope: lists in ../s555_common/ (only_d9_promV_k<k>: V only; only_d9_new_k<k>: gN + HN + VN, three directions).
sweep_fast.py, seed 5, p = 524287. My share: 6 promV + 701 new components.

## State at 2026-12-23 21:46Z (stopped at the 12 h horizon; ~11.5 h of compute, 4 cores)
- Calibration: `ONLY=cal.txt python3 sweep_fast.py 4 8 6,7 5 0 1` on ((6,2),(3,2,2,1),(3,2,2,1)): H1 304/309, V1 225/225,
  g1 225/225 (2.7 s) -- the known 444 d=8 hit reproduced.
- **Hits: none.** Every finished flattening has the same rank on the rank-9 and the rank-10 tensor.
- promV: 6/6 done (V only), logs/k<k>_promV.log.
- new, gN+HN+VN (all three directions): 102 components (all with max Weyl dim <= 400 that finished, plus some <= 1000),
  logs/k<k>_new.log.
- new, gN+HN only (noV): 443 further components, logs/k<k>_noV.log: everything of my slices with max Weyl dim <= 1000 is
  done, the MAXDIM 3000 stage is partial.
- NOT done: gN/HN of 156 components (all with max Weyl dim in (1000, 3000], g = 2..21; the costliest ones: 20-55 min
  each); V-stacks of 415 components with g >= 2 (only_V_k<k>.txt minus logs; 10-60 min each beyond Weyl dim 400).
- Near-misses: none in the sense of a rank difference. SUMMARY.txt lists the 155 flattenings (100 g, 33 H, 22 V) whose
  rank is below the trivial bound but equal on both tensors, e.g. ((6,1,1,1),(6,1,1,1),(3,2,2,2)) g1,g2 360/360
  (bound 560), ((9),(3,2,2,2),(3,2,2,2)) g1 420/420 (bound 715), ((5,1,1,1,1),(5,1,1,1,1),(3,2,2,2)) V1,V2 95/95
  (bound 140).

## Notes
- The container is suspended ~5 min after the session goes idle (background tasks do not prevent it; 08:30-09:53Z lost).
  Compute only advances while a turn is open: foreground `wait.sh` loop.
- Live logs are in LOGDIR (/home/user/work/s555b_logs), outside the git tree: `git pull --rebase` replaces tracked files
  and running workers kept writing to the replaced ones (a few results of k3/k5 from 11:00-12:30Z were lost that way;
  those components are simply not in the logs and get recomputed). push.sh copies LOGDIR to logs/ and pushes.
- 12:30Z: stage order changed to breadth first (noV pass, then VONLY pass), see run_k.sh.

## Restart (resumes from the logs, continues '#partial' components)
pip install numpy sympy opt_einsum; from the repo root:
`(setsid nohup bash separator_search/s555b/watch.sh 86400 >/dev/null 2>&1 &)` then loop `bash separator_search/s555b/wait.sh 570`
(watch.sh restores LOGDIR from logs/ if missing and relaunches `run_k.sh <k>`, k = 1,3,5,7: noV MAXDIM 1000, 3000, then
VONLY MAXDIM 1000, 3000). Push with `separator_search/s555b/push.sh`.
