# kz555d7: 555 (rank 9 vs 10, and 8|9) Koszul / two-factor-wedge flattenings of isotypic tensors, degree d=7

Agent kz555d7 (Opus), started 2026-12-24 07:05 UTC, own container (4 cores; an orphaned big555 d=6 keep.sh loop also runs here).

## Scope
All 297 components (la|lb|lc) of T^{(x)7}, T in C^5(x)C^5(x)C^5, with big555/big.py (unchanged code):
k=1 flattenings of Y(T): single-factor Koszul p=1,2,3 on each factor, two-factor wedges dp=(1,1); places gen and
M merged into factor 0/1/2 for g>=2; both orientations, plain factors on the small side kept full (lesson (1));
S=4000 (small side), S2=8000, E=1e8, minside 1000.  Rank at r=8 first; if not full climb r=9, 10
(q=8 --climb 9; second rank-9 tensor automatically if rank(9) < rank(10)).
Order: 26 components that extend the two d=6 hits by one box per factor (lams_pri.txt), then the remaining 271 by
cost g*dim(A)dim(B)dim(C) (lams_rest.txt); split round-robin over 4 workers (lams_w0..3.txt).

## Calibration (reproduced 2026-12-24 07:08, logs/cal_*.log)
- d=6 (222|222|3111) gen Koszul p=2 on B, m=(46,11,70) 3850x7590: 3780/3850 (r=7/8) for seeds 11, 12 and PRIME=524269.
- d=6 (3111|3111|51) gen Koszul p=1 on B, m=(70,11,350) 3850x3850: 3553/3850 for seeds 11, 12 and PRIME=524269.

## Progress
(see below, updated with each push)

## Restart
    cd /home/user/kzrun && for w in 0 1 2 3; do nohup setsid ./worker.sh $w > /dev/null 2>&1 & done
    # (copy worker.sh and lams_w*.txt from this directory to /home/user/kzrun; logs d7_w*.log resume via #END / key lines;
    #  copy logs/d7_w*.log back to /home/user/kzrun to resume after a container restart; clone at /home/user/kz555d7)
    # summary: python3 summ.py /home/user/kzrun/d7_w*.log
