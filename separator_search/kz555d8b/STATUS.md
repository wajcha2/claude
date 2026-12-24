# kz555d8b: Koszul flattenings of isotypic tensors, 555 rank 9 vs 10, degree d=8 (part B = odd positions)

Agent kz555d8b (Opus), started 2026-12-24 07:09 UTC. Partner kz555d8a takes the even positions.

## Scope
Components (la|lb|lc) of T^{(x)8}, C^5, g>0.  Order: the 195 priority components of
../kz555d8a/priority_table.txt (copy: priority_table_d8a.txt; each factor = a factor of a d=6 hit (222|222|3111) or
(3111|3111|51) plus two boxes, up to S3, sorted by g*prod(dims)) -- I take its ODD positions (97); then the remaining
534 g>0 components (rows 'R' of prio_d8.txt, from prio.py, same cost order) -- ODD positions there (267).
Distributed round-robin to 4 workers: lams_w0..3.txt.
Flattenings (big555/big.py): place gen + M merged into factor 0/1/2 for g>=2; single-factor Koszul dp=1,2,3
(V -> Lambda^{1+dp}V (x) Lambda^dp V^*) and two-factor wedges dp=(1,1); both orientations, plain factors on the small side
kept full; S=6000, S2=12000, E=1e8, minside 1000.  Rank at q=9; if not full, climb to r=10.

## Calibration (2026-12-24 07:12, PRIME=524269, seeds 11 and 12) -- reproduced
(222|222|3111) gen Koszul p=2 on B m=(46,11,70) 3850x7590: 3780 (r=7) / 3850 (r=8), both seeds.
(3111|3111|51) gen Koszul p=1 on B m=(70,11,350) 3850x3850: 3553 / 3850, both seeds.  Logs: logs/cal_*.log

## Progress
(see below; updated at each push)

## Restart
    cd separator_search/kz555d8b && mkdir -p /home/user/kzrun && cp logs/scan_w*.log /home/user/kzrun/ 2>/dev/null
    for w in 0 1 2 3; do (setsid nohup ./run.sh $w > /dev/null 2>&1 &); done     # resumes from /home/user/kzrun/scan_wW.log
