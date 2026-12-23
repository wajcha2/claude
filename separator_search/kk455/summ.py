"""summary of scan logs: components done, flattenings, hits, near-misses (rank(q) < side and rank(q-1) < rank(q) = rank(q+1))."""
import re, sys, collections
for f in sys.argv[1:]:
    comps = 0; fl = 0; full = 0; hits = []; near = []; struct = 0; ysp = []
    for l in open(f):
        if l.startswith('#END'): comps += 1
        m = re.search(r"(\d+)x(\d+) ranks \[(\S+), (\S+), ([^\],]+)", l)
        if not m: continue
        fl += 1
        a, b, rl, rq, rh = m.groups(); side = min(int(a), int(b))
        if "-" in rh: full += 1; continue
        rl = rl.strip("'")
        rq, rh = int(rq), int(rh)
        if rq < rh: hits.append(l.strip()[:220])
        elif 'gen=' in l and int(re.search(r"gen=(\d+)", l).group(1)) > rh: ysp.append((int(re.search(r"gen=(\d+)", l).group(1)) - rh, l.strip()[:220])); struct += 1
        elif rl not in ('.', "'.'") and int(rl) < rq: near.append((side - rq, l.strip()[:200]))
        else: struct += 1
    print('%s: %d components, %d flattenings (%d full rank at q, %d rank-insensitive deficient), %d hits, %d saturate exactly at q'
          % (f, comps, fl, full, struct, len(hits), len(near)))
    for h in hits: print('  HIT', h)
    for d, l in sorted(near)[:5]: print('  near (deficiency %d):' % d, l)
    print('  %d flattenings where rank(q)=rank(q+1) < rank of a random tensor of the same shape (Y special); largest gaps:' % len(ysp))
    for d, l in sorted(ysp, reverse=True)[:5]: print('    gap %d:' % d, l)
