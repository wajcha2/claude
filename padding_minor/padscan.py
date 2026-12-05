"""padded minor-flattening scan: python3 padscan.py N ap q p abc r ks seeds [out.jsonl]
For each placement of the small format (axis permutations giving distinct placements), each k in ks and seed:
ranks of every isotypic block at m = r and m = r+1.  A block separates sigma_r(small) from r+1 at (k, seed) iff
rank(m=r+1) > rank(m=r)."""
import sys, json, time, itertools
import numpy as np
from minorflat import MinorFlat, padded_tensor

N, ap, q, p = map(int, sys.argv[1:5]); dims = tuple(int(c) for c in sys.argv[5]); r = int(sys.argv[6])
ks = [int(x) for x in sys.argv[7].split(',')]; seeds = [int(x) for x in sys.argv[8].split(',')]
out = open(sys.argv[9], 'a') if len(sys.argv) > 9 else None
t0 = time.time(); mf = MinorFlat(N, ap, q, p)
print('# N=%d ap=%d q=%d p=%d small=%s r=%d|%d  blocks=%d  (%.1fs)' % (N, ap, q, p, sys.argv[5], r, r + 1, len(mf.blocks()), time.time() - t0), flush=True)
perms = []; seen = set()
for pm in itertools.permutations(range(3)):
    key = tuple(dims[pm.index(i)] for i in range(3))   # dims along A, B, C after transpose
    if key in seen: continue
    seen.add(key); perms.append((pm, key))
for pm, key in perms:
    for k in ks:
        for sd in seeds:
            rng = np.random.default_rng(1000 * sd + 17 * k + r)
            res = {}
            for m in (r, r + 1):
                T = padded_tensor(N, dims, m, k, rng, pm)
                res[m] = mf.ranks(T)
            hits = [lab for lab in res[r] if res[r + 1][lab] > res[r][lab]]
            rec = dict(N=N, ap=ap, q=q, p=p, small=sys.argv[5], placement=''.join(map(str, key)), r=r, k=k, seed=sd,
                       lo=res[r], hi=res[r + 1], hits=hits)
            print('place(A,B,C)=%s k=%d seed=%d lin %d/%d  hits: %s' % (''.join(map(str, key)), k, sd, res[r]['_lin'], res[r + 1]['_lin'],
                  ', '.join('%s %d/%d' % (h, res[r][h], res[r + 1][h]) for h in hits) or '-'), flush=True)
            if out: out.write(json.dumps(rec) + '\n'); out.flush()
print('# done %.1fs' % (time.time() - t0))
