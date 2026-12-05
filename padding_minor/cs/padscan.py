"""Scan isotypic components of C^n (x)3 degree d on padded configurations S(r;k), S(r+1;k).
usage: padscan.py n d r ks  (env PAD_SMALL, WORKER, NWORKERS, OUT, MAXSIZE, PAD_SEED, NEEDROWS=1: only components
with a partition that vanishes on the small space)"""
import os, sys, json, time
RS = '/home/user/tb/isotypic_flattenings'
sys.path.insert(0, RS); sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, padhook, rankscan
from hwv import dim_schur
n, d, r = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
ks = [int(x) for x in sys.argv[4].split(',')]
small = padhook.small_from_env(); seed = int(os.environ.get('PAD_SEED', '1'))
W, NW = int(os.environ.get('WORKER', '0')), int(os.environ.get('NWORKERS', '1'))
OUT = os.environ.get('OUT', 'scan_n%d_d%d.jsonl' % (n, d)); MAXSIZE = float(os.environ.get('MAXSIZE', '3e7'))
labels = [padhook.label(m, k) for k in ks for m in (r, r + 1)]
vecs = {L: padhook.config(L, (n, n, n), small, seed) for L in labels}
done = set()
if os.path.exists(OUT):
    for l in open(OUT):
        x = json.loads(l); done.add((repr(x['lam']), x['t']))
comps = rankscan.components(n, d)
todo = []
import itertools
seen = set()
def variants(lam):
    if len(set(small)) == 1:
        for t in rankscan.distinct_dirs(lam):
            yield lam, t
        return
    for pl in sorted(set(itertools.permutations(lam))):
        for t in range(3):
            key = (pl[t], frozenset((u, pl[u]) for u in range(3) if u != t))
            if key not in seen:
                seen.add(key); yield pl, t
MINOR = os.environ.get('MINOR', '1') == '1'
for li, lam0, g in comps:
    if os.environ.get('ONLY') and str(tuple(tuple(x) for x in lam0)) != os.environ['ONLY']:
        continue
    if MINOR and not any(len(x) == d and all(v == 1 for v in x) for x in lam0):
        continue
    for lam, t in variants(lam0):
        perm = [t] + [u for u in range(3) if u != t]
        lp = tuple(lam[u] for u in perm)
        # small dims in the permuted order: does the flattening vanish on the small space?
        vanish = any(len(lam[u]) > small[u] for u in range(3))
        if os.environ.get('NEEDROWS', '1') == '1' and not vanish:
            continue
        n1 = dim_schur(lp[0], n); n23 = dim_schur(lp[1], n) * dim_schur(lp[2], n)
        size = (min(n1, g * n23) + 8) * (min(g * n1, n23) + 8) * g
        if size > MAXSIZE:
            continue
        todo.append((size, li, lam, g, t))
todo.sort()
print('# %d flattenings to do' % len(todo), flush=True)
for i, (size, li, lam, g, t) in enumerate(todo):
    if i % NW != W or (repr([list(x) for x in lam]), t) in done:
        continue
    t0 = time.time()
    try:
        crng = np.random.default_rng([5, n, d, li, t])
        D = rankscan.Direction(n, lam, g, t, crng, vecs, labels[-1])
        prof = {}
        for L in labels:
            prof[padhook.describe(L)] = D.profile(L)
    except Exception as e:
        print('ERR', lam, t, e, flush=True); continue
    sep = []
    for k in ks:
        a, b = prof[padhook.describe(padhook.label(r, k))], prof[padhook.describe(padhook.label(r + 1, k))]
        if a != b:
            sep.append(k)
    rec = {'lam': [list(x) for x in lam], 't': t, 'g': g, 'prof': prof, 'sep_k': sep, 'wall': round(time.time() - t0, 1)}
    with open(OUT, 'a') as fh:
        fh.write(json.dumps(rec) + '\n')
    print('%s t=%d g=%d %s %s%s' % (lam, t, g, ' '.join('%s:%s' % (kk, v['H'] + v['V'][1:]) for kk, v in prof.items()), '%.0fs' % rec['wall'],
          ('  *** SEP k=%s' % sep) if sep else ''), flush=True)
