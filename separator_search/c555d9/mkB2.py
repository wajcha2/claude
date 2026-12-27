import sys
sys.path.insert(0, '/home/user/xi/isotypic_flattenings/combined'); sys.path.insert(0, '/home/user/xi/isotypic_flattenings')
from combflat import Context
f = lambda p: ''.join(map(str, p))
ctx = Context((5, 5, 5), 9, [9, 10], verbose=False)
rows = []
for mn in ctx.targets:
    if mn[0] > mn[1]: continue      # mirror-free (B <-> C symmetry)
    n23 = ctx.n23(mn)
    srcs = [l for l in ctx.sources if (l,) + mn in ctx.g]
    cap = sum(ctx.g[(l,) + mn] * ctx.n1(l) for l in srcs)
    if n23 <= 8000 and len(srcs) >= 2:
        rows.append((n23, mn, len(srcs), cap))
rows.sort()
lines = []
for n23, mn, k, cap in rows:
    print('%s|%s n23=%d sources=%d sum g n1=%d' % (f(mn[0]), f(mn[1]), n23, k, cap))
    lines.append('B2_%s_%s | 5 9 9,10 --fam B --key %s|%s --nodes 300000' % (f(mn[0]), f(mn[1]), f(mn[0]), f(mn[1])))
open('jobsB2.txt', 'w').write('\n'.join(lines) + '\n')

import json, collections
L = json.load(open('all_lines.json'))
T = lambda x: tuple(map(tuple, x))
meas = collections.defaultdict(dict)
for x in L:
    if x['typ'] in ('g', 'V'):
        tg = T(x['tgt']); tg = tg if tg[0] <= tg[1] else (tg[1], tg[0])
        d = meas[tg].setdefault(tuple(x['src']), {}); d[x['typ']] = x['r9']
out = []
for n23, mn, k, cap in rows:
    srcs = [l for l in ctx.sources if (l,) + mn in ctx.g]
    keep = []
    for l in srcs:
        g = ctx.g[(l,) + mn]
        m = meas[mn].get(l)
        top = None if m is None else m.get('V', m.get('g'))
        if top is not None and g == 1 and 'g' in m: top = m['g']
        if (top is not None and top < n23) or (top is None and g * ctx.n1(l) < n23):
            keep.append(l)
    if len(keep) >= 2:
        out.append('B2_%s_%s | 5 9 9,10 --fam B --key %s|%s --members %s --nodes 300000' % (f(mn[0]), f(mn[1]), f(mn[0]), f(mn[1]), ';'.join(f(l) for l in keep)))
        print('B2 %s|%s n23=%d keep %d of %d: %s' % (f(mn[0]), f(mn[1]), n23, len(keep), len(srcs), ' '.join(f(l) for l in keep)))
open('jobsB2.txt', 'w').write('\n'.join(out) + '\n')
