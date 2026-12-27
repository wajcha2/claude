import sys, json
sys.path.insert(0, '/home/user/xi/isotypic_flattenings/combined'); sys.path.insert(0, '/home/user/xi/isotypic_flattenings')
from combflat import Context
f = lambda p: ''.join(map(str, p))
P = json.load(open('planA.json'))
lines = []
for s in ['711', '621', '531', '54', '72', '63', '81', '6111', '441', '522', '9', '5211', '4311', '432']:
    lam = tuple(int(c) for c in s)
    ctx = Context((5, 5, 5), 9, [9, 10], only_sources=[lam], verbose=False)
    n1 = ctx.n1(lam)
    small = [mn for mn in ctx.targets if ctx.g[(lam,) + mn] * ctx.n23(mn) < n1]
    meas = {x[0] for x in P.get(s, [])}
    mem = set('%s|%s' % (f(a), f(b)) for a, b in small) | meas
    tot = sum(ctx.g[(lam,) + mn] * ctx.n23(mn) for mn in small)
    print(s, 'n1', n1, 'targets', len(ctx.targets), 'small', len(small), 'sum g n23 small', tot, 'members', len(mem))
    lines.append('A2_%s | 5 9 9,10 --fam A --key %s --members %s' % (s, s, ';'.join(sorted(mem))))
open('jobsA2.txt', 'w').write('\n'.join(lines) + '\n')
