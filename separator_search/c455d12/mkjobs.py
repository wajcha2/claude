"""jobs for c455d12: family B (shared target) and family A (shared source) combinations of deficient d=12 flattenings."""
import sys, re, ast, collections
sys.argv = [sys.argv[0]] + sys.argv[1:]
logs = sys.argv[1:]
comp = {}
for f in logs:
    for l in open(f):
        if not l.startswith('lam=') or 'NOT CHECKED' in l: continue
        lam = ast.literal_eval(l[4:].split(' g=')[0])
        g = int(re.search(r' g=(\d+)', l).group(1)); dims = ast.literal_eval(re.search(r'dims=(\([^)]*\))', l).group(1))
        tm = float(re.search(r'\(([\d.]+)s\)', l).group(1))
        c = comp.setdefault(lam, dict(g=g, dims=dims, fl={}, time=0.0)); c['time'] += tm
        for k, t, a, b in re.findall(r'\b([gHV])(\d):(\d+)/(\d+)', l):
            t = int(t) - 1; a = int(a); b = int(b); n1 = dims[t]; n23 = dims[(t+1) % 3] * dims[(t+2) % 3]
            bound = {'g': min(n1, n23), 'H': min(n1, g*n23), 'V': min(g*n1, n23)}[k]
            c['fl'][(k, t)] = (a, b, bound)
f = lambda lam: ('.'.join(map(str, lam)) + ('.' if len(lam) == 1 else '')) if max(lam) > 9 else ''.join(map(str, lam))
def tgt(lam, t): return tuple(lam[s] for s in range(3) if s != t)
B = collections.defaultdict(dict); A = collections.defaultdict(dict)
for lam, c in comp.items():
    for (k, t), (a, b, bd) in c['fl'].items():
        if b < bd:
            n23 = c['dims'][(t+1)%3]*c['dims'][(t+2)%3]
            e = B[(t, tgt(lam, t))].setdefault(lam[t], dict(H=0, g=c['g'], n1=c['dims'][t], n23=n23, time=c['time'] / 3))
            if k == 'H': e['H'] = c['g']
            e = A[(t, lam[t])].setdefault(tgt(lam, t), dict(H=0, g=c['g'], n1=c['dims'][t], n23=n23, time=c['time'] / 3))
            if k == 'H': e['H'] = c['g']
jobs = []
for (t, mn), mem in B.items():
    if len(mem) < 2: continue
    n23 = next(iter(mem.values()))['n23']; tm = sum(e['time'] for e in mem.values())
    auxes = [1] + sorted({e['H'] for e in mem.values() if e['H'] >= 2})[-1:]
    for aux in auxes:
        name = 'B_d%d_%s_%s_a%d' % (t, f(mn[0]), f(mn[1]), aux)
        jobs.append((tm * aux, name, '--dir %d --fam B --aux %d --allsub 6 --exhaust 14 --bmax 1000000 --sources "%s" --only-mn "%s|%s" --ncap %d'
                     % (t, aux, ';'.join(f(l) for l in sorted(mem)), f(mn[0]), f(mn[1]), aux * n23)))
for (t, lam), mem in A.items():
    if len(mem) < 2: continue
    tm = sum(e['time'] for e in mem.values()); cap = sum(e['g'] * e['n23'] for e in mem.values())
    name = 'A_d%d_%s' % (t, f(lam))
    jobs.append((tm, name, '--dir %d --fam A --aux 1 --allsub 6 --exhaust 14 --sources "%s" --only-lam "%s" --a-targets "%s" --ncap %d'
                 % (t, f(lam), f(lam), ';'.join('%s|%s' % (f(m[0]), f(m[1])) for m in sorted(mem)), cap)))
for tm, name, a in sorted(jobs):
    print('%s\t%.0f\t%s' % (name, tm, a))
