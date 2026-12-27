"""Group deficient d=12 455 flattenings (w455d12 sweep logs) by shared target (family B) and shared source (family A)."""
import sys, re, ast, collections, json
logs = sys.argv[1:]
comp = {}   # lam -> dict(g, dims, flats{(kind,t):(a,b,bound)}, time)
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
def tgt(lam, t): return tuple(lam[s] for s in range(3) if s != t)
B = collections.defaultdict(list); A = collections.defaultdict(list)
for lam, c in comp.items():
    for (k, t), (a, b, bd) in c['fl'].items():
        if b < bd:
            B[(t, tgt(lam, t))].append((lam[t], k, b, bd, c['g'], c['dims'][t], c['time']))
            A[(t, lam[t])].append((tgt(lam, t), k, b, bd, c['g'], c['dims'][(t+1)%3]*c['dims'][(t+2)%3], c['time']))
def show(G, name, capidx):
    out = []
    for key, mem in G.items():
        srcs = sorted({m[0] for m in mem})
        if len(srcs) < 2: continue
        best = {}
        for m in mem: best[m[0]] = max(best.get(m[0], (0,)), (m[2],) + m)
        tot = sum(v[0] for v in best.values())
        out.append((key, srcs, tot, mem, sum(m[6] for m in mem)))
    print('### %s: %d groups with >=2 distinct members' % (name, len(out)))
    for key, srcs, tot, mem, tm in sorted(out, key=lambda x: x[4]):
        print(key, 'members', len(srcs), 'sum rank', tot, 'time~%.0fs' % tm)
        for m in mem: print('    ', m[:6])
    return out
b = show(B, 'family B (shared target, dir t)', None)
a = show(A, 'family A (shared source, dir t)', None)
