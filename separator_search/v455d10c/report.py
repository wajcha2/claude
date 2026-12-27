"""python3 report.py : summary of logs/v455_d10_s*_max*.log (done counts, hits, span<g lines, non-full V-stacks)"""
import glob, re, ast
tot = {}; hits = []; low = []; nonfull = []; secs = 0.0
for f in sorted(glob.glob('logs/v455_d10_s*_max*.log')):
    k = f.split('_s')[1].split('_')[0]
    for l in open(f):
        if not l.startswith('lam='): continue
        m = re.match(r'lam=(.*) g=(\d+) dims=(\(.*?\))  (.*)  span=([\d,]+) cost=\S+ \(([\d.]+)s\)', l)
        if not m: print('??', l[:100]); continue
        lam, g, dims, body, span, t = m.groups(); g = int(g); dims = ast.literal_eval(dims)
        tot[k] = tot.get(k, 0) + 1; secs += float(t)
        if '***' in l: hits.append(l.strip())
        if any(int(x) != g for x in span.split(',')): low.append(l.strip()[:200])
        for tok in body.split():
            if tok[0] != 'V': continue
            dn = int(tok[1]) - 1; a, b = map(int, tok.split(':')[1].split('/'))
            n1 = dims[dn]; n23 = dims[(dn + 1) % 3] * dims[(dn + 2) % 3]
            if b < min(g * n1, n23): nonfull.append((lam, g, dims, tok, min(g * n1, n23)))
print('done per slice:', tot, 'total', sum(tot.values()), 'core-h %.1f' % (secs / 3600))
print('HITS:', len(hits)); [print(h) for h in hits]
print('span<g:', len(low)); [print(h) for h in low]
print('non-full V-stacks (rank-9 value below min(g n1, n23)):', len(nonfull))
for x in sorted(nonfull, key=lambda x: x[4] - int(x[3].split('/')[1]), reverse=True)[:40]: print(' ', x)
