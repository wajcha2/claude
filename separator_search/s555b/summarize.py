"""python3 summarize.py : table of finished components from logs/k*_{new,promV}.log; flags flattenings whose rank is
below the trivial bound (deficient) -- these are the candidates where a separation could show up."""
import glob, re, os
here = os.path.dirname(os.path.abspath(__file__))
n = hits = 0; defi = []; tmax = 0
for lf in sorted(glob.glob(os.path.join(here, 'logs', 'k*_*.log'))):
    for l in open(lf):
        if not l.startswith('lam=') or 'NOT CHECKED' in l: continue
        n += 1; hits += 'SEPARATES' in l
        lam = l[4:].split(' g=')[0]; g = int(re.search(r' g=(\d+)', l).group(1))
        dims = eval(re.search(r'dims=(\([^)]*\))', l).group(1))
        t = float(re.search(r'\(([\d.]+)s\)', l).group(1)); tmax = max(tmax, t)
        for kind, N, a, b in re.findall(r'([gHV])(\d):(\d+)/(\d+)', l):
            N = int(N) - 1; n1 = dims[N]; n23 = dims[(N + 1) % 3] * dims[(N + 2) % 3]
            bound = {'g': min(n1, n23), 'H': min(n1, g * n23), 'V': min(g * n1, n23)}[kind]
            if int(b) < bound or a != b:
                defi.append((lam, g, dims, '%s%d:%s/%s (bound %d)' % (kind, N + 1, a, b, bound)))
print('finished components: %d, separating: %d, longest %.0f s' % (n, hits, tmax))
print('flattenings below the trivial rank bound: %d' % len(defi))
for x in defi: print('  lam=%s g=%d dims=%s  %s' % x)
