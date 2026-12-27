"""python3 report.py [logdir]: summary of the V455_d10 logs (done per slice, hits, span<g, deficient directions)."""
import sys, re, glob, ast, os
L = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), 'logs')
done, hits, low, defi, secs = {}, [], [], [], 0.0
seen = set()
for fn in sorted(glob.glob(L + '/V455_d10_s*.log')):
    k = re.search(r'_s(\d+)_', fn).group(1)
    for l in open(fn):
        if not l.startswith('lam=') or 'NOT CHECKED' in l: continue
        lam = l.split(' g=')[0]
        if lam in seen: continue
        seen.add(lam); done[k] = done.get(k, 0) + 1
        g = int(re.search(r' g=(\d+)', l).group(1)); dims = ast.literal_eval(re.search(r'dims=(\([^)]*\))', l).group(1))
        secs += float(re.search(r'\(([\d.]+)s\)', l).group(1))
        if 'SEPARATES' in l: hits.append(l.strip())
        sp = re.search(r'span=([\d,]+)', l).group(1).split(',')
        if any(int(x) < g for x in sp): low.append(l.strip()[:200])
        for t, a, b in re.findall(r'V(\d):(\d+)/(\d+)', l):
            t = int(t) - 1; n1 = dims[t]; n23 = dims[(t + 1) % 3] * dims[(t + 2) % 3]; bd = min(g * n1, n23)
            if int(b) < bd: defi.append((bd - int(b), lam[4:], g, dims, 'V%d:%s/%s' % (t + 1, a, b), bd))
print('done per slice:', dict(sorted(done.items())), 'total', sum(done.values()), 'of 1832; core-h of finished components %.1f' % (secs / 3600))
print('HITS:', len(hits)); [print('  ' + h) for h in hits]
print('span<g lines:', len(low)); [print('  ' + h) for h in low]
print('directions below the bound min(g n1, n23) with equal ranks: %d (largest deficits first)' % len(defi))
for x in sorted(defi, reverse=True)[:int(os.environ.get('NDEF', '40'))]:
    print('  %s g=%d dims=%s %s bound %d' % x[1:])
