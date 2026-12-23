"""python3 report.py : rewrite the progress section of STATUS.md from logs/ (counts, hits, span<g, unsaturated directions)"""
import re, glob, os, time, ast
here = os.path.dirname(os.path.abspath(__file__))
rows = {}
for f in sorted(glob.glob(here + '/logs/d9V_s*_max*.log')):
    k = int(re.search(r'_s(\d+)_', f).group(1))
    for l in open(f):
        if l.startswith('lam='):
            rows[l.split(' g=')[0]] = (k, l)
out = []
per = {}
hits, low, unsat, secs = [], [], [], 0.0
for key, (k, l) in rows.items():
    lam = ast.literal_eval(key[4:]); g = int(re.search(r' g=(\d+)', l).group(1))
    dims = ast.literal_eval(re.search(r'dims=(\([^)]*\))', l).group(1))
    t = float(re.search(r'\(([\d.]+)s\)', l).group(1)); secs += t
    per.setdefault(k, [0, 0.0]); per[k][0] += 1; per[k][1] += t
    if 'SEPARATES' in l: hits.append(l.strip())
    sp = [int(x) for x in re.search(r'span=([\d,]+)', l).group(1).split(',')]
    vs = {int(a): (int(b), int(c)) for a, b, c in re.findall(r'V(\d):(\d+)/(\d+)', l)}
    for dn, (a, b) in vs.items():
        n1 = dims[dn - 1]; n23 = 1
        for i in range(3):
            if i != dn - 1: n23 *= dims[i]
        bound = min(g * n1, n23)
        if sp[dn - 1] < g and a < bound:
            low.append((lam, g, dn, sp[dn - 1], a, b, bound))
        elif a < bound or b < bound:
            unsat.append((bound - a, lam, g, dims, dn, a, b, bound))
out.append('## Progress (%s UTC)' % time.strftime('%Y-%m-%d %H:%M', time.gmtime()))
out.append('| slice | components done (of ~191) | sum of times (h) |\n|---|---|---|')
for k in sorted(per): out.append('| %d | %d | %.2f |' % (k, per[k][0], per[k][1] / 3600))
out.append('| all | %d | %.2f |' % (len(rows), secs / 3600))
out.append('\n## Hits\n' + ('\n'.join(hits) if hits else 'None: every V-stack has the same rank on the rank-8 and rank-9 tensors.'))
out.append('\n## Directions with span < g and unsaturated rank (NOT DONE, to redo with more tries): %d' % len(low))
for x in low: out.append('* %s g=%d dir %d span %d V %d/%d bound %d' % x)
out.append('\n## Unsaturated directions (V-stack rank below min(g n1, n23), equal on both tensors): %d of %d directions' % (len(unsat), 3 * len(rows)))
out.append('Rank deficit = bound - rank; the 40 smallest deficits (closest to full rank) and nothing else are listed.')
out.append('| lam | g | dims | dir | V r8/r9 | bound | deficit |\n|---|---|---|---|---|---|---|')
for dfc, lam, g, dims, dn, a, b, bound in sorted(unsat, key=lambda x: (x[0], str(x[1])))[:40]:
    out.append('| %s | %d | %s | %d | %d/%d | %d | %d |' % (lam, g, dims, dn, a, b, bound, dfc))
s = open(here + '/STATUS.md').read().split('## Progress')[0]
open(here + '/STATUS.md', 'w').write(s + '\n'.join(out) + '\n')
print('\n'.join(out[:8])); print(len(low), 'low-span;', len(unsat), 'unsaturated')
