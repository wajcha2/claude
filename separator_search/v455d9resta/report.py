"""python3 report.py : summary of logs/ (run sync.sh first): counts, hits, span<g, unsaturated directions (smallest deficits)"""
import re, glob, os, ast
here = os.path.dirname(os.path.abspath(__file__))
rows = {}
for f in sorted(glob.glob(here + '/logs/d9V_w*.log')):
    for l in open(f):
        if l.startswith('lam='): rows[l.split(' g=')[0]] = l
hits, low, unsat, secs, nd = [], [], [], 0.0, 0
for key, l in rows.items():
    lam = ast.literal_eval(key[4:]); g = int(re.search(r' g=(\d+)', l).group(1))
    dims = ast.literal_eval(re.search(r'dims=(\([^)]*\))', l).group(1))
    secs += float(re.search(r'\(([\d.]+)s\)', l).group(1))
    if 'SEPARATES' in l: hits.append(l.strip())
    sp = [int(x) for x in re.search(r'span=([\d,]+)', l).group(1).split(',')]
    for a, b, c in re.findall(r'V(\d):(\d+)/(\d+)', l):
        dn, a, b = int(a), int(b), int(c); nd += 1
        n1 = dims[dn - 1]; n23 = 1
        for i in range(3):
            if i != dn - 1: n23 *= dims[i]
        bound = min(g * n1, n23)
        if sp[dn - 1] < g and a < bound: low.append((lam, g, dn, sp[dn - 1], a, b, bound))
        elif a < bound or b < bound: unsat.append((bound - a, lam, g, dims, dn, a, b, bound))
print('components done: %d of 594, sum of component times %.1f h' % (len(rows), secs / 3600))
print('HITS: %d' % len(hits)); [print(h) for h in hits]
print('span<g and unsaturated (not done): %d' % len(low)); [print(x) for x in low]
print('unsaturated directions (equal ranks at r=8/9 below the bound min(g n1, n23)): %d of %d' % (len(unsat), nd))
print('| lam | g | dims | dir | V r8/r9 | bound | deficit |\n|---|---|---|---|---|---|---|')
for dfc, lam, g, dims, dn, a, b, bound in sorted(unsat, key=lambda x: (x[0], str(x[1])))[:40]:
    print('| %s | %d | %s | %d | %d/%d | %d | %d |' % (lam, g, dims, dn, a, b, bound, dfc))
