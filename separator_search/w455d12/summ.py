"""python3 summ.py logs/noV_results.log [logs/V_results.log]: counts, deficient flattenings (rank below both dimensions), unequal ranks."""
import sys, re, ast
for f in sys.argv[1:]:
    seen = {}; skip = set()
    for l in open(f):
        if not l.startswith('lam='): continue
        lam = l[4:].split(' g=')[0]
        if 'NOT CHECKED' in l: skip.add(lam); continue
        seen[lam] = l
    skip -= set(seen)
    ndef = nfl = nsep = 0; deff = []
    for lam, l in seen.items():
        g = int(re.search(r' g=(\d+)', l).group(1)); dims = ast.literal_eval(re.search(r'dims=(\([^)]*\))', l).group(1))
        for k, t, a, b in re.findall(r'\b([gHV])(\d):(\d+)/(\d+)', l):
            t = int(t) - 1; a = int(a); b = int(b); n1 = dims[t]; n23 = dims[(t+1) % 3] * dims[(t+2) % 3]
            bound = {'g': min(n1, n23), 'H': min(n1, g*n23), 'V': min(g*n1, n23)}[k]
            nfl += 1
            if a != b: nsep += 1; print('UNEQUAL', l.strip())
            if b < bound: ndef += 1; deff.append((b / bound, '%s %s%d %d/%d bound %d' % (lam, k, t+1, a, b, bound)))
    print('%s: %d components done, %d skipped (MAXFLOPS), %d flattenings, %d unequal, %d deficient' % (f, len(seen), len(skip), nfl, nsep, ndef))
    for x in sorted(deff, reverse=True)[:8]: print('  nearest-to-full deficient: %.4f %s' % x)
