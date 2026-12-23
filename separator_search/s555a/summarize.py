"""python3 summarize.py <logdir>: coverage of slices k=0,2,4,6 and rank-deficient (non-saturated) profiles."""
import sys, glob, re, ast
logdir = sys.argv[1]
want = set()
for k in (0, 2, 4, 6):
    want |= {l.strip() for l in open('../s555_common/only_d9_new_k%d.txt' % k) if l.strip()}
full, nov, defer, sep, deficient = {}, {}, {}, [], []
for f in sorted(glob.glob(logdir + '/d9*_k*_part*.log')):
    for l in open(f):
        if not l.startswith('lam='): continue
        lam = l[4:].split(' g=')[0]
        if 'NOT CHECKED' in l: defer[lam] = l; continue
        if 'SEPARATES' in l: sep.append(l)
        (full if ('/d9_k' in f or '/d9V_k' in f) else nov)[lam] = l
        m = re.search(r'g=(\d+) dims=\(([^)]*)\)\s+(.*?)\s+span=', l)
        g = int(m.group(1)); dims = [int(x) for x in m.group(2).split(',')]
        for tok in m.group(3).split():
            t, v = tok.split(':'); a, b = (int(x) for x in v.split('/'))
            if t[0] in 'sx': continue
            d = int(t[1]) - 1; n1 = dims[d]; n23 = dims[(d + 1) % 3] * dims[(d + 2) % 3]
            bound = {'g': min(n1, n23), 'H': min(n1, g * n23), 'V': min(g * n1, n23)}[t[0]]
            if a < bound: deficient.append((bound - a, t, a, b, bound, g, tuple(dims), lam))
nov = {k: v for k, v in nov.items() if k not in full}
defer = {k: v for k, v in defer.items() if k not in full and k not in nov}
print('slices 0,2,4,6: %d components; gN+HN+VN done: %d; gN+HN done: %d; deferred (MAXFLOPS): %d; untouched: %d'
      % (len(want), len(full), len(nov), len(defer), len(want - set(full) - set(nov) - set(defer))))
print('SEPARATES lines: %d' % len(sep))
for l in sep: print('  ', l.strip())
print('rank-deficient profiles (rank on r=9 below the a-priori bound; r=9/r=10 equal unless SEPARATES): %d' % len(deficient))
print('| type | r9/r10 | bound | g | dims | lam |\n|---|---|---|---|---|---|')
for gap, t, a, b, bound, g, dims, lam in sorted(deficient, key=lambda x: (x[1][0], -x[4])):
    print('| %s | %d/%d | %d | %d | %s | %s |' % (t, a, b, bound, g, dims, lam.replace(' ', '')))
print('\ndeferred (one flattening above MAXFLOPS=5e11):')
for lam in sorted(defer): print('  ', lam)
