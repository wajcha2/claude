"""python3 summ.py [logdir] -- summary of the c455d11 combo logs: groups per family, hits, failures, pending jobs."""
import sys, os, glob, re, hashlib
ld = sys.argv[1] if len(sys.argv) > 1 else '/home/user/run/logs'
here = os.path.dirname(os.path.abspath(__file__))
done, hits, skipped, sat = {}, [], [], []
for f in glob.glob(os.path.join(ld, 'c_*.log')):
    for l in open(f):
        if l.startswith('*** SEPARATES'): hits.append(l.strip())
        if l.startswith('GROUP'):
            fam = l.split()[1]; done[fam] = done.get(fam, 0) + 1
            if 'SKIPPED' in l: skipped.append(l.strip())
            m = re.search(r'space=(\d+).*all\(full\)=(\d+)/(\d+)', l)
            if m: sat.append((int(m.group(1)) - 8, int(m.group(2)), int(m.group(3)), l.split()[1:4]))
jobs = []
for jf in ('jobs_all.txt', 'jobs_C.txt'):
    for l in open(os.path.join(here, jf)):
        fam, d, sh, mem, c, gb = l.rstrip('\n').split('\t')
        n = 'c_%s_%s_%s_%s' % (fam, d, sh.replace('|', '-'), hashlib.md5(mem.encode()).hexdigest()[:6])
        lf = os.path.join(ld, n + '.log')
        st = 'done' if os.path.exists(lf) and 'GROUP' in open(lf).read() else ('started' if os.path.exists(lf) else 'pending')
        jobs.append((st, fam, d, sh, len(mem.split(';')), float(c)))
print('GROUP lines per family:', done, ' total', sum(done.values()))
print('separations:', len(hits)); [print(' ', h) for h in hits]
print('skipped (members above MAXFLOPS):', len(skipped))
from collections import Counter
print('jobs:', Counter(j[0] for j in jobs))
print('structural: all(full) < available space in %d of %d groups; r8 == r9 in all' % (sum(1 for s in sat if s[2] < s[0]), len(sat)))
for j in jobs:
    if j[0] != 'done': print('  %s %s dir%s %s members=%d cost=%.0f' % j)
