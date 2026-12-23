"""python3 summarize.py logs/<tag>*.log : directions done, directions with tensor-independent drop points, hits."""
import sys, re, glob
files = sorted(set(f for a in sys.argv[1:] for f in glob.glob(a)))
seen = {}
for f in files:
    for l in open(f):
        if l.startswith('lam='):
            seen[l.split(' g=')[0]] = l.rstrip()
drop = [l for l in seen.values() if re.search(r' g[1-9]\d*\[', l)]
hits = [l for l in seen.values() if 'SEPARATES' in l]
err = [l for l in seen.values() if 'ERROR' in l or 'NOT CHECKED' in l]
print('directions %d, with tensor-independent drop points %d, hits %d, errors/unchecked %d' % (len(seen), len(drop), len(hits), len(err)))
for l in drop:
    m = re.search(r'lines=(\S+)', l)
    print('  ', l.split(' n1=')[0], l.split(' gen=')[1].split(' ')[0], m.group(1)[:120] if m else '')
for l in hits + err:
    print('!!', l[:300])
