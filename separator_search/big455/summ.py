"""summary of bigscan logs: python3 summ.py log..."""
import sys, re
for f in sys.argv[1:]:
    L = open(f).read().splitlines()
    comps = len({l.split(' DONE')[0] for l in L if l.startswith('#END')})
    seen = set(); fl = []
    for l in L:
        if ' ranks q=' not in l: continue
        k = re.sub(r'\(\d+s\)', '', l)
        if k in seen: continue
        seen.add(k); fl.append(l)
    full = sum(1 for l in fl if 'q+1=-' in l)
    hits = [l for l in fl if 'SEPARATES' in l]
    spec = []
    for l in fl:
        m = re.search(r'q=(\d+) q\+1=(\d+) gen=(\d+)', l)
        if m and int(m.group(1)) < int(m.group(3)): spec.append(l)
    maxS = max((int(re.search(r'S=\w+ (\d+)x', l).group(1)) for l in fl), default=0)
    print('%s: %d components done, %d flattenings (%d full at q, %d deficient with q=q+1), max small side %d, hits %d, Y-special (q=q+1<gen) %d' % (
        f, comps, len(fl), full, len(fl) - full - len(hits), maxS, len(hits), len(spec)))
    for l in hits: print('  HIT', l[:250])
    for l in spec[:20]: print('  SPECIAL', l[:250])
