"""summarize big.py climb logs: comps done, flattenings, separations (rank increases between consecutive r), non-full."""
import sys, json, re, glob
fl = 0; comps = 0; seps = []; nonfull = {}
for f in sys.argv[1:]:
    for l in open(f):
        if l.startswith('#END'): comps += 1
        if ' ranks ' not in l: continue
        fl += 1
        m = re.search(r' (\d+)x(\d+) ranks (\{.*?\})', l); full = min(int(m.group(1)), int(m.group(2)))
        rk = json.loads(m.group(3)); key = l.split(' ranks ')[0]
        rs = sorted(int(k) for k in rk if k.isdigit())
        if any(rk[str(a)] < rk[str(b)] for a, b in zip(rs, rs[1:])): seps.append(l.strip())
        elif rk[str(rs[0])] < full: nonfull[key] = (full, rk)
print('components done %d, flattenings %d' % (comps, fl))
print('separations:'); [print('  ' + s) for s in seps]
print('non-full constant (structural) deficits: %d' % len(nonfull))
