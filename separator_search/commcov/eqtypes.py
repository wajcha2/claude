import sys
sys.path.insert(0, '../../isotypic_flattenings')
from isoflat import partitions
d, minL, minM = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
out = []
for a in partitions(2 * d):
    if len(a) > 4 or a[0] > d or len(a) < minL: continue
    for b in partitions(d):
        if len(b) > 5 or len(b) < minM: continue
        for c in partitions(d):
            if len(c) > 5 or len(c) < minM or b > c: continue
            out.append('%s|%s|%s' % (','.join(map(str, a)), ','.join(map(str, b)), ','.join(map(str, c))))
print(' '.join('"%s"' % t for t in out))
