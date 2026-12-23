"""coverage per queue: items in the queue (base file) vs components with a result line (any chunk/pass)"""
import glob, os, re
RUN = os.environ.get('LOGS', '/home/user/partial_run/logs')
for q in sorted(glob.glob('q_*.txt')):
    if re.search(r'\.c\d\.txt$', q): continue
    base = q[:-4]
    items = [l.split('\t')[0] for l in open(q) if l.strip()]
    done = set()
    for lf in glob.glob('%s/%s_w*.log' % (RUN, base)) + glob.glob('%s/%s.c*_w*.log' % (RUN, base)):
        for l in open(lf):
            if l.startswith('lam='): done.add(l.split(' g=')[0][4:].replace(' ', ''))
    n = sum(1 for x in items if x.replace(' ', '') in done)
    print('%-26s %4d / %4d done' % (base, n, len(items)))
