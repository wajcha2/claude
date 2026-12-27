import json, collections
L = json.load(open('all_lines.json'))
T = lambda x: tuple(map(tuple, x))
f = lambda p: ''.join(map(str, p))
B = collections.defaultdict(dict)
for x in L:
    if x['typ'] not in ('g', 'V'): continue
    if x['r10'] < x['bound']:
        B[T(x['tgt'])].setdefault(tuple(x['src']), {})[x['typ']] = (x['r10'], x['bound'], x['nk'], x['g'], x['no'])
rows = []
for tgt, d in B.items():
    if len(d) < 2: continue
    n23 = list(d.values())[0][list(list(d.values())[0])[0]][4]
    cap = sum(v[list(v)[0]][2] * v[list(v)[0]][3] for v in d.values())
    # pattern:3 sources (lam1>=6) only -> done before (d9_pat3_555 bmax 4000)
    new = any(s[0] <= 5 for s in d)
    size = min(n23, cap)
    sumr = sum(max(w[0] for w in v.values()) for v in d.values())
    rows.append((size, tgt, d, n23, cap, sumr, new))
rows.sort(key=lambda r: r[0])
lines = []
for size, tgt, d, n23, cap, sumr, new in rows:
    tag = '%s|%s' % (f(tgt[0]), f(tgt[1]))
    if not new and size <= 4000: continue
    print('%-22s size=%6d n23=%6d sum g n1=%6d sum ranks=%6d members=%d' % (tag, size, n23, cap, sumr, len(d)))
    srcs = ';'.join(sorted(f(s) for s in d))
    lines.append('B_%s | 5 9 9,10 --fam B --aux 1 --sources %s --only-mn %s --exhaust 14 --bmax 20000' % (tag.replace('|', '_'), srcs, tag))
open('jobsB.txt', 'w').write('\n'.join(lines) + '\n')
print(len(lines))
