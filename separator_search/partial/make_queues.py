"""build the work queues (ONLY files with per-component spec) from candidates.json"""
import json, collections, sys
from parse_logs import refine
C = json.load(open('candidates.json'))
stages = collections.defaultdict(list)    # (fmt, d, sat) -> {lam: [specs], est}
for key, v in C.items():
    per = {}
    for x in v:
        keep, sat, cap = refine(x, None)
        if not keep: continue
        fmt, d, lam, g, dims, t, S, gv, sv, st, tm = x
        if S == 'V' and sv is None and d == 9:
            # 455 d9 V never computed: estimate by size; tm = noV time
            n1 = dims[t]; n23 = dims[(t + 1) % 3] * dims[(t + 2) % 3]
            tm = (tm or 1e4) * min(g * n1, n23) / max(1, min(n1, n23)) / 3
        if d == 9: lam9 = (lam, S)
        else: lam9 = lam
        e = per.setdefault(lam9, {'spec': [], 'est': 0.0, 'sat': False, 'fmt': fmt, 'd': d, 'Vmiss': False})
        e['spec'].append('%s%d' % (S, t + 1)); e['est'] += (tm or 1e4) / 3; e['sat'] |= bool(sat)
        e['Vmiss'] |= (sv is None)
    for lam, e in per.items():
        if isinstance(lam, tuple): lam = lam[0]
        stages[(e['fmt'], e['d'], e['sat'], e['Vmiss'])].append((e['est'], lam, e['spec']))
for k in sorted(stages):
    L = sorted(stages[k])
    fn = 'q_%s_d%d_%s%s.txt' % (k[0], k[1], 'sat' if k[2] else 'rest', '_Vmiss' if k[3] else '')
    with open(fn, 'w') as f:
        for est, lam, spec in L:
            f.write('%s\t%s\n' % (lam, ' '.join(spec)))
    print(fn, len(L), 'est %.1f h' % (sum(x[0] for x in L) / 3600), 'max %.0f s' % max(x[0] for x in L))
