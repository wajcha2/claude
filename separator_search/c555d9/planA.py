import json, collections, re, glob, ast, sys
L = json.load(open('/home/user/c555d9/all_lines.json'))
T = lambda x: tuple(map(tuple, x))
# timings per component
tim = {}
pat = re.compile(r'^lam=(\(\(.*?\)\)) .*\(([\d.]+)s\)\s*$')
for f in sys.argv[1:]:
    for l in open(f, errors='ignore'):
        m = pat.match(l)
        if m: tim[ast.literal_eval(m.group(1))] = max(tim.get(ast.literal_eval(m.group(1)), 0), float(m.group(2)))
A = collections.defaultdict(dict)
for x in L:
    if x['typ'] not in ('g', 'H'): continue
    src, tgt = tuple(x['src']), T(x['tgt'])
    A[src].setdefault(tgt, {})[x['typ']] = (x['r9'], x['r10'], x['nk'], x['no'], x['g'], T(x['lam']))
plan = {}
for src in A:
    defs = []
    for tgt, d in A[src].items():
        gl = d.get('g'); hl = d.get('H', gl)
        n1 = (gl or hl)[2]
        if (gl and gl[1] < n1) or (hl and hl[1] < n1):
            t = tim.get((hl or gl)[5], 0)
            defs.append((tgt, gl[1] if gl else None, hl[1] if hl else None, (gl or hl)[4], t))
    if defs:
        plan[src] = defs
        print(src, 'n1=%d' % n1, 'deficient targets %d' % len(defs), 'est. sweep time (all dirs) %.0f min' % (sum(t for *_, t in defs) / 60))
        for tg, a, b, g, t in sorted(defs, key=lambda z: z[2] or z[1]):
            print('    %s|%s g=%d gen=%s H=%s  t=%.0fs' % (''.join(map(str, tg[0])), ''.join(map(str, tg[1])), g, a, b, t))
json.dump({''.join(map(str, s)): [['|'.join(''.join(map(str, p)) for p in tg), a, b, g, t] for tg, a, b, g, t in v] for s, v in plan.items()}, open('/home/user/c555d9/planA.json', 'w'))
