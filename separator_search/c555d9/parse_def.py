"""collect all 555 d=9 single-component results (sweep logs) and list deficient flattenings."""
import re, sys, glob, ast, json
files = sys.argv[1:]
res = {}   # lam -> dict(dims, g, vals{token:(a,b)})
pat = re.compile(r'^lam=(\(\(.*?\)\)) g=(\d+) dims=(\([^)]*\))\s+(.*)$')
for f in files:
    for l in open(f, errors='ignore'):
        m = pat.match(l)
        if not m: continue
        lam = ast.literal_eval(m.group(1)); g = int(m.group(2)); dims = ast.literal_eval(m.group(3))
        e = res.setdefault(lam, {'g': g, 'dims': dims, 'v': {}})
        for t in re.findall(r'([gHVs])(\d):(\d+)/(\d+)', m.group(4)):
            e['v'][t[0] + t[1]] = (int(t[2]), int(t[3]))
out = []
for lam, e in res.items():
    g, dims = e['g'], e['dims']
    for k in range(3):
        o = [i for i in range(3) if i != k]
        nk, no = dims[k], dims[o[0]] * dims[o[1]]
        for typ, bound in (('g', min(nk, no)), ('H', min(nk, g * no)), ('V', min(g * nk, no))):
            v = e['v'].get('%s%d' % (typ, k + 1))
            if v is None: continue
            out.append(dict(lam=lam, g=g, dims=dims, dir=k, typ=typ, r9=v[0], r10=v[1], bound=bound,
                            src=lam[k], tgt=(lam[o[0]], lam[o[1]]), nk=nk, no=no))
json.dump([dict(x, lam=[list(a) for a in x['lam']], src=list(x['src']), tgt=[list(a) for a in x['tgt']]) for x in out], open('all_lines.json', 'w'))
dfc = [x for x in out if x['r10'] < x['bound']]
sep = [x for x in out if x['r9'] < x['r10']]
print('components', len(res), 'lines', len(out), 'deficient', len(dfc), 'separating', len(sep))
