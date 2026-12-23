"""python3 make_lists.py   (run from isotypic_flattenings/)
Builds the ONLY lists for the 555 d=9 sweep of agents s555a / s555b (deterministic, no randomness):
  only_d9_new.txt        components with g>0 not in prom5_d9.txt and not in hwv5_d9_V_done.log (need gN+HN+VN: run WITHOUT noV)
  only_d9_promV.txt      components of prom5_d9.txt with g>=2 that have no V result in hwv5_d9_V_done.log (need VN only: VONLY=1)
  only_d9_new_k<k>.txt   slice k of only_d9_new.txt: position (in the order sorted by (max Weyl dim, g*prod-free cost, index)) mod 8 == k
  only_d9_promV_k<k>.txt same for the promV list
s555a takes k = 0,2,4,6; s555b takes k = 1,3,5,7.  Column list comps_d9.tsv: pos, k, list, g, dims, lam."""
import itertools, re, sys
sys.argv = ['x', '5', '9', '9,10']
from hwv import dim_schur
from isoflat import partitions, kronecker
n, d = 5, 9
prom = {tuple(tuple(x) for x in eval(l)) for l in open('prom5_d9.txt') if l.strip()}
vdone = set()
for l in open('hwv5_d9_V_done.log'):
    if l.startswith('lam=') and ' V1:' in l and 'NOT CHECKED' not in l:
        vdone.add(tuple(tuple(x) for x in eval(l[4:].split(' g=')[0])))
rows = []
for li, lam in enumerate(itertools.combinations_with_replacement(partitions(d, n), 3)):
    g = kronecker(*lam)
    if not g: continue
    dims = tuple(dim_schur(l, n) for l in lam)
    lam = tuple(tuple(x) for x in lam)
    if lam in prom:
        if g < 2 or lam in vdone: continue
        kind = 'promV'
    elif lam in vdone:
        continue
    else:
        kind = 'new'
    rows.append((max(dims), g * sum(dims), li, kind, g, dims, lam))
rows.sort()
out = {}
with open('../separator_search/s555_common/comps_d9.tsv', 'w') as f:
    cnt = {'new': 0, 'promV': 0}
    for mx, c, li, kind, g, dims, lam in rows:
        k = cnt[kind] % 8; cnt[kind] += 1
        f.write('%d\t%d\t%s\t%d\t%s\t%s\n' % (cnt[kind] - 1, k, kind, g, dims, lam))
        out.setdefault('only_d9_%s.txt' % kind, []).append(str(lam))
        out.setdefault('only_d9_%s_k%d.txt' % (kind, k), []).append(str(lam))
for fn, ls in out.items():
    open('../separator_search/s555_common/' + fn, 'w').write('\n'.join(ls) + '\n')
print(cnt, len(prom), len(vdone), len(prom & vdone))
