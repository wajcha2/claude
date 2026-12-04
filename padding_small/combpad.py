"""Padded tests with combined isotypic flattenings (combflat.Context on custom tensors).
usage: python3 combpad.py TOOL   (see TOOLS)"""
import sys, json, time
sys.path.insert(0, '/home/user/repo/isotypic_flattenings/combined'); sys.path.insert(0, '/home/user/repo/isotypic_flattenings')
import numpy as np
import combflat
from combflat import Context
from padlib import rand_factors, embed, pad_terms, stack
p = combflat.p

TOOLS = {
  # name: (big n, d, dirn, rows [(lam,k)], cols [((mu,nu),l)], known profile)
  'c4d6': (4, 6, 0, [((5,1),1), ((4,2),1), ((4,1,1),1)], [(((3,2,1),(2,2,2)),1)], '316|320 at r=6|7'),
  'c5d5B': (5, 5, 0, [((3,2),1), ((5,),1)], [(((2,1,1,1),(2,1,1,1)),1)], '232|252 at r=7|8'),
}

def main(tool, cases, seed=1):
    n, d, dirn, rows, cols, known = TOOLS[tool]
    big = (n, n, n)
    tens = {}; meta = {}
    rng = np.random.default_rng([seed, 99])
    lab = 0
    def add(F, info):
        nonlocal lab
        lab += 1; tens[lab] = F; meta[lab] = info; return lab
    for (small, r, k, mode) in cases:
        for rr in (r, r + 1):
            X = pad_terms(rng, k, small, big, mode)
            add(stack(embed(rand_factors(rng, rr, small), big), X), dict(small=small, r=rr, k=k, mode=mode))
    refs = sorted({r + k for (_, r, k, _) in cases} | {r + k + 1 for (_, r, k, _) in cases})
    for s in refs:
        add(rand_factors(rng, s, big), dict(generic=s))
    gl = max(l for l in tens if meta[l].get('generic') == refs[-1])
    labels = [l for l in tens if l != gl] + [gl]          # rhi = generic tensor (used to pick fillings)
    ctx = Context(n, d, [1, 2], seed=5, dirn=dirn, cache=None, verbose=False)
    ctx.ranks = labels; ctx.rhi = gl
    ctx.vecs = {l: tuple(np.asarray(tens[l][t], dtype=np.int64) for t in ctx.perm) for l in labels}
    ctx._vm = {}
    t0 = time.time()
    rk, exact = ctx.block_rank(rows, cols)
    res = dict(zip(labels, rk))
    out = dict(tool=tool, known=known, exact=exact, secs=round(time.time() - t0, 1),
               ref={meta[l]['generic']: res[l] for l in labels if 'generic' in meta[l]}, cases=[])
    for (small, r, k, mode) in cases:
        a = [l for l in labels if meta[l].get('small') == small and meta[l].get('k') == k and meta[l].get('mode') == mode]
        va = {meta[l]['r']: res[l] for l in a}
        sref = out['ref'][r + k]
        out['cases'].append(dict(small=small, r=r, k=k, mode=mode, padded={r: va[r], r + 1: va[r + 1]},
                                 sigma_ref=sref, separates=va[r + 1] > sref))
    print(json.dumps(out)); sys.stdout.flush()

if __name__ == '__main__':
    tool = sys.argv[1]
    n = TOOLS[tool][0]
    target = {'c4d6': 6, 'c5d5B': 7}[tool]
    cases = []
    for small, rnat in [((3,3,3),4), ((3,3,4),4), ((3,4,4),5), ((4,4,4),6), ((4,4,3),5), ((4,3,3),4)]:
        if any(s > n for s in small): continue
        for r in range(1, rnat + 1):
            k = target - r
            if k < 0 or k > 3: continue
            for mode in (['gen', 'in', 'out'] if k > 0 else ['gen']):
                if mode == 'out' and any(n - s < k and n > s for s in small): continue
                cases.append((small, r, k, mode))
    main(tool, cases, seed=int(sys.argv[2]) if len(sys.argv) > 2 else 1)
