import sys, json, itertools
from padlib import *
from math import comb

def gen_rank(d):
    a,b,c = d; import math
    # upper bound for scanning
    return min(a*b, b*c, a*c, math.ceil(a*b*c/(a+b+c-2))) + 1

def tools(big):
    out = []
    for dirn in range(3):
        n = big[dirn]
        for pp in range(1, (n - 1)//2 + 1 if n > 2 else 1):
            for m in range(2*pp + 1, n + 1):
                out.append((dirn, pp, m))
    out.append(('flat', 0, 0))
    return out

def flatrank(T, dirn):
    T = np.moveaxis(T, dirn, 0); return modrank(T.reshape(T.shape[0], -1) % p)

def ev(T, tool, seed):
    dirn, pp, m = tool
    if dirn == 'flat':
        return max(flatrank(T, t) for t in range(3))
    return koszul(T, pp, m, np.random.default_rng(seed), dirn)

def run(small, big, k, mode, seed=1):
    rng = np.random.default_rng([seed, k, ["in","out","gen"].index(mode)] + list(small) + list(big))
    res = {}
    R = gen_rank(small)
    for tool in tools(big):
        best = 0
        for r in range(1, R + 1):
            # max rank on sigma_{r+k}(big): generic rank r+k tensor in big format
            ref = max(ev(dense(rand_factors(rng, r + k, big)), tool, 7) for _ in range(2))
            X = pad_terms(rng, k, small, big, mode)
            T1 = dense(stack(embed(rand_factors(rng, r + 1, small), big), X))
            v = ev(T1, tool, 7)
            if v > ref:
                best = r
        res[str(tool)] = best
    return res

if __name__ == '__main__':
    out = []
    smalls = [(3,3,3), (3,3,4), (3,4,4), (4,4,4)]
    bigs = [(4,4,4), (5,5,5), (6,6,6)]
    for small in smalls:
        nat = run(small, small, 0, 'gen')
        rec = dict(small=small, big=small, k=0, mode='native', best=max(nat.values()), per=nat)
        print(json.dumps(rec)); sys.stdout.flush(); out.append(rec)
        for big in bigs:
            if any(s > b for s, b in zip(small, big)): continue
            for k in range(0, 4):
                for mode in (['gen'] if k == 0 else ['in', 'out', 'gen']):
                    res = run(small, big, k, mode)
                    rec = dict(small=small, big=big, k=k, mode=mode, best=max(res.values()),
                               tool=max(res, key=res.get))
                    print(json.dumps(rec)); sys.stdout.flush(); out.append(rec)
