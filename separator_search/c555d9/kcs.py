"""kcs.py (c555d9) -- combined isotypic flattenings (family A: fixed source, sum over targets; family B: fixed target,
sum over sources) searched through ANNIHILATORS: dim(sum_{s in S} V_s) = ncols - dim(cap_{s in S} Ann V_s).
Deficient members have small annihilators, so intersections are cheap (V_s @ K, K = ncols x k with k small) and a
depth-first walk over subsets prunes every branch whose intersection is already the floor (sum saturated on every rank:
all supersets saturated too).  Same Context / LatticeFamily / disk cache / tensors as comb_search.py (combflat.py).

usage: python3 kcs.py n d r1,r2 --fam A --key 63 --members 'mu|nu;...' [--cache DIR] [--seed 5] [--nodes 200000]
       python3 kcs.py n d r1,r2 --fam B --key 'mu|nu' --members 'lam;lam;...'
A separation = some S with dim(S) on r1 < dim(S) on r2 (printed '*** SEPARATES'); re-checked by a direct rank of the
stacked thin matrices (fam.dims)."""
import sys, os, time, argparse, itertools
sys.path.insert(0, '/home/user/xi/isotypic_flattenings/combined'); sys.path.insert(0, '/home/user/xi/isotypic_flattenings')
import numpy as np
from combflat import Context, LatticeFamily, fmt, p, rref, fmm, EXTRA

ap = argparse.ArgumentParser()
ap.add_argument('n'); ap.add_argument('d', type=int); ap.add_argument('ranks')
ap.add_argument('--fam', required=True); ap.add_argument('--key', required=True); ap.add_argument('--members', default='')
ap.add_argument('--dir', type=int, default=0); ap.add_argument('--seed', type=int, default=5)
ap.add_argument('--cache', default='/home/user/work/cache'); ap.add_argument('--nodes', type=int, default=200000)
ap.add_argument('--tmax', type=float, default=4 * 3600); ap.add_argument('--levels', default='ends')
ap.add_argument('--maxdepth', type=int, default=0)
ap.add_argument('--kcap', type=int, default=-1, help='cap on target sample points; default for family A: n1 of the source (exact: K >= min(n23, n1) + EXTRA)')
args = ap.parse_args()
ns = tuple(int(x) for x in args.n.split(',')); ns = ns * 3 if len(ns) == 1 else ns
ranks = [int(x) for x in args.ranks.split(',')]
pl = lambda s: tuple(int(c) for c in s.split('.')) if '.' in s else tuple(int(c) for c in s)
if args.fam == 'A':
    key = pl(args.key)
    members = [tuple(pl(x) for x in s.split('|')) for s in args.members.split(';') if s] or None
    srcs = [key]
else:
    key = tuple(pl(x) for x in args.key.split('|'))
    members = [pl(s) for s in args.members.split(';') if s] or None
    srcs = members
t0 = time.time()
kcap = None
if args.fam == 'A' and args.kcap < 0:
    from combflat import dim_schur
    kcap = dim_schur(key, ns[args.dir])
elif args.kcap > 0:
    kcap = args.kcap
ctx = Context(ns, args.d, ranks, seed=args.seed, dirn=args.dir, cache=args.cache, auxmax=1, only_sources=srcs, kcap=kcap)
fam = LatticeFamily(ctx, args.fam, key, aux=1, levels=args.levels, members=members)
head = 'fam%s %s=%s' % (args.fam, 'lam' if args.fam == 'A' else 'mn', fmt(key) if args.fam == 'A' else '%s|%s' % (fmt(key[0]), fmt(key[1])))
print('# %s n=%s d=%d ranks=%s seed=%d p=%d: %d members, ncols=%d rankcap=%d, lattice built %.0fs'
      % (head, args.n, args.d, ranks, args.seed, p, len(fam.members), fam.ncols, fam.rankcap, time.time() - t0)); sys.stdout.flush()

def nullspace(M):
    """basis (columns) of {x : M x = 0} mod p, M float64 residues (rows x k)."""
    k = M.shape[1]
    if M.shape[0] == 0:
        return np.eye(k)
    R, piv = rref(M)
    free = [j for j in range(k) if j not in set(piv)]
    N = np.zeros((k, len(free)))
    for t, j in enumerate(free):
        N[j, t] = 1
        for i, c in enumerate(piv):
            N[c, t] = (-R[i, j]) % p
    return N

items = [(m, lev) for m in fam.members for lev in fam.levels[m]]
V = {r: {s: np.asarray(fam.mats[r][s], dtype=np.float32) for s in items} for r in ranks}   # residues < 2^19: exact in float32
single = {s: fam._dims[(s,)] for s in items}
ANN = {r: {} for r in ranks}
for r in ranks:
    for s in items:
        ANN[r][s] = nullspace(V[r][s][:, :fam.ncols].astype(np.float64)).astype(np.float32)
floor = fam.ncols - fam.rankcap if fam.ncols > fam.rankcap else 0
print('# singles (dims r%s): %s' % ('/r'.join(map(str, ranks)), ' '.join('%s:%s' % (fam.describe([s])[1:-1], '/'.join(map(str, single[s]))) for s in items)))
print('# floor (annihilator dim when saturated) %d; annihilator dims: %s  (%.0fs)' % (floor, ' '.join(str(ANN[ranks[0]][s].shape[1]) for s in items), time.time() - t0)); sys.stdout.flush()

def meet(K, s, r):
    """K (ncols x k) basis of an intersection of annihilators; returns basis of K cap Ann(V_s)."""
    if K is None:
        return ANN[r][s]
    if K.shape[1] == 0:
        return K
    K64 = K.astype(np.float64)
    c = nullspace(fmm(V[r][s].astype(np.float64), K64))
    return fmm(K64, c).astype(np.float32) if c.shape[1] < K.shape[1] else K

hits, best, nodes = [], [0, None, None], [0]
SEEN = set()
def check(S, ks):
    dims = tuple(fam.ncols - k for k in ks)
    for i in range(len(ranks) - 1):
        if dims[i] < dims[i + 1]:
            key_ = (i,) + tuple(sorted(map(repr, S)))
            if key_ in SEEN: return
            SEEN.add(key_)
            direct = fam.dims(list(S))
            line = '*** SEPARATES r%d<r%d %s %s %s ranks %s direct=%s exact=%s' % (ranks[i], ranks[i + 1], head, fam.describe(list(S)),
                    '/'.join(map(str, dims)), '/'.join(map(str, ranks)), '/'.join(map(str, direct)), fam.exact(list(S)))
            print(line); sys.stdout.flush(); hits.append(line)
    gap = dims[-1] - dims[-2]
    if gap > best[0]:
        best[:] = [gap, list(S), dims]

order = sorted(items, key=lambda s: (ANN[ranks[-1]][s].shape[1], repr(s)))
stopped = ['']
def dfs(i, Ks, S):
    if args.maxdepth and len(S) >= args.maxdepth:
        return
    for j in range(i, len(order)):
        s = order[j]
        if any(x[0] == s[0] for x in S):
            continue
        if nodes[0] >= args.nodes or time.time() - t0 > args.tmax:
            stopped[0] = 'node/time budget at %d nodes' % nodes[0]; return
        K2 = {r: meet(Ks[r], s, r) for r in ranks}
        nodes[0] += 1
        ks = tuple(K2[r].shape[1] for r in ranks)
        S2 = S + [s]
        check(S2, ks)
        if all(k <= floor for k in ks):
            continue                      # saturated on every rank: every superset is saturated
        if all(Ks[r] is not None and K2[r].shape[1] == Ks[r].shape[1] for r in ranks):
            continue                      # V_s already inside the sum on every rank: the branch repeats the one without s
        dfs(j + 1, K2, S2)
dfs(0, {r: None for r in ranks}, [])
allS = [(m, max(fam.levels[m])) for m in fam.members]
Kall = {r: None for r in ranks}
for s in allS:
    Kall = {r: meet(Kall[r], s, r) for r in ranks}
dall = '/'.join(str(fam.ncols - Kall[r].shape[1]) for r in ranks)
print('%s members=%d items=%d ncols=%d rankcap=%d nodes=%d%s maxgap=%d%s hits=%d all:%s (%.0fs)' % (
    head, len(fam.members), len(items), fam.ncols, fam.rankcap, nodes[0], ' (STOPPED: %s)' % stopped[0] if stopped[0] else ' (complete)',
    best[0], '' if not best[0] else ' at %s %s' % (fam.describe(best[1]), '/'.join(map(str, best[2]))), len(hits), dall, time.time() - t0))
print('FOUND (printed lines): %d' % len(hits))
