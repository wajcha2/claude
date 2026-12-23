"""Koszul flattenings of STACKED isotypic tensors, generalized (kstack agent, 2026-12-23).

Same flattenings as koszul_stack.py, for factor dimensions ns = (n1,n2,n3) (e.g. 4,5,5), with
  * g >= GMIN (default 2; GMIN=1 gives the plain Koszul-of-isotypic tensor with U = M of dim 1),
  * optional partial stacks: PARTIAL=k uses a random k-dim subspace U of the multiplicity space (k < g),
  * a rank PROFILE: tensors of ranks RANKS = r_low,r_high[,extra...] (extras only reported),
  * per-component checkpoints (CKDIR) and dynamic claims (CLAIMDIR) for several workers / restarts,
  * the prime from PRIME (default 524287) and all random choices from SEED.
The stacked isotypic tensor Y4 in U^* (x) S^{l1}C^{n1} (x) S^{l2}C^{n2} (x) S^{l3}C^{n3} is evaluated on spanning sets
(dim + EXTRA random orbit points g.v_lambda per factor).  Kinds:
  W s : wedge the stacked factor U^*(x)S^{ls}  (3-tensor (U(x)A) x B x C),
  V f : wedge plain factor f, the g Koszul matrices stacked by rows   (U on the source),
  H f : wedge plain factor f, the g Koszul matrices stacked by columns (U on the target);
swap = order of the two remaining factors, pk = 1, 2 (Lambda^pk A' (x) B^* -> Lambda^{pk+1} A' (x) C), and A -> A' = C^m is
a random quotient with the largest m such that the matrix has <= BUDGET entries (m = full dimension when it fits).
Every flattening (projection, grids, fillings) is the same for all tensors of the profile.
A key SEPARATES when rank(r_low) < rank(r_high); then a second rank-r_low tensor (low2) is evaluated automatically.
usage: python3 kstack2.py n1,n2,n3 d r_low,r_high[,extra] [worker nworkers]
env: LAMS=file (one component per line, python tuple) else all components with g >= GMIN (GMAX caps g),
     MAXGRID (skip components with g*prod(dims+EXTRA) > MAXGRID), BUDGET, PKS (default 1,2), KINDS (default WVH),
     RESUME=log1:log2, CLAIMDIR, CKDIR, PRIME, SEED, PARTIAL."""
import os, sys, time, json, itertools, fcntl
PRIME = int(os.environ.get('PRIME', '524287'))
import numpy as np
import hwv, hwv_fast, isoflat
for _m in (hwv, hwv_fast, isoflat): _m.p = PRIME
hwv.flattening_matrix = hwv_fast.flattening_matrix_fast
import specialU; specialU.p = PRIME; specialU.flattening_matrix = hwv_fast.flattening_matrix_fast
from hwv import dim_schur, random_fillings
from isoflat import partitions, kronecker, modrank
from specialU import probe3, chunked_F
from math import comb
p = PRIME

BUDGET = float(os.environ.get('BUDGET', '4e7'))
EXTRA = int(os.environ.get('EXTRA', '2'))
PKS = tuple(int(x) for x in os.environ.get('PKS', '1,2').split(','))
KINDS = os.environ.get('KINDS', 'WVH')
GMIN = int(os.environ.get('GMIN', '2')); GMAX = int(os.environ.get('GMAX', '99'))
MAXGRID = float(os.environ.get('MAXGRID', '3e7'))
SEED = int(os.environ.get('SEED', '71'))
PARTIAL = int(os.environ.get('PARTIAL', '0'))

def kdim(nA, nB, nC, pk):
    m = 2 * pk + 1
    while m + 1 <= nA and comb(m + 1, pk) * nB * comb(m + 1, pk + 1) * nC <= BUDGET: m += 1
    return min(m, nA)

def koszul_from(Z, pk):
    """Koszul matrix Lambda^pk C^m (x) B^* -> Lambda^{pk+1} C^m (x) C of the array Z (m, nB, nC), float64 entries in [0,p)."""
    m, nB, nC = Z.shape
    rows = list(itertools.combinations(range(m), pk)); cols = {J: j for j, J in enumerate(itertools.combinations(range(m), pk + 1))}
    K = np.zeros((len(rows) * nB, len(cols) * nC), dtype=np.float64)
    for i, I in enumerate(rows):
        for k in range(m):
            if k in I: continue
            J = tuple(sorted(I + (k,))); j = cols[J]; sign = (-1) ** J.index(k)
            K[i * nB:(i + 1) * nB, j * nC:(j + 1) * nC] = Z[k] if sign > 0 else (p - Z[k]) % p
    return K

def compress(K):
    """K or a random compression with the same rank w.h.p.: K S (S random C x (R+4)) when C > 1.3 R, S K when R > 1.3 C.
    Exact mod p (blocks of 8192 terms: 8192 p^2 < 2^53)."""
    R, C = K.shape
    if C > 1.3 * R: A, side = K, 0
    elif R > 1.3 * C: A, side = K.T, 1
    else: return K
    R, C = A.shape
    S = np.random.default_rng().integers(0, p, (C, R + 4)).astype(np.float64)
    out = np.zeros((R, R + 4))
    for a in range(0, C, 8192):
        out += A[:, a:a + 8192] @ S[a:a + 8192]; np.fmod(out, p, out=out)
    return np.ascontiguousarray(out)

def project(Y, M):
    """M (m, nA) @ Y (nA, nB, nC) mod p, exact (blocks of 2^15 terms)."""
    nA = Y.shape[0]; out = np.zeros((M.shape[0],) + Y.shape[1:], dtype=np.float64)
    Yf = Y.reshape(nA, -1)
    for a0 in range(0, nA, 1 << 14):
        out += (M[:, a0:a0 + (1 << 14)].astype(np.float64) @ Yf[a0:a0 + (1 << 14)].astype(np.float64)).reshape(out.shape)
        out %= p
    return out

def comp_list(ns, d):
    P = [partitions(d, n) for n in ns]
    if ns[0] == ns[1] == ns[2]: cs = list(itertools.combinations_with_replacement(P[0], 3))
    elif ns[1] == ns[2]: cs = [(a, b, c) for a in P[0] for b, c in itertools.combinations_with_replacement(P[1], 2)]
    else: cs = list(itertools.product(*P))
    out = []
    for lam in cs:
        g = kronecker(*lam)
        if GMIN <= g <= GMAX:
            dims = tuple(dim_schur(l, n) for l, n in zip(lam, ns))
            out.append((g * np.prod([x + EXTRA for x in dims]), lam, g, dims))
    out.sort()
    return [(lam, g, dims, cost) for cost, lam, g, dims in out]

def analyse(lam, ns, ranks, ckpath):
    g = kronecker(*lam); dims = tuple(dim_schur(l, n) for l, n in zip(lam, ns))
    rng = np.random.default_rng([SEED] + [x for l in lam for x in l + (0,)])
    CK = json.load(open(ckpath)) if ckpath and os.path.exists(ckpath) else {}
    def save():
        if ckpath: json.dump(CK, open(ckpath + '.tmp', 'w')); os.replace(ckpath + '.tmp', ckpath)
    G = tuple(rng.integers(0, p, (8, n, n)) for n in ns)
    def rvecs(r): return tuple(rng.integers(0, p, (r, n)) for n in ns)
    tens = {'r%d' % r: rvecs(r) for r in ranks}
    tens['low2'] = rvecs(ranks[0])
    high = tens['r%d' % ranks[1]]
    fills, probes, tries = [], [], 0
    while len(fills) < g and tries < 100 * g:
        f = random_fillings(rng, lam); tries += 1
        P = probe3(lam, f, high, G)
        if np.any(P) and modrank(np.array([q.ravel() for q in probes] + [P.ravel()])) == len(fills) + 1:
            fills.append(f); probes.append(P)
    assert len(fills) == g, "only %d of %d fillings" % (len(fills), g)
    gs = [rng.integers(0, p, (dims[i] + EXTRA, ns[i], ns[i])) for i in range(3)]
    gU = g
    Ucomb = None
    if PARTIAL and PARTIAL < g:
        Ucomb = rng.integers(0, p, (PARTIAL, g)); gU = PARTIAL
    sizes = [x.shape[0] for x in gs]
    # flattening data shared by all tensors: projections per key
    Ms = {}
    def getM(key, m, nA):
        if key not in Ms: Ms[key] = rng.integers(0, p, (m, nA))
        return Ms[key]
    keys = []
    if 'W' in KINDS:
        for s in range(3):
            o = [sizes[i] for i in range(3) if i != s]
            for sw in (0, 1):
                for pk in PKS:
                    m = kdim(gU * sizes[s], o[sw], o[1 - sw], pk); keys.append(('W', s, sw, pk, m))
    for f in range(3):
        o = [sizes[i] for i in range(3) if i != f]
        for sw in (0, 1):
            for pk in PKS:
                m = kdim(sizes[f], gU * o[sw], o[1 - sw], pk)   # budget with the stacked dimension
                for kind in 'VH':
                    if kind in KINDS: keys.append((kind, f, sw, pk, m))
    # pre-draw projections in a fixed order (independent of which tensors are still to do)
    for (kind, a, sw, pk, m) in keys:
        nA = gU * sizes[a] if kind == 'W' else sizes[a]
        if m < nA: getM((kind, a, sw, pk), m, nA)
        elif (kind, a, sw, pk) not in Ms: Ms[(kind, a, sw, pk)] = None
    def kname(k): return '%s%d%d%d' % k[:4]
    order = ['r%d' % ranks[1], 'r%d' % ranks[0]] + ['r%d' % r for r in ranks[2:]]
    def evaluate(tn):
        v = tens[tn]
        idx = np.array(list(itertools.product(range(sizes[1]), range(sizes[2]))))
        Y4 = np.stack([chunked_F(lam, f, v, (gs[0], gs[1][idx[:, 0]], gs[2][idx[:, 1]]), 400).reshape(sizes) for f in fills]) % p
        if Ucomb is not None: Y4 = np.tensordot(Ucomb, Y4, axes=([1], [0])) % p
        return Y4.astype(np.float64)
    def ranks_of(tn, only=None):
        need = [k for k in keys if (only is None or kname(k) in only) and (tn + '|' + kname(k)) not in CK]
        if not need: return
        Y4 = evaluate(tn)
        for k in need:
            kind, a, sw, pk, m = k; M = Ms[k[:4]]
            if kind == 'W':
                Z = np.moveaxis(Y4, a + 1, 1); Z = Z.reshape(gU * Z.shape[1], Z.shape[2], Z.shape[3])
                if sw: Z = np.swapaxes(Z, 1, 2)
                Z = Z if M is None else project(Z, M)
                K = koszul_from(np.ascontiguousarray(Z), pk)
            else:
                Ks = []
                for j in range(gU):
                    Z = np.moveaxis(Y4[j], a, 0)
                    if sw: Z = np.swapaxes(Z, 1, 2)
                    Z = Z if M is None else project(Z, M)
                    Ks.append(koszul_from(np.ascontiguousarray(Z), pk))
                K = np.vstack(Ks) if kind == 'V' else np.hstack(Ks); del Ks
            shape = K.shape; K = compress(K)
            CK[tn + '|' + kname(k)] = [int(modrank(K, overwrite=True)), shape[0], shape[1]]; del K
            save()
        del Y4
    lo, hi = 'r%d' % ranks[0], 'r%d' % ranks[1]
    def full(tn, c): return CK[tn + '|' + c][0] == min(CK[tn + '|' + c][1:])
    ranks_of(lo)                                    # rank r first: a key of full rank at r cannot separate
    live = {kname(k) for k in keys if not full(lo, kname(k))}
    if live: ranks_of(hi, live)
    cand = [c for c in live if CK[lo + '|' + c][0] < CK[hi + '|' + c][0]]
    if cand: ranks_of('low2', set(cand))
    for r in ranks[2:]:
        if live: ranks_of('r%d' % r, live)       # profile ranks only for keys not saturated at r
    sep = [c for c in cand if CK['low2|' + c][0] < CK[hi + '|' + c][0]]
    allr = sorted(ranks)
    def pr(c): return [CK['r%d|%s' % (r, c)][0] if ('r%d|%s' % (r, c)) in CK else None for r in allr]
    prof = {kname(k): pr(kname(k)) for k in keys}
    shp = {kname(k): (k[4], CK[lo + '|' + kname(k)][1], CK[lo + '|' + kname(k)][2]) for k in keys}
    sat = len(keys) - len(live)
    return "lam=%s g=%d%s dims=%s ranks=%s | profiles=%s | m,shape=%s | full-rank-at-r=%d/%d%s" % (
        lam, g, ' U=%d' % gU if Ucomb is not None else '', dims, allr, json.dumps(prof, separators=(',', ':')),
        json.dumps(shp, separators=(',', ':')), sat, len(keys),
        "  *** STACK-KOSZUL SEPARATES %s" % sep if sep else ("  (low<high only on one seed: %s)" % cand if cand else ""))

if __name__ == "__main__":
    ns = tuple(int(x) for x in sys.argv[1].split(',')); ns = ns * 3 if len(ns) == 1 else ns
    d = int(sys.argv[2]); ranks = [int(x) for x in sys.argv[3].split(',')]
    w, nw = (int(sys.argv[4]), int(sys.argv[5])) if len(sys.argv) > 5 else (0, 1)
    tag = 'n%s_d%d_r%s_p%d_s%d%s' % (''.join(map(str, ns)), d, '-'.join(map(str, ranks)), PRIME, SEED, '_U%d' % PARTIAL if PARTIAL else '')
    claimdir = os.environ.get('CLAIMDIR', 'kstack_claims/' + tag); os.makedirs(claimdir, exist_ok=True)
    ckdir = os.environ.get('CKDIR', 'kstack_ck/' + tag); os.makedirs(ckdir, exist_ok=True)
    DONE = set()
    for lf in os.environ.get('RESUME', '').split(':'):
        if lf and os.path.exists(lf):
            DONE |= {l.split(' g=')[0] for l in open(lf) if l.startswith('lam=') and 'SKIPPED' not in l and 'ERROR' not in l}
    if os.environ.get('LAMS'):
        L = [eval(x) for x in open(os.environ['LAMS']) if x.strip()]
        comps = []
        for lam in L:
            g = kronecker(*lam); dims = tuple(dim_schur(l, n) for l, n in zip(lam, ns))
            comps.append((lam, g, dims, g * np.prod([x + EXTRA for x in dims])))
    else: comps = comp_list(ns, d)
    for lam, g, dims, cost in comps:
        name = 'lam=%s' % (lam,)
        if name in DONE: continue
        if cost > MAXGRID:
            print("%s g=%d dims=%s SKIPPED (grid %.2g > MAXGRID)" % (name, g, dims, cost)); sys.stdout.flush(); continue
        cf = os.path.join(claimdir, ''.join(c for c in str(lam) if c.isdigit() or c == ','))
        try:
            fd = os.open(cf, os.O_CREAT | os.O_EXCL | os.O_WRONLY); os.write(fd, b'%d' % w); os.close(fd)
        except FileExistsError:
            if open(cf).read().strip() != str(w): continue        # claimed by another worker; own claim = restart
        t0 = time.time()
        try: line = analyse(lam, ns, ranks, os.path.join(ckdir, os.path.basename(cf) + '.json'))
        except Exception as ex:
            import traceback; traceback.print_exc(); line = "%s g=%d ERROR %r" % (name, g, ex)
        print(line + " (%.0fs)" % (time.time() - t0)); sys.stdout.flush()
    print("WORKER %d DONE" % w)
