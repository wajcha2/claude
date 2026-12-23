"""spline.py -- special (non-generic) functionals / small special subspaces U of the multiplicity space M^* of an
isotypic component, for non-cubic formats too (4,5,5).  Exact mod p.

  python3 spline.py NS d r [lam ...]        NS = 4,5,5 | 5 | 4 ; separation rank r vs r+1
  env: ONLY=file (one component per line), WORKER/NWORKERS, CLAIMDIR, RESUME=log1:log2, SEED (7), NLINES (2),
       MAXG (99), MINDIM/ MAXCOST (cost-proxy cap), STACKGB (2.0: memory cap for the g filling matrices of 4 tensors
       at stack sizes; above it only single functionals are analysed), EMAX (3: extension-field points up to degree EMAX),
       DIRS (e.g. 1 or 1,2), PRIME

Method (per component lam with Kronecker coefficient g >= 2 and per distinct direction):
  * g fillings with independent functionals (probe on the rank-(r+1) tensor), as sweep_fast.py; their flattening
    matrices F_i(T) (N1 x K, sampled evaluation points) for four tensors: Ta, Tb, Tc of rank r and Th of rank r+1.
  * generic functional: rank rho on Ta and on Th.
  * line method: on a random line a + t b of P(M^*), det(R F_T(a + t b) S) for random rho x N1 / K x rho projections
    R, S is a degree-rho polynomial whose roots contain every rank-drop point of T on the line (plus spurious roots of
    the projection); it is computed as det(B') charpoly(-B'^{-1} A') with python-flint.  gcd over Ta and Tb (independent
    projections) = tensor-independent drop points.  Every irreducible factor (degree e <= EMAX) is tested over F_{p^e}
    (block matrix sum_k F_k (x) C_f^k, rank / e) on Ta, Tb, Tc and Th.  A point with rank(Ta)=rank(Tb)=rank(Tc) <
    rank(Th) is a SEPARATOR (special 1-dim U).
  * small special U (if the stacks fit STACKGB): for each rational drop point v: U = <v, w> (w generic) and, for two
    drop points v, v' on one line, U = <v, v'>; H-stack (S^{l_t}V^* -> U^* (x) rest) and V-stack (U (x) S^{l_t}V^* ->
    rest) ranks on Ta vs Th.  If drop points exist and g >= 3, g + 1 lines are used and the span W of the rational
    points of equal rank signature is tested as U (H and V) when 1 < dim W < g.
Output: one line 'lam=... dir=...' per direction, '*** SEPARATES' on a hit."""
import os, sys, time, itertools, json
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', 'isotypic_flattenings'))
import hwv, isoflat
if os.environ.get('PRIME'):
    hwv.p = isoflat.p = int(os.environ['PRIME'])
import numpy as np
import flint
import sflib
from sflib import (Echelon, compute_F, build_network, find_path, prepare, random_fillings, random_gs, dim_schur,
                   partitions, kronecker, modrank, TooExpensive)
import hwv_fast
import opt_einsum as oe
p = hwv.p
assert sflib.p == p and hwv_fast.p == p if hasattr(hwv_fast, 'p') else True

ns = tuple(int(x) for x in sys.argv[1].split(','))
ns = ns * 3 if len(ns) == 1 else ns
d = int(sys.argv[2]); R = int(sys.argv[3])
SEED = int(os.environ.get('SEED', '7'))
NLINES = int(os.environ.get('NLINES', '2'))
MAXG = int(os.environ.get('MAXG', '99'))
MAXCOST = float(os.environ.get('MAXCOST', 'inf'))
STACKGB = float(os.environ.get('STACKGB', '2.0'))
NOGENHV = os.environ.get('NOGENHV', '0') == '1'   # skip the generic rank on Th and the U = M stacks (known from the sweeps)
EMAX = int(os.environ.get('EMAX', '3'))
WORKER, NWORKERS = int(os.environ.get('WORKER', '0')), int(os.environ.get('NWORKERS', '1'))
CLAIMDIR = os.environ.get('CLAIMDIR', '')
DIRS = [int(x) - 1 for x in os.environ['DIRS'].split(',')] if os.environ.get('DIRS') else None
PR1, PR2 = 8, 16


def log(*a):
    print(*a, flush=True)


def mm(A, B):
    return hwv_fast.fmatmul(np.ascontiguousarray(A, dtype=np.float64)[None], np.ascontiguousarray(B, dtype=np.float64)[None])[0]


def combo(Fs, c):
    A = np.zeros(Fs.shape[1:])
    for i, ci in enumerate(c):
        ci = int(ci) % p
        if ci:
            A += float(ci) * Fs[i].astype(np.float64)
            np.fmod(A, p, out=A)
    return A


def rank(M):
    return modrank(np.ascontiguousarray(M, dtype=np.float64), overwrite=True)


def to_flint(M):
    M = np.asarray(M, dtype=np.int64) % p
    return flint.nmod_mat(M.shape[0], M.shape[1], M.ravel().tolist(), p)


def drop_poly(FA, FB, rho, rng):
    """det(R (FA + t FB) S) as a flint nmod_poly (degree <= rho), random projections."""
    N1, K = FA.shape
    Rm = rng.integers(0, p, (rho, N1)).astype(np.float64); Sm = rng.integers(0, p, (K, rho)).astype(np.float64)
    A = mm(mm(Rm, FA), Sm); B = mm(mm(Rm, FB), Sm)
    Af, Bf = to_flint(A), to_flint(B)
    if Bf.rank() < rho:
        return None
    X = -(Bf.inv() * Af)
    cp = X.charpoly()                       # det(t I - X) = det(t I + B^-1 A)
    return cp * Bf.det()


def ext_rank(FA, FB, f):
    """rank over F_{p^e} of FA + theta FB, theta a root of the irreducible f (degree e): rank of FA (x) I + FB (x) C_f, / e."""
    e = f.degree()
    if e == 1:
        cs = [int(x) for x in f.coeffs()]
        t0 = (-cs[0] * pow(cs[1], p - 2, p)) % p
        A = FA + float(t0) * FB
        return rank(np.fmod(A, p))
    cs = [int(x) for x in f.coeffs()]       # low..high, monic
    inv = pow(cs[-1], p - 2, p)
    C = np.zeros((e, e))
    for i in range(1, e):
        C[i, i - 1] = 1
    for i in range(e):
        C[i, e - 1] = (-cs[i] * inv) % p
    M = np.kron(FA, np.eye(e)) + np.kron(FB, C)
    r = rank(np.fmod(M, p))
    return r // e if r % e == 0 else r / e


class Dir:
    def __init__(self, lam, g, t, crng, vecs, stack):
        self.lam, self.g, self.t = lam, g, t
        perm = [t] + [u for u in range(3) if u != t]
        self.lam_p = lam_p = tuple(lam[u] for u in perm); ns_p = tuple(ns[u] for u in perm)
        self.n1 = n1 = dim_schur(lam_p[0], ns_p[0])
        self.n23 = n23 = dim_schur(lam_p[1], ns_p[1]) * dim_schur(lam_p[2], ns_p[2])
        if stack:
            N1, K = min(n1, g * n23) + 8, min(n23, g * n1) + 8
        else:
            N1 = K = min(n1, n23) + 8
            N1, K = min(N1, n1 + 8), min(K, n23 + 8)
        self.N1, self.K, self.stack = N1, K, stack
        gs = random_gs(crng, ns_p, N1, K)
        gp = random_gs(crng, ns_p, PR1, PR2)
        self.pre = {k: prepare(tuple(v[u] for u in perm), gs, lams=lam_p) for k, v in vecs.items()}
        prb = prepare(tuple(vecs['h'][u] for u in perm), gp, lams=lam_p)
        ech, chosen, tried = Echelon(), [], 0
        maxtry = 60 * g + 100
        while len(chosen) < g and tried < maxtry:
            batch = []
            while len(batch) < 2 * (g - len(chosen)) + 4 and tried < maxtry:
                f = random_fillings(crng, lam_p); tried += 1
                v = compute_F(f, *prb, cheap=True).ravel()
                if v.any():
                    batch.append((f, v))
            scored = []
            for f, v in batch:
                ops, out = build_network(f, *self.pre['h'])
                path, info = find_path(ops, out, None, oe.RandomGreedy(max_repeats=32))
                scored.append((float(info.opt_cost), tried, f, v, path, info))
            scored.sort(key=lambda x: x[:2])
            for c, _, f, v, path, info in scored:
                if len(chosen) < g and ech.add(v):
                    chosen.append((f, path, info))
        self.chosen = chosen
        self.F = {}

    def Fs(self, k):
        if k not in self.F:
            out = np.empty((len(self.chosen), self.N1, self.K), dtype=np.float32)
            for i, (f, path, info) in enumerate(self.chosen):
                out[i] = compute_F(f, *self.pre[k], path, info, as_float=True)
            self.F[k] = out
        return self.F[k]


def HV(D, k, C):
    """H and V stack ranks for U spanned by the rows of C (m x g)."""
    Fs = D.Fs(k)
    phis = [combo(Fs, c) for c in C]
    h = rank(np.hstack(phis)); v = rank(np.vstack(phis))
    return h, v


def analyse(lam, g, t, crng, vecs):
    n1 = dim_schur(lam[t], ns[t])
    others = [u for u in range(3) if u != t]
    n23 = dim_schur(lam[others[0]], ns[others[0]]) * dim_schur(lam[others[1]], ns[others[1]])
    Ns, Ks = min(n1, g * n23) + 8, min(n23, g * n1) + 8
    stack = 4 * g * Ns * Ks * 4 / 1e9 <= STACKGB
    D = Dir(lam, g, t, crng, vecs, stack)
    rec = {'lam': lam, 'dir': t + 1, 'g': g, 'n1': n1, 'n23': n23, 'N1': D.N1, 'K': D.K, 'stack': stack, 'span': len(D.chosen)}
    if len(D.chosen) < g:
        rec['error'] = 'span %d < g' % len(D.chosen); return rec, []
    Fa, Fb = D.Fs('a'), D.Fs('b')              # Tc and Th are evaluated only when a drop point needs them
    cg = crng.integers(1, p, g)
    rho_a = rank(combo(Fa, cg))
    rec['gen'] = (rho_a,)
    if stack and not NOGENHV:
        Fh = D.Fs('h')
        rec['gen'] = (rho_a, rank(combo(Fh, cg)))
        I = np.eye(g, dtype=np.int64)
        rec['genHV_M'] = (HV(D, 'a', I), HV(D, 'h', I))
    hits, pts_all, lines = [], [], []
    nl = NLINES
    li = 0
    while li < nl:
        a, b = crng.integers(0, p, g), crng.integers(0, p, g)
        FA_a, FB_a = combo(Fa, a), combo(Fa, b)
        FA_b, FB_b = combo(Fb, a), combo(Fb, b)
        Pa = drop_poly(FA_a, FB_a, rho_a, crng); Pb = drop_poly(FA_b, FB_b, rho_a, crng)
        li += 1
        if Pa is None or Pb is None:
            lines.append({'err': 'singular B'}); continue
        G = Pa.gcd(Pb)
        lrec = {'deg_a': Pa.degree(), 'gcd': G.degree(), 'pts': []}
        if G.degree() > 0:
            fac = G.factor()[1]
            for f, mult in fac:
                e = f.degree()
                if e > EMAX or e * max(D.N1, D.K) > 6000:
                    lrec['pts'].append({'e': e, 'mult': mult, 'skipped': True}); continue
                rk = {}
                for k in 'abch':
                    Fk = D.Fs(k)
                    rk[k] = ext_rank(combo(Fk, a), combo(Fk, b), f)
                pt = {'e': e, 'mult': mult, 'rk': [rk['a'], rk['b'], rk['c'], rk['h']]}
                if e == 1:
                    cs = [int(x) for x in f.coeffs()]
                    t0 = (-cs[0] * pow(cs[1], p - 2, p)) % p
                    pt['t'] = t0
                    pt['v'] = [int(x) for x in (a + t0 * b) % p]
                lrec['pts'].append(pt)
                if rk['a'] == rk['b'] == rk['c'] and rk['a'] < rho_a:
                    pts_all.append(pt)
                if rk['a'] == rk['b'] == rk['c'] < rk['h']:
                    hits.append(('point', pt))
        lines.append(lrec)
        if li == nl and pts_all and g >= 3 and nl < g + 1:
            nl = g + 1                       # find the linear span of the drop locus
    rec['lines'] = lines
    # small special U
    if stack and pts_all:
        hv = []
        gencache = {}
        def gensep(m):
            # does a generic m-dim U separate (H or V)?  (then a special U of dim m is no news)
            if m not in gencache:
                C = crng.integers(1, p, (m, g))
                (ha, va), (hh, vh) = HV(D, 'a', C), HV(D, 'h', C)
                gencache[m] = (ha < hh or va < vh, (ha, hh), (va, vh))
                rec.setdefault('genHV', {})[m] = gencache[m]
            return gencache[m][0]
        rat = [pt for pt in pts_all if pt['e'] == 1]
        for pt in rat[:6]:
            w = crng.integers(1, p, g)
            C = np.array([pt['v'], w])
            ha, va = HV(D, 'a', C); hh, vh = HV(D, 'h', C)
            hv.append({'U': '<v,w>', 'rk': pt['rk'][0], 'H': (ha, hh), 'V': (va, vh)})
            if (ha < hh or va < vh) and not gensep(2):
                hits.append(('U2', pt['v'], (ha, hh), (va, vh)))
        # spans of equal-signature rational points (linear drop components)
        sig = {}
        for pt in rat:
            sig.setdefault(tuple(pt['rk'][:3]), []).append(pt['v'])
        for s, vs in sig.items():
            V = np.array(vs, dtype=np.int64) % p
            ech = Echelon(); basis = []
            for v in V:
                if ech.add(v):
                    basis.append(v)
            m = len(basis)
            rec.setdefault('spans', []).append({'sig': s, 'npts': len(vs), 'dim': m})
            if 1 < m < g or (m >= 2 and len(vs) >= 2):
                C = np.array(basis[:max(2, min(m, g - 1))])
                ha, va = HV(D, 'a', C); hh, vh = HV(D, 'h', C)
                hv.append({'U': 'span%d' % len(C), 'sig': s, 'H': (ha, hh), 'V': (va, vh)})
                if (ha < hh or va < vh) and not gensep(len(C)):
                    hits.append(('span', s, len(C), (ha, hh), (va, vh)))
        rec['smallU'] = hv
    return rec, hits


def fmt(rec):
    s = "lam=%s dir=%d g=%d n1=%d n23=%d gen=%s" % (rec['lam'], rec['dir'], rec['g'], rec['n1'], rec['n23'], '/'.join(map(str, rec.get('gen', ()))))
    if 'error' in rec:
        return s + ' ERROR ' + rec['error']
    if 'genHV_M' in rec:
        s += " HM=%d/%d VM=%d/%d" % (rec['genHV_M'][0][0], rec['genHV_M'][1][0], rec['genHV_M'][0][1], rec['genHV_M'][1][1])
    ls = []
    for l in rec['lines']:
        if 'err' in l:
            ls.append('err'); continue
        pts = ','.join(('%s:%s' % (pt['e'], '/'.join(map(str, pt['rk'])))) if 'rk' in pt else 'e%d-skip' % pt['e'] for pt in l['pts'])
        ls.append('g%d[%s]' % (l['gcd'], pts))
    s += " lines=" + ' '.join(ls)
    if rec.get('spans'):
        s += " spans=" + ','.join('%s:%d/%d' % ('/'.join(map(str, x['sig'])), x['dim'], x['npts']) for x in rec['spans'])
    if rec.get('smallU'):
        s += " smallU=" + ' '.join('%s:H%d/%d,V%d/%d' % (u['U'], u['H'][0], u['H'][1], u['V'][0], u['V'][1]) for u in rec['smallU'])
    return s


def components(lams):
    if lams:
        return [(0, i, l, kronecker(*l)) for i, l in enumerate(lams)]
    if ns[0] == ns[1] == ns[2]:
        triples = itertools.combinations_with_replacement(partitions(d, ns[0]), 3)
    elif ns[1] == ns[2]:
        triples = ((l1, l2, l3) for l1 in partitions(d, ns[0]) for l2, l3 in itertools.combinations_with_replacement(partitions(d, ns[1]), 2))
    else:
        triples = itertools.product(*(partitions(d, nt) for nt in ns))
    ONLY = None
    if os.environ.get('ONLY'):
        ONLY = {tuple(tuple(x) for x in eval(l)) for l in open(os.environ['ONLY']) if l.strip()}
    out = []
    for li, lam in enumerate(triples):
        if ONLY is not None and tuple(tuple(x) for x in lam) not in ONLY:
            continue
        g = kronecker(*lam)
        if 2 <= g <= MAXG:
            dims = [dim_schur(l, ns[u]) for u, l in enumerate(lam)]
            cost = g * sum((min(dims[t], dims[(t + 1) % 3] * dims[(t + 2) % 3]) + 8) * (min(dims[t], g * dims[(t + 1) % 3] * dims[(t + 2) % 3]) + 8) for t in range(3))
            out.append((cost, li, lam, g))
    out.sort()
    return out


def main():
    lams = [tuple(tuple(x) for x in eval(a)) for a in sys.argv[4:]]
    done = set()
    for lf in os.environ.get('RESUME', '').split(':'):
        if lf and os.path.exists(lf):
            for l in open(lf):
                if l.startswith('lam='):
                    done.add(l.split(' g=')[0])
    comps = components(lams)
    log("# spline ns=%s d=%d r=%d|%d seed=%d p=%d: %d components g>=2, %d directions done" % (ns, d, R, R + 1, SEED, p, len(comps), len(done)))
    if CLAIMDIR:
        os.makedirs(CLAIMDIR, exist_ok=True)
    T0 = time.time(); found = []
    for cost, li, lam, g in comps:
        if cost > MAXCOST:
            continue
        dirs = []
        for t in range(3):
            if DIRS is not None and t not in DIRS:
                continue
            if any(ns[u] == ns[t] and lam[u] == lam[t] for u in dirs):
                continue
            dirs.append(t)
        todo = [t for t in dirs if "lam=%s dir=%d" % (lam, t + 1) not in done]
        if not todo:
            continue
        if CLAIMDIR:
            try:
                fd = os.open(os.path.join(CLAIMDIR, str(li)), os.O_CREAT | os.O_EXCL | os.O_WRONLY)
                os.write(fd, ('%d\n' % WORKER).encode()); os.close(fd)
            except FileExistsError:
                continue
        rng = np.random.default_rng([SEED, 0])
        vecs = {k: tuple(rng.integers(0, p, (r, ns[u])) for u in range(3)) for k, r in (('a', R), ('b', R), ('c', R), ('h', R + 1))}
        for t in todo:
            crng = np.random.default_rng([SEED, li, t])
            t0 = time.time()
            try:
                rec, hits = analyse(lam, g, t, crng, vecs)
            except TooExpensive as e:
                log("lam=%s dir=%d g=%d NOT CHECKED (MAXFLOPS)" % (lam, t + 1, g)); continue
            line = fmt(rec) + " (%.1fs)" % (time.time() - t0)
            if hits:
                line += " *** SEPARATES %s" % (hits[:3],); found.append((lam, t + 1, hits))
            log(line)
            if os.environ.get('JSONL'):
                with open(os.environ['JSONL'], 'a') as fh:
                    rec['secs'] = time.time() - t0; rec['hits'] = hits
                    fh.write(json.dumps(rec, default=lambda o: o.tolist() if hasattr(o, 'tolist') else int(o)) + '\n')
    log("# total %.0fs FOUND: %s" % (time.time() - T0, found))


if __name__ == '__main__':
    main()
