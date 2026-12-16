"""comb_search.py -- search for COMBINED isotypic flattenings that separate rank r_low from rank r_high.

usage: python3 comb_search.py n d r_1,r_2[,r_3..] [options]   (separations r_i vs r_{i+1})
  --fam A,B,E        families (default A,B):
       A  fixed source lam, sum over targets (mu, nu); Kronecker spaces on the target side (aux = 1, levels l = 1, g),
          or with --aux k >= 2 on the source side via a shared X = C^k (generic Psi_j: X -> M_j^*)
       B  fixed target (mu, nu), sum over sources lam; Kronecker spaces on the source side (aux = 1, levels k = 1, g),
          or with --aux l >= 2 on the target side via a shared Y = C^l
       E  single component, generic Psi in M^* (x) X^* (x) Y with dim X, dim Y >= 2 ('reshaped'; g >= 2)
  --aux 1,2          aux dimensions for A and B (default 1)
  --nrand N          random subsets per lattice (default 300);  --pairs N / --triples N: caps (default 3000 / 1500)
  --greedy N         greedy runs per lattice (default 2);  --bmax S: skip B lattices whose compressed size exceeds S
  --seed s (default 5: the tensors of sweep_fast.py with the same seed and rank list), --cache DIR (default live/cache)
  --only-lam "lam;lam"  restrict family A to these sources;  --only-mn "mu|nu;..."  restrict family B
  --resume L1:L2     skip lattices / components already summarised in these logs (after a restart)
  --skip-mirror      family B: skip (nu, mu) once (mu, nu) is done (equal target dimensions only: a symmetry)
  --enum-undo        with --exhaust: one working basis per rank, undone on the way back (memory ~ncols^2, not depth x that)
  --direct-skip      skip the subsets of a lattice whose full sum is direct on the lowest rank (no drop possible)
  --free-skip        also drop the members that are free on the lowest rank of a lattice that is not direct
  --prune-sat        with --exhaust: count, not walk, the subtrees of prefixes that reach the full sum's dim
  --emax E           family E: skip (k, l) whose sampled matrix has more than E entries (default 4e7)
  --etrim            family E: trimmed samples (Context.trim_sizes: min(n23, k n1) + EXTRA columns per block instead of K),
                     emax applied to the trimmed matrix; same points, same exactness (2026-12-14)
Every subset S tested is a flattening; '*** SEPARATES' marks dim on rank r_low < dim on rank r_high (exact = the
sample sizes guarantee the exact rank).  Ranks are nondecreasing in r (semicontinuity); every consecutive pair of the rank list is checked.
Per lattice a summary line: members, number of subsets tested, singles/all/natural values, max drop."""
import pickle, sys, os, re, time, itertools, argparse
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import json
import combflat
from combflat import Context, LatticeFamily, fmt, p

ap = argparse.ArgumentParser()
ap.add_argument('n'); ap.add_argument('d', type=int); ap.add_argument('ranks')
ap.add_argument('--fam', default='A,B'); ap.add_argument('--aux', default='1')
ap.add_argument('--nrand', type=int, default=300); ap.add_argument('--pairs', type=int, default=3000)
ap.add_argument('--triples', type=int, default=1500); ap.add_argument('--greedy', type=int, default=2)
ap.add_argument('--bmax', type=int, default=2500); ap.add_argument('--emax', type=float, default=4e7)
ap.add_argument('--bmin', type=int, default=0, help='family B: only lattices whose compressed size exceeds this (the complement of an earlier --bmax run)')
ap.add_argument('--seed', type=int, default=5)
ap.add_argument('--dir', type=int, default=0, help='source factor (0, 1, 2); needed for unequal formats such as 4,5,5')
ap.add_argument('--sources', default='', help='restrict to these source partitions, e.g. "61;52;511", or "pattern:K" = all lam with lam_1 >= d - K except (d)')
ap.add_argument('--maxsub', type=int, default=0, help='with --exhaust: only subsets of at most this many members (0 = all)')
ap.add_argument('--exhaust', type=int, default=0, help='lattices with at most this many members: ALL subsets (levels full and 1) by incremental enumeration instead of sampling')
ap.add_argument('--allsub', type=int, default=0, help='lattices with at most this many members: every subset with every combination of levels (1, g), each by a direct rank (checked before --exhaust)')
ap.add_argument('--keepsat', action='store_true', help='build the thin matrices of saturated members too (by default they are skipped: search() drops them anyway, see LatticeFamily.skip_saturated)')
ap.add_argument('--etrim', action='store_true', help='family E: evaluate only the sample points a grid needs (Context.trim_sizes); emax applies to the trimmed matrix')
ap.add_argument('--no-cache-write', action='store_true', help='read existing flattenings from --cache but do not write new ones (with --single-pass: no disk growth)')
ap.add_argument('--no-ckpt', action='store_true', help='no checkpoints (default: with --single-pass per-member ones in <cache>/<tag>/ckpt_single, see LatticeFamily._ckpt_file; otherwise the built lattice and the enumeration progress in <cache>/<tag>/ckpt_lattice)')
ap.add_argument('--single-pass', action='store_true', help='lattices built in one pass over the members, each member\'s flattenings freed after use (no disk cache needed; see LatticeFamily._build_single)')
ap.add_argument('--a-exclude', default='', help='family A: JSON file {source: ["mu|nu", ...]}, or GLOB[;GLOB] of family-B logs of the same tensors, of members known to be saturated at level 1 on the lowest rank (e.g. from family-B logs, same tensors and flattenings): left out of the lattice (search() would drop them)')
ap.add_argument('--cache', default=os.path.join(os.path.dirname(os.path.abspath(__file__)), 'live', 'cache'))
ap.add_argument('--only-lam', default=''); ap.add_argument('--only-mn', default='')
ap.add_argument('--resume', default=[], action='append', help='log1:log2: skip lattices / components already summarised there (repeatable: the lists are joined, so a job line can name another job\'s logs and the runner still adds its own parts)')
ap.add_argument('--direct-skip', action='store_true', help='before --allsub / --exhaust / the sampled tests: if the full-level sum of the members is direct on the lowest rank and no single drops, report the lattice with maxdrop 0 and skip its subsets (no subset at any level can drop then; see search())')
ap.add_argument('--free-skip', action='store_true', help='implies the --direct-skip check; for a lattice that is not direct, drop the members that are free on the lowest rank (their full-level subspace meets the sum of the others in 0: they never raise a drop) and walk the subsets of the others only (see search())')
ap.add_argument('--prune-sat', action='store_true', help='with --exhaust (implies --enum-undo): rank the full sum at both levels first; where it has the same dim on every rank, skip the subtree of every prefix that already reaches that dim on the lowest rank (no subset in it can drop; counted as tested); also skip the subtree below a member that adds nothing on any rank (its subsets repeat the dims of subsets walked elsewhere)')
ap.add_argument('--enum-cols', action='store_true', help='with --exhaust (implies --enum-undo): rank the full sum at both levels first and walk on the first (its largest dim over the ranks) + EXTRA of the generic coordinates only, as dims() does (the same dims except with probability < p^-EXTRA per subset); each step costs ~ that many columns instead of ncols (4,5,5 dir 0 5111|4311: 6692 / 2864 columns at levels g / 1 instead of 10592, 2026-12-13)')
ap.add_argument('--enum-undo', action='store_true', help='with --exhaust: the depth-first walk keeps one working RREF basis per rank, updated in place and undone on the way back, instead of a copy per depth (same dims; memory about ncols^2 x 4 bytes per rank instead of up to depth times that: 4,5,5 d = 9 dir 0 family B 621|6111, 14 members, ncols 8588, was OOM-killed at 7.8 GB, 2026-12-12)')
ap.add_argument('--skip-mirror', action='store_true', help='family B: skip target (nu, mu) once (mu, nu) is done in this run or in a --resume log.  Only when the two target factors have equal dimension (4,5,5 dir 0; n,n,n): swapping them is then a symmetry of the secant varieties, so a target and its mirror have the same members, sizes and ranks (all 1337 mirror pairs of the d9 logs of such formats agree, 2026-12-12)')
args = ap.parse_args()
LatticeFamily.skip_saturated = not args.keepsat
LatticeFamily.single_pass = args.single_pass
ns = tuple(int(x) for x in args.n.split(',')); ns = ns * 3 if len(ns) == 1 else ns
ranks = [int(x) for x in args.ranks.split(',')]
fams = args.fam.split(','); auxes = [int(x) for x in args.aux.split(',')]
def parse_lam(s):
    return tuple(int(c) for c in s.split('.')) if '.' in s else tuple(int(c) for c in s)
only_sources = None
if args.sources.startswith('pattern:'):
    kk = int(args.sources.split(':')[1])
    from combflat import partitions as _parts
    _src_n = ns[args.dir]
    only_sources = [l for l in _parts(args.d, _src_n) if l[0] >= args.d - kk and l != (args.d,)]
elif args.sources:
    only_sources = [parse_lam(s) for s in args.sources.split(';') if s]
ctx = Context(ns, args.d, ranks, seed=args.seed, dirn=args.dir, cache=args.cache, auxmax=max(auxes), only_sources=only_sources)
if args.single_pass and not args.no_ckpt and ctx.cache:
    LatticeFamily.ckpt_dir = os.path.join(ctx.cache, 'ckpt_single')
elif not args.no_ckpt and ctx.cache:
    # two-pass build: checkpoint each built lattice and the progress of its exhaustive enumeration, removed once the
    # lattice is done (2026-11-20; see LatticeFamily._build_file and search())
    LatticeFamily.ckpt_dir = os.path.join(ctx.cache, 'ckpt_lattice')
    LatticeFamily.ckpt_build = True
ctx.cache_write = not args.no_cache_write
if only_sources is not None:
    print('# restricted to sources %s' % only_sources)
print('# comb_search n=%s d=%d ranks=%s seed=%d dir=%d fam=%s aux=%s exhaust=%d p=%d: %d sources, %d targets, %d ordered components'
      % (args.n, args.d, ranks, args.seed, args.dir, args.fam, auxes, args.exhaust, p, len(ctx.sources), len(ctx.targets), len(ctx.g)))
sys.stdout.flush()
FOUND = []

SEPSINGLE = set()          # (family, member, level) whose single block already separates
NHITS = {}                 # lattice -> [new hits, hits containing a separating single]
MAXPRINT = 20
SEEN = set()               # subsets already reported

def report(fam, S, dims, how, pair):
    """print a separating S if it is NEW: no summand of S separates the same rank pair on its own (other hits are
    only counted).  pair = index i: ranks[i] vs ranks[i+1]."""
    fk = (fam.kind, fam.key, fam.aux, pair)
    skey = fk + tuple(sorted(map(repr, S)))
    if skey in SEEN:
        return
    SEEN.add(skey)
    cnt = NHITS.setdefault(fk, [0, 0])
    if len(S) == 1:
        SEPSINGLE.add(fk + tuple(S[0]))
    elif any(fk + tuple(s) in SEPSINGLE for s in S):
        cnt[1] += 1
        return
    cnt[0] += 1
    if len(S) > 1 and cnt[0] > MAXPRINT:
        return
    ex = fam.exact(S)
    head = 'fam%s%s %s=%s' % (fam.kind, '' if fam.aux == 1 else '(aux=%d)' % fam.aux, 'lam' if fam.kind == 'A' else 'mn',
                              fmt(fam.key) if fam.kind == 'A' else '%s|%s' % (fmt(fam.key[0]), fmt(fam.key[1])))
    line = '*** SEPARATES%s r%d<r%d %s %s %s ranks %s exact=%s (%s)' % ('' if len(S) == 1 else ' NEW', ranks[pair], ranks[pair + 1],
                                                                          head, fam.describe(S), '/'.join(map(str, dims)),
                                                                          '/'.join(map(str, ranks)), ex, how)
    print(line); sys.stdout.flush()
    FOUND.append(line)

def natural_groups(fam):
    """named member subsets: family A by mu, by nu, diagonal, transposed pairs {(mu, nu), (nu, mu)} (the C^5 d=5 family-A
    hit for 7 vs 8 is such a pair); family B by number of rows and by first row."""
    G = {}
    for m in fam.members:
        if fam.kind == 'A':
            mu, nu = m
            G.setdefault('mu=%s' % fmt(mu), []).append(m); G.setdefault('nu=%s' % fmt(nu), []).append(m)
            G.setdefault('diag' if mu == nu else 'offdiag', []).append(m)
            G.setdefault('rows(mu)+rows(nu)=%d' % (len(mu) + len(nu)), []).append(m)
            if mu < nu and (nu, mu) in fam.members:
                G['T(%s,%s)' % (fmt(mu), fmt(nu))] = [m, (nu, mu)]
        else:
            G.setdefault('rows=%d' % len(m), []).append(m); G.setdefault('row1=%d' % m[0], []).append(m)
    return {k: v for k, v in G.items() if 1 < len(v) < len(fam.members)}

def search(fam, rng):
    members = fam.members; m = len(members)
    full = [fam.full(x) for x in members]
    one = [(x, 1) for x in members]
    tested, best = [0], [0, None, None]
    def test(S, how):
        S = list(S)
        if not S:
            return None
        dims = fam.dims(S); tested[0] += 1
        drop = dims[-1] - dims[-2]          # the top pair (r_last - 1 vs r_last) drives the greedy search
        if drop > best[0]:
            best[:] = [drop, S, dims]
        for i in range(len(dims) - 1):
            if dims[i] < dims[i + 1]:
                report(fam, S, dims, how, i)
        return dims
    singles = {}
    for x in members:
        for lev in fam.levels[x]:
            singles[(x, lev)] = test([(x, lev)], 'single')
    if m == 1:
        return tested[0], best, singles, {}
    # a member whose level-1 subspace alone already has the lattice's maximal dimension (fam.rankcap) on the lowest rank
    # saturates every sum containing it, on every rank: drop such members (family A at d=9: every single target of the
    # source (7,1,1) already has rank n1 = 280 on rank 8, and 25000 pairs were all 280/280)
    satm = [x for x in members if singles[(x, min(fam.levels[x]))][0] >= fam.rankcap]
    if satm:
        print('# fam%s%s %s: %d of %d members saturated (dim %d on rank %d at level 1), dropped from the subsets'
              % (fam.kind, '' if fam.aux == 1 else '(aux=%d)' % fam.aux,
                 'lam=' + fmt(fam.key) if fam.kind == 'A' else 'mn=%s|%s' % (fmt(fam.key[0]), fmt(fam.key[1])),
                 len(satm), m, fam.rankcap, ranks[0]))
        sys.stdout.flush()
        members = [x for x in members if x not in satm]; m = len(members)
        for r in fam.mats:                                   # their compressed matrices are never used again
            for x in satm:
                for lev in fam.levels[x]:
                    fam.mats[r].pop((x, lev), None)
        full = [fam.full(x) for x in members]
        one = [(x, 1) for x in members]
        if m <= 1:
            return tested[0], best, singles, {}
    if (args.direct_skip or args.free_skip) and m >= 2:
        # --direct-skip (2026-12-12): if the members' full-level subspaces form a direct sum on the lowest rank (dim of the
        # sum = sum of the single dims) and no single drops, no subset at any level can drop: a sub-sum of subspaces
        # U_x <= V_x (the levels are nested) of a direct sum is direct, so for every such sum S
        # dim_r0(S) = sum of its single dims = the same sum on every higher rank (the singles do not drop) >= dim_r(S) >= dim_r0(S)
        # (dims are nondecreasing in r).  One rank of the full sum instead of the subset walk.  4,5,5 d = 9 dir 0: every
        # finished every-subset target of size 5000..8300 except three is direct (README 2026-12-12 20:30).
        dfull = test(full, 'all')
        s0 = sum(singles[s][0] for s in full)
        if all(len(set(v)) == 1 for v in singles.values()) and dfull[0] == s0:
            d1 = test(one, 'all:1')
            print('#   direct on rank %d: the sum of the %d members at the full level has dim %d = the sum of the single dims '
                  '(level 1: %d): no subset at any level can drop, subset walk skipped' % (ranks[0], m, dfull[0], d1[0]))
            sys.stdout.flush()
            return tested[0], best, singles, {'all': dfull, 'all:1': d1}
        if args.free_skip and all(len(set(v)) == 1 for v in singles.values()):
            # --free-skip (2026-12-12): a member x is free on the lowest rank r0 if its full-level subspace V_x meets the sum
            # of the others in 0 (dim of the full sum - dim of the sum without x = its single dim).  Then for every
            # sum S containing x (any levels: U_x <= V_x meets the sum of the others' U_y in 0 too)
            # dim_r0(S) = dim_r0(S - x) + d(x) and dim_r(S) <= dim_r(S - x) + d(x) (the single does not drop), so
            # drop(S) <= drop(S - x): free members never raise a drop and the subsets of the other members (the core)
            # carry the largest drop.  A free member is in no linear dependency, so removing it frees no other member.
            # One rank of the lowest rank per member; the core is walked as before.
            free = [x for x in members
                    if dfull[0] - fam.dim_on([s for s in full if s[0] != x], ranks[0]) == singles[fam.full(x)][0]]
            if getattr(fam, 'ckpt_dir', None):
                fam._dims_save(force=True)      # the free check's ranks (cached by dim_on) survive a restart (2026-12-13)
            if free:
                core = [x for x in members if x not in free]
                print('#   free on rank %d: %d of %d members meet the sum of the others in 0 (the full sum has dim %d, '
                      'deficiency %d); only the subsets of the other %d members can drop: %s' % (
                          ranks[0], len(free), m, dfull[0], sum(singles[s][0] for s in full) - dfull[0], len(core),
                          ' '.join(fmt(x) if fam.kind == 'B' else '%s,%s' % (fmt(x[0]), fmt(x[1])) for x in core)))
                sys.stdout.flush()
                members = core; m = len(members)
                full = [fam.full(x) for x in members]
                one = [(x, 1) for x in members]
                if m <= 1:
                    return tested[0], best, singles, {'all': dfull}
    if m <= args.allsub:
        # every nonempty subset with every combination of the members' levels (1 and g: mixed levels included), each by
        # a direct rank (fam.dims, blocked modrank) -- for small lattices this is much faster than the RREF walk
        named = {}
        for S in itertools.product(*[[None] + [(x, lev) for lev in fam.levels[x]] for x in members]):
            S = [s for s in S if s is not None]
            if len(S) < 2:
                continue
            dims = test(S, 'allsub')
            if len(S) == m and all(lev == max(fam.levels[x]) for x, lev in S):
                named['all'] = dims
            if len(S) == m and all(lev == 1 for x, lev in S):
                named['all:1'] = dims
        return tested[0], best, singles, named
    if m <= args.exhaust:
        # every subset at the full level (Kronecker spaces whole) and at level 1 (one generic functional each)
        named = {}
        # resumable (2026-11-20): after each complete top-level branch of the depth-first walk (the subsets whose first
        # member is the j-th) the done branches, the number of subsets tested in them, the best drop and the named dims are
        # saved; a relaunch skips those branches and restores the counts, so the summary line is the same.  Since
        # 2026-11-27 also completed deeper branches (paths (j1, .., jk), see LatticeFamily.enumerate) at most every
        # COMB_CKPT_EVERY seconds (default 600), so a restart loses minutes, not a whole top-level branch (~8 h on 15 members)
        ck = fam.ckpt_path('enum', tuple(members), args.maxsub, args.exhaust)
        st = {'done': [], 'tested': 0, 'best': [0, None, None], 'named': {}}
        if ck and os.path.exists(ck):
            try:
                with open(ck, 'rb') as fh:
                    st = pickle.load(fh)
                ntop = sum(1 for l, q in st['done'] if isinstance(q, int) or len(q) == 1)
                print('#   checkpoint %s: %d of %d top-level branches done (+%d deeper), %d subsets' % (
                    os.path.basename(ck), ntop, 2 * m, len(st['done']) - ntop, st['tested']), file=sys.stderr)
            except (OSError, EOFError, KeyError, pickle.UnpicklingError, ValueError):
                st = {'done': [], 'tested': 0, 'best': [0, None, None], 'named': {}}
        lid = (fam.kind, fam.key, fam.aux)
        base0 = tested[0]                                    # the singles' tests (redone on a relaunch)
        tested[0] += st['tested']
        if st['best'][0] > best[0]:
            best[:] = list(st['best'])
        named.update(st['named'])
        for pair, v in st.get('nhits', {}).items():          # hit counts of the done branches (the singles' are included)
            NHITS[lid + (pair,)] = list(v)
        SEEN.update(st.get('seen', ()))
        as_path = lambda q: (q,) if isinstance(q, int) else tuple(q)      # done entries of older checkpoints: ints j
        TRACE = open(os.environ['COMB_TEST_TRACE'], 'a') if os.environ.get('COMB_TEST_TRACE') else None
        nsave = [0]
        def preceding(path):
            # when the branch of `path` is complete, so is every branch before it in the depth-first order: along the
            # path (j1, .., jk), the siblings prefix + (s,) with s < j_t (s from the first index allowed after prefix);
            # recording only `path` (2026-11-27 .. 11-29) made a resume re-walk those (re-testing, never skipping)
            out = [path]
            for t in range(len(path)):
                prefix = path[:t]
                out += [prefix + (s,) for s in range(prefix[-1] + 1 if prefix else 0, path[t])]
            return out
        def save_branch(levname, path):
            # a completed path and the branches before it replace the done paths below them; tests since the enumeration
            # began: the callbacks and the direct re-checks of hits (test() in cb)
            mine = {as_path(q) for l, q in st['done'] if l == levname} | set(preceding(path))
            mine = {q for q in mine if not any(q[:k] in mine for k in range(1, len(q)))}
            st['done'] = [(l, q) for l, q in st['done'] if l != levname] + [(levname, q) for q in sorted(mine)]
            st['tested'] = tested[0] - base0; st['best'] = list(best); st['named'] = dict(named)
            st['nhits'] = {k[3]: list(v) for k, v in NHITS.items() if k[:3] == lid}
            st['seen'] = [k for k in SEEN if k[:3] == lid]
            os.makedirs(os.path.dirname(ck), exist_ok=True)
            with open(ck + '.tmp', 'wb') as fh:
                pickle.dump(st, fh)
            os.replace(ck + '.tmp', ck)
            nsave[0] += 1
            if nsave[0] == int(os.environ.get('COMB_TEST_ABORT_AFTER', '0') or 0):
                os._exit(3)                          # test hook: simulate a container restart after that many saves
        fdim = {}
        cdim = {}
        if args.prune_sat or args.enum_cols:
            # --prune-sat (2026-12-12): the dims of the full sum at both levels; where the full sum has the same dim on every
            # rank, a prefix of the walk that reaches it on the lowest rank has a subtree without drops (see
            # LatticeFamily.enumerate, full_dim): it is counted, not walked.
            # --enum-cols (2026-12-13): every sum walked at a level lies in the full sum at that level, so the first
            # (its largest dim) + EXTRA generic coordinates are injective on all of them (as in dims())
            for lv, S, nm in (('full', full, 'all'), (1, one, 'all:1')):
                dd = test(S, nm)
                named[nm] = dd
                if args.prune_sat and len(set(dd)) == 1:
                    fdim[lv] = dd[0]
                if args.enum_cols:
                    cdim[lv] = max(dd) + combflat.EXTRA
        for lev in ('full', 1):
            def cb(S, dims, lev=lev):
                tested[0] += 1
                if TRACE:
                    print('trace', lev, sorted(map(repr, S)), file=TRACE, flush=True)   # test hook: subsets visited
                drop = dims[-1] - dims[-2]
                if drop > best[0]:
                    best[:] = [drop, list(S), dims]
                if len(S) == m:
                    named['all' if lev == 'full' else 'all:1'] = dims
                if any(dims[i] < dims[i + 1] for i in range(len(dims) - 1)):
                    test(S, 'exhaustive')            # re-checked by a direct rank, then reported
            levname = str(lev)
            fam.enumerate(lev, maxmembers=args.exhaust, callback=cb, maxsize=args.maxsub or None, members=members,
                          done_paths={as_path(q) for l, q in st['done'] if l == levname},
                          on_path=(lambda q, levname=levname: save_branch(levname, q)) if ck else None,
                          every=float(os.environ.get('COMB_CKPT_EVERY', '600')), undo=args.enum_undo or args.prune_sat or args.enum_cols, cols=cdim.get(lev),
                          full_dim=fdim.get(lev), on_prune=lambda S, n: tested.__setitem__(0, tested[0] + n),
                          absorbed=args.prune_sat)
            if getattr(fam, 'enum_dups', None):
                print('#   equal members at level %s (the same subspace on every rank; their subsets are not walked): %s'
                      % (lev, ' '.join('%s=%s' % (fam.describe([j]), fam.describe([i])) for j, i in fam.enum_dups.items())), flush=True)
        return tested[0], best, singles, named
    named = {'all': test(full, 'all'), 'all:1': test(one, 'all:1')}
    for x in members:
        test([y for y in full if y[0] != x], 'all-but-one')
    for name, grp in natural_groups(fam).items():
        grp = [x for x in grp if x in members]
        if len(grp) < 2:
            continue
        named[name] = test([fam.full(x) for x in grp], name)
        test([(x, 1) for x in grp], name + ':1')
    pairs = list(itertools.combinations(full, 2))
    if len(pairs) > args.pairs:
        pairs = [pairs[i] for i in rng.choice(len(pairs), args.pairs, replace=False)]
    for S in pairs:
        test(S, 'pair')
    if m >= 3:
        if m * (m - 1) * (m - 2) // 6 <= args.triples:
            trip = list(itertools.combinations(full, 3))
        else:
            trip = [tuple(full[i] for i in rng.choice(m, 3, replace=False)) for _ in range(args.triples)]
        for S in trip:
            test(S, 'triple')
    for _ in range(args.nrand):
        k = int(rng.integers(2, m + 1))
        idx = rng.choice(m, k, replace=False)
        test([(members[i], int(rng.choice(fam.levels[members[i]]))) for i in idx], 'random')
    for gi in range(args.greedy):
        # greedy: grow S one member at a time (full levels; every second run level 1), keeping the largest drop of the
        # top rank pair (ties: random); incremental RREF, hits re-checked with fam.dims
        cands = full if gi % 2 == 0 else one
        for S, dims in fam.greedy([], cands, rng, lambda dm: dm[-1] - dm[-2]):
            tested[0] += 1
            if any(dims[i] < dims[i + 1] for i in range(len(dims) - 1)) or dims[-1] - dims[-2] > best[0]:
                test(S, 'greedy')
    return tested[0], best, singles, named

def summary(fam, tested, best, singles, named, secs):
    sv = ' '.join('%s:%s' % (fam.describe([s])[1:-1], '/'.join(map(str, v))) for s, v in singles.items())
    nv = ' '.join('%s:%s' % (k, '/'.join(map(str, v))) for k, v in named.items() if v is not None)
    head = 'fam%s%s %s=%s' % (fam.kind, '' if fam.aux == 1 else '(aux=%d)' % fam.aux, 'lam' if fam.kind == 'A' else 'mn',
                              fmt(fam.key) if fam.kind == 'A' else '%s|%s' % (fmt(fam.key[0]), fmt(fam.key[1])))
    cnt = [sum(v[i] for k, v in NHITS.items() if k[:3] == (fam.kind, fam.key, fam.aux)) for i in (0, 1)]
    print('%s members=%d size=%d tested=%d maxdrop=%d%s new_hits=%d hits_with_separating_single=%d  singles: %s  named: %s  (%.1fs)'
          % (head, len(fam.members), fam.size, tested, best[0],
             '' if not best[0] else ' at %s %s' % (fam.describe(best[1]), '/'.join(map(str, best[2]))), cnt[0], cnt[1], sv, nv, secs))
    sys.stdout.flush()

# --resume: lattices and family-E components that already have a summary (or SKIPPED) line in an earlier log of the
# same command are skipped (a container restart kills the run); the final totals then count this run's hits only
DONE = set()
for lf in ':'.join(args.resume).split(':'):
    if lf and os.path.exists(lf):
        for l in open(lf):
            m = re.match(r'fam([AB])(?:\(aux=(\d+)\))? (?:lam|mn)=(\S+) (?:members=|aux=(\d+) SKIPPED)', l)
            if m:
                DONE.add((m.group(1), int(m.group(2) or m.group(4) or 1), m.group(3)))
            elif l.startswith('famE '):
                DONE.add(('E', l[5:].split(' g=')[0]))
if DONE:
    print('# resume: %d lattices / components already done' % len(DONE)); sys.stdout.flush()

T0 = time.time()
def a_exclude_from_logs(globs):
    """{source: set of 'mu|nu'} of family-A members saturated at level 1 on the lowest rank according to family-B (aux 1)
    summary lines of the same tensors ('famB mn=MU|NU ... singles: LAM:[1/g:]d/d ...', d_lowest = n1(LAM)); the rank of
    a flattening does not depend on the side the lattice lives on (combined_d9/a_exclude.py, 2026-11-03)."""
    import glob as _g
    out, seen = {}, set()
    for f in sorted(x for gl in globs.split(';') for x in _g.glob(gl)):
        for l in open(f):
            mm = re.match(r'famB mn=(\S+) members=\d+ .*?singles: (.*?)  named', l)
            if not mm or mm.group(1) in seen:
                continue
            seen.add(mm.group(1))
            toks, i = mm.group(2).split(), 0
            while i < len(toks):
                a = toks[i].split(':')
                d1, i = (int(a[2].split('/')[0]), i + 2) if len(a) == 3 else (int(a[1].split('/')[0]), i + 1)
                lam = tuple(int(x) for x in (a[0].split('.') if '.' in a[0] else a[0]))
                if lam in ctx.sources and d1 >= ctx.n1(lam):
                    out.setdefault(a[0], set()).add(mm.group(1))
    print('# --a-exclude: %d family-B targets read from %s' % (len(seen), globs)); sys.stdout.flush()
    return out
AEXCL = {} if not args.a_exclude else ({k: set(v) for k, v in json.load(open(args.a_exclude)).items()}
                                       if args.a_exclude.endswith('.json') else a_exclude_from_logs(args.a_exclude))
if 'A' in fams:
    only = [tuple(int(c) for c in s.split('.')) if '.' in s else tuple(int(c) for c in s) for s in args.only_lam.split(';') if s]
    for lam in sorted(ctx.sources, key=lambda l: ctx.n1(l)):
        if only and lam not in only:
            continue
        for aux in auxes:
            if ('A', aux, fmt(lam)) in DONE:
                continue
            t0 = time.time()
            amem = None
            if aux == 1 and AEXCL.get(fmt(lam)):      # level-1 saturation of aux 1 (aux 2 has rankcap 2 n1)
                cand = [mn for mn in ctx.targets if (lam,) + mn in ctx.g]
                amem = [mn for mn in cand if '%s|%s' % (fmt(mn[0]), fmt(mn[1])) not in AEXCL[fmt(lam)]]
                print('# famA%s lam=%s: %d of %d members left out (saturated at level 1 on rank %d according to %s)'
                      % ('' if aux == 1 else '(aux=%d)' % aux, fmt(lam), len(cand) - len(amem), len(cand), ranks[0], args.a_exclude))
                sys.stdout.flush()
            fam = LatticeFamily(ctx, 'A', lam, aux=aux, levels='ends', members=amem)
            ctx.drop()                  # the search needs only fam.mats; the flattenings of all targets of lam can be GB
            res = search(fam, np.random.default_rng([args.seed, 21, aux] + list(lam)))
            summary(fam, *res, time.time() - t0)
            fam.ckpt_cleanup()
        ctx.drop()
if 'B' in fams:
    def parse_mn(s):
        a, b = s.split('|')
        return tuple(tuple(int(c) for c in x) for x in (a, b))
    only = [parse_mn(s) for s in args.only_mn.split(';') if s]
    tdims = [ns[i] for i in range(3) if i != args.dir]
    mirror_ok = args.skip_mirror and tdims[0] == tdims[1]
    if args.skip_mirror and not mirror_ok:
        print('# --skip-mirror ignored: the target factors have unequal dimensions %s' % tdims); sys.stdout.flush()
    seen = set()                        # (aux, mn) summarised in this run
    for mn in sorted(ctx.targets, key=lambda mn: ctx.K[mn]):
        if only and mn not in only:
            continue
        for aux in auxes:
            if ('B', aux, '%s|%s' % (fmt(mn[0]), fmt(mn[1]))) in DONE:
                continue
            if mirror_ok and mn[0] != mn[1]:
                mkey = '%s|%s' % (fmt(mn[1]), fmt(mn[0]))
                if ('B', aux, mkey) in DONE or (aux, mn[::-1]) in seen:
                    print('famB mn=%s|%s aux=%d SKIPPED (mirror of %s, done: same members and ranks under the swap of the two target factors)'
                          % (fmt(mn[0]), fmt(mn[1]), aux, mkey))
                    sys.stdout.flush()
                    continue
            t0 = time.time()
            nmem = sum(1 for lam in ctx.sources if (lam,) + mn in ctx.g)
            bound = min(aux * (ctx.K[mn] - 8), ctx.capB[mn])
            if bound + 8 <= args.bmin:
                continue
            if bound + 8 > args.bmax:
                print('famB mn=%s|%s aux=%d SKIPPED (compressed size %d > bmax %d; %d sources)' % (fmt(mn[0]), fmt(mn[1]), aux, bound + 8, args.bmax, nmem))
                continue
            fam = LatticeFamily(ctx, 'B', mn, aux=aux, levels='ends')
            res = search(fam, np.random.default_rng([args.seed, 22, aux] + list(mn[0]) + [0] + list(mn[1])))
            summary(fam, *res, time.time() - t0)
            fam.ckpt_cleanup()
            seen.add((aux, mn))
        ctx.drop()
def etrim_grids(tri, g):
    """family E with --etrim (2026-12-14): the k x l grids of tri (2 <= k, l <= g) on trimmed samples, rank by rank.
    A grid's rank is at most its bound min(k n1, l n23) and nondecreasing in the tensor rank (semicontinuity), so once
    an exact grid reaches its bound on a rank it has it on every higher rank (not recomputed).  A grid at full row rank
    k n1 forces every k x l' grid, l' > l, to k n1 on every rank (restricting a generic Psi to l of the l' columns
    of Y gives a block of the k x l' matrix), and one at full column rank l n23 every k' x l grid, k' > k; those are
    reported as 'a/b(sat)' without computing them, inside or beyond emax.  The flattenings are evaluated one tensor rank
    at a time, at the sample points of the grids still open on that rank only."""
    lam, mn = tri[0], tri[1:]
    n1, n23 = ctx.n1(lam), ctx.n23(mn)
    grids = [(k, l) for k in range(2, g + 1) for l in range(2, g + 1)]
    size = {kl: ctx.trim_sizes(tri, *kl) for kl in grids}
    bound = {(k, l): min(k * n1, l * n23) for k, l in grids}
    fit = {kl for kl in grids if kl[0] * size[kl][0] * kl[1] * size[kl][1] <= args.emax}
    dims = {kl: [] for kl in grids}
    sat = {}                                      # (k, l) -> value forced by a smaller grid
    for ir, r in enumerate(ranks):
        todo = []
        for kl in grids:
            if kl in sat or kl not in fit:
                continue
            if ir and dims[kl] and dims[kl][-1] == bound[kl] and size[kl][2]:
                dims[kl].append(bound[kl]); continue
            if ir == 0 or len(dims[kl]) == ir:
                todo.append(kl)
        if todo:
            F = ctx.flats_trim(tri, r, max(size[kl][0] for kl in todo), max(size[kl][1] for kl in todo))
            for kl in grids:                      # in order, so that forced grids are known before they are reached
                if kl not in todo or kl in sat:
                    continue
                dims[kl].append(ctx.grid_rank_trim_one(tri, kl[0], kl[1], F, r))
                if ir == 0 and size[kl][2]:
                    k, l = kl
                    if dims[kl][0] == k * n1:
                        for l2 in range(l + 1, g + 1):
                            sat.setdefault((k, l2), k * n1)
                    if dims[kl][0] == l * n23:
                        for k2 in range(k + 1, g + 1):
                            sat.setdefault((k2, l), l * n23)
            del F
    out = []
    for kl in grids:
        k, l = kl
        if kl in sat and not dims[kl]:
            out.append('%dx%d:%s(sat)' % (k, l, '/'.join([str(sat[kl])] * len(ranks)))); continue
        if not dims[kl]:
            out.append('%dx%d:skip' % (k, l)); continue
        d, ex = dims[kl], size[kl][2]
        out.append('%dx%d:%s%s' % (k, l, '/'.join(map(str, d)), '' if ex else '(inexact)'))
        for i in range(len(d) - 1):
            if d[i] < d[i + 1]:
                line = '*** SEPARATES r%d<r%d famE %s g=%d k=%d l=%d %s ranks %s exact=%s' % (ranks[i], ranks[i + 1], tri, g, k, l, '/'.join(map(str, d)), '/'.join(map(str, ranks)), ex)
                print(line); FOUND.append(line)
    return out
if 'E' in fams:
    for tri in sorted(ctx.g, key=lambda t: ctx.g[t] * ctx.N1[t[0]] * ctx.K[t[1:]]):
        g = ctx.g[tri]
        if g < 2 or ('E', str(tri)) in DONE:
            continue
        lam, mn = tri[0], tri[1:]
        t0 = time.time(); out = []
        if args.etrim:
            out = etrim_grids(tri, g)
        for k in range(2, g + 1):
            for l in range(2, g + 1):
                if args.etrim:
                    continue
                if k * ctx.N1[lam] * l * ctx.K[mn] > args.emax:
                    out.append('%dx%d:skip' % (k, l)); continue
                dims, ex = ctx.block_rank([(lam, k)], [(mn, l)])
                out.append('%dx%d:%s%s' % (k, l, '/'.join(map(str, dims)), '' if ex else '(inexact)'))
                for i in range(len(dims) - 1):
                    if dims[i] < dims[i + 1]:
                        line = '*** SEPARATES r%d<r%d famE %s g=%d k=%d l=%d %s ranks %s exact=%s' % (ranks[i], ranks[i + 1], tri, g, k, l, '/'.join(map(str, dims)), '/'.join(map(str, ranks)), ex)
                        print(line); FOUND.append(line)
        print('famE %s g=%d dims=(%d,%d) %s (%.1fs)' % (tri, g, ctx.n1(lam), ctx.n23(mn), ' '.join(out), time.time() - t0))
        sys.stdout.flush()
        ctx.drop([tri])
        # the full-size target sample-point minors (Context.pm_tgt, ~8 MB per target at K = 16000 for 5x5x5, used here
        # only for basis()'s cost estimates) are cached per target forever, and components come in size order with the
        # targets interleaved, so they piled up (d9_555_E_p5 grew to 5.9 GB and was OOM-killed): free them after each
        # component; they are recomputed from the same seed in ~0.2 s when needed (2026-12-16).
        ctx._pm_tgt.clear()
for i in range(len(ranks) - 1):
    nnew = sum(v[0] for k, v in NHITS.items() if k[3] == i); nold = sum(v[1] for k, v in NHITS.items() if k[3] == i)
    nsing = sum(1 for s in SEPSINGLE if s[3] == i)
    print('n=%s d=%d rank %d vs %d total %.0fs: separating singles %d, NEW combined hits %d (printed: first %d per lattice), hits containing a separating single %d'
          % (args.n, args.d, ranks[i], ranks[i + 1], time.time() - T0, nsing, nnew - nsing, MAXPRINT, nold))
print('FOUND (printed lines): %d' % len(FOUND))
