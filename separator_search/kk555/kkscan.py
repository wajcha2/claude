"""Scan Kronecker-Koszul (k=2) and Koszul (k=1) flattenings of stacked isotypic tensors.
usage: python3 kkscan.py n d r_lo,r_mid,r_hi --comps "l|m|n;..." | --all [--gmin 2]
         --ms mA,mB,mC (orbit points per plain factor) --merge s|all|gen (factor carrying the multiplicity space;
         gen = one generic functional, no stacking) [--q Q: project merged factor to Q dims] --ks 1,2 --dpmax 2
         --cap 3000 --minside 16 --maxtot 2e7 --seed 1
Prints per (component, merge, config, mask) the ranks at r_hi, r_mid (and r_lo + 2nd r_mid sample if r_mid < r_hi).
A line with '*** SEP' = rank(r_mid) < rank(r_hi) on two independent r_mid samples."""
import argparse, sys, time, math
import faulthandler, signal; faulthandler.register(signal.SIGUSR1)
import numpy as np
from kkgen import *

def parse_comp(s):
    return tuple(tuple(int(c) for c in part) for part in s.split('|'))

ap = argparse.ArgumentParser()
ap.add_argument('n', type=int); ap.add_argument('d', type=int); ap.add_argument('rs')
ap.add_argument('--comps', default=''); ap.add_argument('--all', action='store_true'); ap.add_argument('--gmin', type=int, default=2)
ap.add_argument('--gmax', type=int, default=99)
ap.add_argument('--ms', default='4,4,4'); ap.add_argument('--merge', default='all'); ap.add_argument('--q', type=int, default=0)
ap.add_argument('--ks', default='2'); ap.add_argument('--dpmax', type=int, default=2)
ap.add_argument('--cap', type=int, default=3000); ap.add_argument('--minside', type=int, default=16)
ap.add_argument('--maxtot', type=float, default=2e7); ap.add_argument('--seed', type=int, default=1)
ap.add_argument('--mfull', action='store_true', help='cap each m_i at dim S_lam_i (never above)')
ap.add_argument('--family', default='tang', help='tang: one 2-block, singleton dp<=1; tang2: <=2 two-blocks; all')
ap.add_argument('--maxmasks', type=int, default=6)
ap.add_argument('--resume', default='', help='log files (colon-sep): skip (component, merge) summary lines found there')
ap.add_argument('--lo_check', type=int, default=1500, help='also rank at r_lo for unsaturated flattenings with side <= this')
ap.add_argument('--auto', default='', help='mbig,msmall: largest factor -> mbig points, others min(dim, msmall)')
ap.add_argument('--small2', type=int, default=0, help='keep only components whose 2nd smallest dim <= this')
ap.add_argument('--mindim', type=int, default=1)
ap.add_argument('--only', default='', help='substring filter on config desc')
a = ap.parse_args()
n, d = a.n, a.d
rlo, rmid, rhi = (int(x) for x in a.rs.split(','))
ms0 = [int(x) for x in a.ms.split(',')]
ks = [int(x) for x in a.ks.split(',')]
if a.all:
    comps = [lam for lam in itertools.combinations_with_replacement(partitions(d, n), 3) if a.gmin <= kronecker(*lam) <= a.gmax]
    if a.small2:
        comps = [lam for lam in comps if sorted(dim_schur(l, n) for l in lam)[1] <= a.small2 and min(dim_schur(l, n) for l in lam) >= a.mindim]
    comps.sort(key=lambda lam: (sorted(dim_schur(l, n) for l in lam)[1], kronecker(*lam)))
else:
    comps = [parse_comp(s) for s in a.comps.split(';') if s]
print('# kkscan n=%d d=%d r=%s ms=%s merge=%s q=%d ks=%s dpmax=%d cap=%d minside=%d seed=%d p=%d  %d comps' % (
    n, d, a.rs, ms0, a.merge, a.q, ks, a.dpmax, a.cap, a.minside, a.seed, P, len(comps))); sys.stdout.flush()
nsep = 0
DONE = set()
import re
for lf in a.resume.split(':'):
    if lf and os.path.exists(lf):
        for l in open(lf):
            mt = re.match(r'lam=(\S+) g=\d+ dims=.* ms=(\[[^\]]*\]) merge=(\S+) Y', l)
            if mt: DONE.add((mt.group(1), mt.group(2), mt.group(3)))
for lam in comps:
    t0 = time.time()
    rng = np.random.default_rng(a.seed)
    g = kronecker(*lam); dims = [dim_schur(l, n) for l in lam]
    ms = [min(m, dd) for m, dd in zip(ms0, dims)]
    if a.auto:
        mb, msm = (int(x) for x in a.auto.split(','))
        ib = int(np.argmax(dims)); ms = [min(dims[i], mb if i == ib else msm) for i in range(3)]
    rv = lambda r: tuple(rng.integers(0, P, (r, n)) for _ in range(3))
    V = {'hi': rv(rhi), 'mid': rv(rmid), 'mid2': rv(rmid), 'lo': rv(rlo)}
    try:
        fills = find_fills(lam, n, g, rng, V['hi'])
    except AssertionError:
        for s in (['gen'] if g == 1 else ([0, 1, 2] if a.merge == 'all' else [x if x == 'gen' else int(x) for x in a.merge.split(',')])):
            print('lam=%s g=%d dims=%s ms=%s merge=%s Y(): SKIPPED (no nonzero filling found)' % ('|'.join(''.join(map(str, l)) for l in lam), g, dims, ms, s))
        sys.stdout.flush(); continue
    gs = [rng.integers(0, P, (ms[i], n, n)) for i in range(3)]
    Y4 = {key: stacked_Y4(lam, fills, v, *gs) for key, v in V.items()}
    tY = time.time() - t0
    merges = [0, 1, 2] if a.merge == 'all' else [x if x == 'gen' else int(x) for x in a.merge.split(',')]
    if g == 1: merges = ['gen']
    for s in merges:
        if ('|'.join(''.join(map(str, l)) for l in lam), str(ms), str(s)) in DONE: continue
        if s == 'gen':
            c = rng.integers(0, P, g)
            Ys = {key: np.tensordot(c, Y, axes=([0], [0])) % P for key, Y in Y4.items()}
        else:
            R = None
            if a.q and a.q < g * ms[s]:
                R = rng.integers(0, P, (a.q, g * ms[s]))
            Ys = {key: merge(Y, s, R=R) for key, Y in Y4.items()}
        ds = Ys['hi'].shape
        nf = 0; best = None; nuns = 0; nlo = 0; lo_best = None
        for k in ks:
            for cfg in all_configs(ds, k, a.dpmax):
                dsc = desc(cfg)
                if a.only and a.only not in dsc: continue
                if k == 2 and a.family != 'all':
                    nb2 = sum(1 for (i, cp, dp) in cfg if len(cp) == 2)
                    if nb2 > (1 if a.family == 'tang' else 2): continue
                    if a.family == 'tang' and any(len(cp) == 1 and dp > 1 for (i, cp, dp) in cfg): continue
                    if a.family == 'tang1' and (nb2 != 1 or sum(dp for (i, cp, dp) in cfg if len(cp) == 1) > 1): continue
                sizes = cfg_sizes(cfg, ds)
                if math.prod(sizes) > a.maxtot: continue
                mks = masks_of(sizes, a.cap, a.minside, space_perms(cfg, k))
                if not mks: continue
                if a.maxmasks:
                    def bal(mk):
                        dm = math.prod(sizes[j] for j in range(len(sizes)) if mk >> j & 1)
                        return -min(dm, math.prod(sizes) // dm)
                    mks = sorted(mks, key=bal)[:a.maxmasks]
                Tt = {}
                Tt['mid'] = kk_tensor(Ys['mid'], cfg, k)[0]
                for mk in mks:
                    Fm = flat(Tt['mid'], mk); side = min(Fm.shape); rm = modrank(Fm); nf += 1
                    if nf % 200 == 0 and os.environ.get('PROG'): print('  .. %d flats %.0fs %s' % (nf, time.time() - t0, Fm.shape)); sys.stdout.flush()
                    if rm == side: continue
                    if 'hi' not in Tt: Tt['hi'] = kk_tensor(Ys['hi'], cfg, k)[0]
                    rh = modrank(flat(Tt['hi'], mk))
                    tag = ''
                    if rm < rh:
                        for key in ('mid2', 'lo'):
                            if key not in Tt: Tt[key] = kk_tensor(Ys[key], cfg, k)[0]
                        rm2 = modrank(flat(Tt['mid2'], mk)); rl = modrank(flat(Tt['lo'], mk))
                        tag = '  ranks lo/mid/mid2/hi %d/%d/%d/%d' % (rl, rm, rm2, rh)
                        if rm2 < rh: tag += '   *** SEP %d|%d' % (rmid, rhi); nsep += 1
                        print('lam=%s merge=%s Y%s k=%d [%s] mask %s side %d%s' % ('|'.join(''.join(map(str, l)) for l in lam), s, ds, k, dsc,
                              format(mk, '0%db' % len(sizes))[::-1], side, tag)); sys.stdout.flush()
                    else:
                        nuns += 1
                        if a.lo_check and side <= a.lo_check:
                            if 'lo' not in Tt: Tt['lo'] = kk_tensor(Ys['lo'], cfg, k)[0]
                            rl = modrank(flat(Tt['lo'], mk))
                            if rl < rm:
                                nlo += 1
                                if lo_best is None or rm - rl > lo_best[0]: lo_best = (rm - rl, dsc, mk, rl, rm, rh, side)
                    if rm >= rh and rh < side and (best is None or side - rh > best[0]):
                        best = (side - rh, dsc, mk, rh, side)
        print('lam=%s g=%d dims=%s ms=%s merge=%s Y%s: %d flattenings (%d unsaturated), max generic deficiency %s; sensitive to r_lo|r_mid: %d, best %s (Y %.0fs, total %.0fs)' % (
            "|".join("".join(map(str, l)) for l in lam), g, dims, ms, s, ds, nf, nuns, best, nlo, lo_best, tY, time.time() - t0)); sys.stdout.flush()
print("# done, %d SEP" % nsep)
