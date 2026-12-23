"""collect sweep results (gN, HN, VN per direction) from the sweep logs; list components with g>=3 where a
partial stack could matter (stack rank != generic rank on some tensor) or where data is missing."""
import re, glob, sys, ast, os, json
IF = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../isotypic_flattenings')
pat = re.compile(r'^lam=(\(.*?\)) g=(\d+) dims=(\(.*?\))\s+(.*?)\s+span=')
def collect(files):
    D = {}
    for f in files:
        for l in open(f):
            m = pat.match(l)
            if not m or 'NOT CHECKED' in l: continue
            lam = ast.literal_eval(m.group(1)); g = int(m.group(2)); dims = ast.literal_eval(m.group(3))
            e = D.setdefault(lam, {'g': g, 'dims': dims, 'res': {}, 't': {}})
            tm = re.search(r'\(([\d.]+)s\)', l)
            kind = 'V' if ' V1:' in l else 'H'
            if tm: e['t'][kind] = float(tm.group(1))
            for tok in m.group(4).split():
                k, v = tok.split(':'); e['res'][k] = tuple(int(x) for x in v.split('/'))
    return D
SETS = {
 ('455', 6): ['hwv455_d6_w*.log', 'hwv455V_d6.log'],
 ('455', 7): ['hwv455_d7_w*.log', 'hwv455V_d7.log'],
 ('455', 8): ['hwv455_d8*_w*.log', 'hwv455V_d8*.log'],
 ('455', 9): ['hwv455_d9*_w*.log', '../separator_search/v455*/logs/*.log'],
 ('555', 6): ['hwv5_gap_done.log'],
 ('555', 7): ['hwv5_gap_done.log', 'hwv5_d7_V_done.log'],
 ('555', 8): ['hwv5_d8_full*.log', 'hwv5_d8_prom*.log', 'hwv5_d8_V_done.log'],
}
if __name__ == '__main__':
    out = {}
    for (fmt, d), gl in SETS.items():
        files = sorted(set(sum((glob.glob(os.path.join(IF, x)) for x in gl), [])))
        D = collect(files)
        D = {lam: e for lam, e in D.items() if sum(lam[0]) == d}
        n3 = sum(1 for e in D.values() if e['g'] >= 3)
        cand = []
        for lam, e in D.items():
            if e['g'] < 3: continue
            for t in range(3):
                gk = 'g%d' % (t + 1)
                for S in 'HV':
                    sk = '%s%d' % (S, t + 1)
                    gv, sv = e['res'].get(gk), e['res'].get(sk)
                    status = 'missing' if gv is None or sv is None else ('gap' if gv != sv else 'flat')
                    if status != 'flat':
                        cand.append((fmt, d, str(lam), e['g'], list(e['dims']), t, S, gv, sv, status, e['t'].get(S, e['t'].get('H'))))
        print(fmt, d, 'files', len(files), 'components', len(D), 'g>=3', n3, 'candidates', len(cand),
              'gap', sum(c[9] == 'gap' for c in cand), 'missing', sum(c[9] == 'missing' for c in cand))
        out['%s_%d' % (fmt, d)] = cand
    json.dump(out, open('candidates.json', 'w'), indent=0)

def refine(c, ns):
    """drop (component, direction, stack) whose full stack has full rank in the stacking dimension on the rank-r_low
    tensor (then every prefix has full rank too: flat profile).  Returns (keep, saturated, caps)."""
    fmt, d, lam, g, dims, t, S, gv, sv, status = c[:10]
    n1 = dims[t]; n23 = dims[(t + 1) % 3] * dims[(t + 2) % 3]
    stackdim = g * n1 if S == 'V' else g * n23
    cap = min(stackdim, n23 if S == 'V' else n1)
    if sv is not None and sv[0] == stackdim:
        return False, None, cap
    sat = sv is not None and sv[0] == sv[1] == cap
    return True, sat, cap
