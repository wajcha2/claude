"""summary of partial-stack logs: counts per stage, separations, and profiles that are not of the trivial shape
rank_k = min(k * rank_1, rank_g) (only those can hide a partial separation in principle)."""
import glob, re, ast, collections, os
os.chdir(os.path.dirname(os.path.abspath(__file__)))
pat = re.compile(r'^lam=(\(.*?\)) g=(\d+) dims=(\(.*?\))\s+(.*?)\s+\(([\d.]+)s\)')
seen = {}
for lf in sorted(glob.glob(os.environ.get('LOGS', '/home/user/partial_run/logs') + '/*.log')):
    st = re.sub(r'_w\d+\.log$', '', os.path.basename(lf))
    for l in open(lf):
        m = pat.match(l)
        if m:
            seen[(st, m.group(1))] = (int(m.group(2)), ast.literal_eval(m.group(3)), m.group(4), float(m.group(5)), l)
cnt = collections.Counter(); secs = collections.Counter(); seps = []; odd = []; notes = []
for (st, lam), (g, dims, body, t, l) in sorted(seen.items()):
    cnt[st] += 1; secs[st] += t
    if 'SEPARATES' in l: seps.append(l.strip())
    for tok in body.split():
        if ':' not in tok or tok.startswith('d'):
            notes.append((st, lam, tok)); continue
        k, v = tok.split(':')
        if '/' not in v: notes.append((st, lam, tok)); continue
        a, b = [list(map(int, x.split(','))) for x in v.split('/')]
        for prof in (a, b):
            triv = [min((i + 1) * prof[0], prof[-1]) for i in range(len(prof))]
            if prof != triv:
                odd.append((st, lam, k, a, b)); break
for st in sorted(cnt):
    print('%-28s %5d components  %8.0f s' % (st, cnt[st], secs[st]))
print('SEPARATIONS:', len(seps))
for s in seps: print('  ', s)
print('non-trivial-shape profiles (rank_k != min(k rank_1, rank_g)):', len(odd))
for o in odd: print('  ', o)
print('skipped/notes:', len(notes))
for n in notes[:50]: print('  ', n)
