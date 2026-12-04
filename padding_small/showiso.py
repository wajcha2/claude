import json, sys
for i in range(1, int(sys.argv[1]) + 1):
    f = 'outiso/j%d.json' % i
    L = [l for l in open(f) if l.startswith('{')]
    if not L: print(i, 'not done'); continue
    d = json.loads(L[-1]); pr = d['prof']; r, k = d['r'], d['k']
    print(i, d['n'], d['lam'], ''.join(map(str, d['small'])), 'r', r, 'k', k, 'sigma', pr['gen%d' % (r + k)]['H'], pr['gen%db' % (r + k)]['H'],
          'gen', pr['gen%d' % (r + k + 1)]['H'], 'pad', pr['pad r=%d' % r]['H'], pr['pad r=%d' % (r + 1)]['H'], 'SEP' if d['separates'] else '-')
