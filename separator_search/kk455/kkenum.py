"""Enumerate Kronecker-Koszul flattenings (Dolezalek-Michalek, arXiv 2602.12762, Sec. 3) of T in V_0 (x) V_1 (x) V_2
and keep those whose border-rank bound F(q) * prod_b C(d_i - m_b, d'_b) (Cor. 3.5) is below the matrix size
min(dim dom, dim cod) for the best balanced flattening.  A config: k copies; for each factor i a set partition of [k]
into blocks b (|b| = m_b) with an exterior-power shift d'_b >= 0 (m_b + d'_b <= d_i).  Spaces of T_pi:
Lambda^{m_b + d'_b} V_i and Lambda^{d'_b} V_i^* per block.  F(q) = chromatic polynomial of the union of the cliques b.
Configs where a permutation of the copies fixing every block acts by -1 are dropped (T_pi = 0, Example 3.6)."""
import sys, itertools, math
from functools import lru_cache

def set_partitions(s):
    s = list(s)
    if not s:
        yield []
        return
    first, rest = s[0], s[1:]
    for p in set_partitions(rest):
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i + 1:]
        yield [[first]] + p

def chromatic(k, edges, q):
    # count proper colourings (k <= 6, brute force over colour classes via deletion-contraction would be faster;
    # k is small, use direct DP over vertices)
    adj = [set() for _ in range(k)]
    for u, v in edges:
        adj[u].add(v); adj[v].add(u)
    # chromatic polynomial evaluated by counting with symmetry: q may be ~10 and k <= 5 -> q^k <= 1e5
    cnt = 0
    def rec(v, col):
        nonlocal cnt
        if v == k:
            cnt += 1; return
        for c in range(q):
            if all(col[u] != c for u in adj[v] if u < v):
                col.append(c); rec(v + 1, col); col.pop()
    rec(0, [])
    return cnt

def best_split(dims, cap):
    """max over bipartitions of min(prod dom, prod cod) with both <= cap (dims: list of space dims > 1)"""
    best = (0, None)
    n = len(dims)
    tot = math.prod(dims)
    for mask in range(1 << n):
        if mask & 1:            # fix the first space in the codomain (symmetry)
            continue
        dm = math.prod(dims[i] for i in range(n) if mask >> i & 1)
        cd = tot // dm
        if dm > cap or cd > cap:
            continue
        v = min(dm, cd)
        if v > best[0]:
            best = (v, mask)
    return best

def canon(k, parts):
    best = None
    for perm in itertools.permutations(range(k)):
        key = tuple(tuple(sorted((tuple(sorted(perm[t] for t in b)), dp) for b, dp in pi)) for pi in parts)
        if best is None or key < best:
            best = key
    return best

def vanishes(k, parts):
    for perm in itertools.permutations(range(k)):
        if all(set(perm[t] for t in b) == set(b) for pi in parts for b, _ in pi):
            sign = 1
            for pi in parts:
                for b, _ in pi:
                    sub = [perm[t] for t in sorted(b)]
                    # sign of the permutation sub of the sorted block
                    srt = sorted(b); idx = [srt.index(x) for x in sub]
                    inv = sum(1 for i in range(len(idx)) for j in range(i + 1, len(idx)) if idx[i] > idx[j])
                    sign *= (-1) ** inv
            if sign == -1:
                return True
    return False

def enum(ds, q, kmax, dpmax, cap, ratio_max=1.0):
    out, seen = [], set()
    for k in range(1, kmax + 1):
        P = list(set_partitions(range(k)))
        for combo in itertools.product(P, repeat=3):
            # d' choices per block
            blocks = [(i, tuple(b)) for i in range(3) for b in combo[i]]
            ranges = [range(0, min(dpmax, ds[i] - len(b)) + 1) if len(b) <= ds[i] else range(0) for i, b in blocks]
            for dps in itertools.product(*ranges):
                parts = [[] for _ in range(3)]
                for (i, b), dp in zip(blocks, dps):
                    parts[i].append((b, dp))
                edges = set()
                for (i, b), dp in zip(blocks, dps):
                    for u, v in itertools.combinations(b, 2):
                        edges.add((u, v))
                F = chromatic(k, edges, q)
                bound = F * math.prod(math.comb(ds[i] - len(b), dp) for (i, b), dp in zip(blocks, dps))
                spaces = []
                for (i, b), dp in zip(blocks, dps):
                    spaces.append(('L%d^%d' % (i, len(b) + dp), math.comb(ds[i], len(b) + dp)))
                    if dp:
                        spaces.append(('L%d*^%d' % (i, dp), math.comb(ds[i], dp)))
                sp = [s for s in spaces if s[1] > 1]
                if not sp or bound >= ratio_max * math.isqrt(math.prod(s[1] for s in sp)):
                    continue
                key = canon(k, parts)
                if key in seen:
                    continue
                seen.add(key)
                if vanishes(k, parts):
                    continue
                mn, mask = best_split([s[1] for s in sp], cap)
                if mn == 0 or bound >= ratio_max * mn:
                    continue
                dom = [sp[j][0] for j in range(len(sp)) if mask >> j & 1]
                cod = [sp[j][0] for j in range(len(sp)) if not mask >> j & 1]
                out.append((bound / mn, k, key, bound, mn, dom, cod))
    out.sort()
    return out

if __name__ == '__main__':
    ds = tuple(int(x) for x in sys.argv[1].split(','))
    q = int(sys.argv[2]); kmax = int(sys.argv[3]); dpmax = int(sys.argv[4]) if len(sys.argv) > 4 else 2
    cap = int(float(sys.argv[5])) if len(sys.argv) > 5 else 6000
    res = enum(ds, q, kmax, dpmax, cap)
    print('# format %s q=%d k<=%d dp<=%d cap=%d: %d configs with bound < min(dom, cod)' % (ds, q, kmax, dpmax, cap, len(res)))
    for r in res[:40]:
        ratio, k, key, bound, mn, dom, cod = r
        desc = '; '.join('V%d:' % i + ','.join('{%s}%s' % (''.join(str(t + 1) for t in b), ('+%d' % dp if dp else '')) for b, dp in key[i]) for i in range(3))
        print('ratio %.3f k=%d bound %d min %d  [%s]  dom %s cod %s' % (ratio, k, bound, mn, desc, '*'.join(dom), '*'.join(cod)))
