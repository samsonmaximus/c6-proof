# rstat3.py (L-QR round 3): status of the class (b) targets from the scan log (scratch scan3.jsonl, or logs/scan3.jsonl).
#   python3 rstat3.py [IDX ...]
import json, os, sys
import rlist, rsum, rtree
SCR = rtree.SCR
if not os.path.isdir(SCR): SCR = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'logs') + '/'
L = rlist.load('x')
def recs():
    try: return [json.loads(l) for l in open(SCR + 'scan3.jsonl') if l.strip()]
    except FileNotFoundError: return []
def fw(first, tag=None):
    if len(first) > 3:
        n = sum(1 for f in first if f[3] is not None); nd = sum(1 for f in first if f[0] == f[1])
        gs = [f[3] for f in first if f[3] is not None]
        if gs and all(x and x[0] == -1 for x in gs):
            return 'L1 (all %d first words) with the words of %s under every diagonal first word' % (len(first), 'T^c' if all(len(x) == 2 and x[1] == f[2] for f in first if f[3] is not None for x in [f[3]]) else 'T^pin')
        if gs and all(len(x) == 4 and x[0] != -1 for x in gs): return 'L1 (all %d first words) with the two words of T° under every diagonal first word' % len(first)
        if n == len(first): return 'L2x: all %d first words; 12 conditional words under each diagonal one, 6 under each off-diagonal one' % len(first)
        if n == nd and all(f[3] == [] for f in first if f[3] is not None): return 'L2f: all %d first words; all 30 conditional words under each diagonal one' % len(first)
        return 'L1 (all %d first words, no conditional words)' % len(first) if n == 0 else 'L1 (all %d first words) with the 12 conditional words under %s' % (len(first), 'every diagonal first word (L2g)' if n > 2 else ' and '.join('T(%d,%d)' % (a, c) for a, b, c, X in first if X is not None))
    return _fw(first)
def _fw1(a, b, c, X):
    w = '(%d,%d)→%d' % (a, b, c)
    if X is None: return w + ' [no conditional words]'
    if X and X[0] == -1:
        G = sorted(X[1:])
        if a == b and G == [c]: return 'T^c(%d,%d)' % (a, c)
        if a == b and G == sorted([a, c]): return 'T^{ac}(%d,%d)' % (a, c)
        if a == b: return 'T^pin(%d,%d) [words on A_g, g ∈ {%s}]' % (a, c, ','.join(map(str, G)))
        return w + ' [conditional words on the rows of A_g, g ∈ {%s}, every colour]' % ','.join(map(str, G))
    if a == b and len(X) == 0: return 'T*(%d,%d)' % (a, c)
    if a == b and sorted(X) == sorted({a, c}): return 'T(%d,%d)' % (a, c)
    if a == b and len(X) == 4: return 'T°(%d,%d)' % (a, c)
    return w + ('' if sorted(X) == sorted({a, b, c}) else ' [X = {%s}]' % ','.join(map(str, X)))
def _fw(first): return ' + '.join(_fw1(a, b, c, X) for a, b, c, X in first)
def status(idx, scheme='act', R=None):
    """(closed, rows): rows = (orbit representative, orbit, [INFEASIBLE records without extra hypothesis], [other records]) per orbit of pairs."""
    R = R if R is not None else recs(); S = L[idx]['S']; rows = []; allk = True
    free = [r for r in R if r['idx'] == idx and r['region'] == 'free' and r['xh'] == '-' and r['result'] == 'INFEASIBLE']
    for P, orb in rsum.pair_orbits(S, None, scheme):
        mine = [r for r in R if r['idx'] == idx and r['region'].startswith(scheme + ':') and tuple(sorted(map(int, r['region'].split(':')[1].split(',')))) in orb]
        ok = [r for r in mine if r['result'] == 'INFEASIBLE' and r['xh'] == '-']; rows.append((P, orb, ok, [r for r in mine if r not in ok])); allk &= bool(ok)
    return (allk and bool(rows)) or bool(free), rows, free
if __name__ == '__main__':
    R = recs(); ids = [int(x) for x in sys.argv[1:]] or sorted({r['idx'] for r in R})
    for i in ids:
        ok, rows, free = status(i, 'act', R); print('#%d %s %s: %s' % (i, L[i].get('name', ''), L[i]['s'], 'CLOSED (engine)' if ok else 'open'))
        for r in free: print('    free:', fw(r['first']), r.get('cert'))
        for P, orb, good, other in rows:
            import collections
            c = collections.Counter(r['result'] for r in other)
            print('    {%d,%d} x%d:' % (P[0], P[1], len(orb)), ('closed by ' + fw(good[0]['first']) + ' %.0fs %d cuts' % (good[0]['total_sec'], good[0]['cuts'])) if good else 'OPEN', dict(c))
