# rstatus.py (L-QR): per support and scheme, the status of the pair orbits (from the queue logs).
import json, glob, sys
import rlist, rsum
SCR = '/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqr/'
import os
if not os.path.isdir(SCR): SCR = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'logs') + '/'      # durable copies of the run logs
R = {}
for f in ('sum.jsonl', 'sumB.jsonl', 'diag.jsonl', 'diagA.jsonl', 'growq.jsonl', 'growqB.jsonl', 'growx.jsonl', 'diagN2.jsonl', 'growqN2.jsonl', 'round2.jsonl'):
    try: lines = open(SCR + f).read().split('\n')
    except FileNotFoundError: continue
    for l in lines:
        if not l.strip(): continue
        r = json.loads(l); R.setdefault((r['idx'], r.get('scheme', 'sum')), {}).setdefault(tuple(sorted(r['region'])) if 'region' in r else tuple(sorted((r['d'], r['c2']))), []).append(r)      # 'region': the pair whose hypotheses are used, when the tree T(d,c2) is that of another pair (round 2)
L = rlist.load('all')
def split_halves(i, scheme, P):
    """two certified instances for the region of P split by one inequality: extra hypotheses 'X<=Y' and 'Y<=X' (section 2e)."""
    rs = [r for r in R.get((i, scheme + '+split'), {}).get(P, []) if r['result'] == 'INFEASIBLE' and r.get('xh') and ';' not in r['xh']]
    for a in rs:
        x, y = a['xh'].split('<=')
        for b in rs:
            if b['xh'] == y + '<=' + x: return [a, b]
    return None
def status(i, scheme):
    e = L[i]
    if scheme == 'free':            # one instance without hypotheses covers every D
        rs = [r for P in R.get((i, 'free'), {}) for r in R[(i, 'free')][P]]; ok = any(r['result'] == 'INFEASIBLE' for r in rs)
        return ok, [(P, 1, 'ok' if ok else 'open', [(r['d'], r['c2'], r['result'], r.get('sec')) for r in R[(i, 'free')][P]]) for P in R.get((i, 'free'), {})]
    if len(e['miss']) != 1 and scheme == 'sum': return None, []
    m = e['miss'][0] if len(e['miss']) == 1 else None; rows = []; allk = True
    for P, orb in rsum.pair_orbits(e['S'], m, scheme):
        rs = R.get((i, scheme), {}).get(P, []); st = [(r['d'], r['c2'], r['result'], r.get('sec')) for r in rs]
        ok = any(x[2] in ('INFEASIBLE', 'EMPTY-REGION') for x in st)
        if not ok and split_halves(i, scheme, P): ok = True; st = st + [(r['d'], r['c2'], 'INFEASIBLE (half %s)' % r['xh'], r.get('sec')) for r in split_halves(i, scheme, P)]
        allk &= ok; rows.append((P, len(orb), 'ok' if ok else ('open' if st else 'todo'), st))
    return (allk and bool(rows)), rows
if __name__ == '__main__':
    for i in sorted(L):
        for scheme in ('sum', 'diag', 'free'):
            if not any(k[0] == i and k[1] == scheme for k in R): continue
            allk, rows = status(i, scheme)
            print('#%d %s %s: %s' % (i, L[i]['s'], scheme, 'ALL REGIONS INFEASIBLE' if allk else ''))
            for P, n, st, runs in rows:
                if st != 'ok' or '-v' in sys.argv or any(x[2] == 'INFEASIBLE' for x in runs): print('     ', P, 'orbit', n, st, [x for x in runs if x[2] != 'EMPTY-REGION'] or 'empty')
