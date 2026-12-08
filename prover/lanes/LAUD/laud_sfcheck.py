#!/usr/bin/env python3
"""laud_sfcheck.py (L-AUD): structure check of the sample-family closures of sf_closed_new.json (lane L-QT round 6, unrefereed).
   python3 laud_sfcheck.py SNAPDIR OUT.json
Not a verification of the certificates (no cut is re-derived, no solver is run).  For every class of the list:
  - every file exists, its S is the class's canonical support cell for cell, minagr is true, ghyps and gcl are empty;
  - every hypothesis is one of: an order D(i,i) >= D(j,j) where the transposition (i j) of colours maps S to S (WLOG under the
    rule of record), a lower bound 50 t >= k lam, an upper bound 50 t <= k lam (t = sum of the diagonal of D); anything else is reported;
  - the order hypotheses of all files of the class together are acyclic (one renaming serves all files);
  - the six average-word files c0..c5 are present, each has two nodes, requirement (0,0,c), and exactly the mixed row
    sum mu(x,y,z) * 50([x=z]+[y=z]) <= 101 lam (lam written as row 0 of D), with (0,0) in S;
  - t-ranges tile: [lower bound of the AW files, infinity) and (-infinity, upper bound of the other files] overlap or meet;
    all six AW files carry the same lower bound; the files of the other part carry the same upper bound;
  - a pair has both C1 and C2 with the same hypotheses; an AVG part has six cases c0..c5."""
import sys, os, json, re, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import laud_sym as sym
snap, outp = sys.argv[1], sys.argv[2]
LANES = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
def find(nm):
    for d in ('LQT/certs_sf', 'LQT/certs'):
        p = os.path.join(LANES, d, nm)
        if os.path.exists(p): return p
DIAGC = [[a, a] for a in range(6)]
def classify(h, S):
    terms, const = h; t = {tuple(c): k for c, k in terms}
    if len(t) == 2 and const == 0:
        (c1, k1), (c2, k2) = sorted(t.items(), key=lambda x: -x[1])
        if k1 == 1 and k2 == -1 and c1[0] == c1[1] and c2[0] == c2[1]:
            i, j = c1[0], c2[0]; p = list(range(6)); p[i], p[j] = j, i
            return ('order', i, j, sym.image(S, p, 0) == S)
    if set(t) == {(a, a) for a in range(6)} and len(set(t.values())) == 1:
        k = next(iter(t.values()))
        if k == 50 and const > 0: return ('tlow', const)
        if k == -50 and const < 0: return ('tup', -const)
    return ('other', json.dumps(h)[:200])
def acyclic(edges):
    g = collections.defaultdict(set)
    for i, j in edges: g[i].add(j)
    seen = {}
    def dfs(v):
        seen[v] = 1
        for w in g[v]:
            if seen.get(w) == 1 or (w not in seen and not dfs(w)): return False
        seen[v] = 2; return True
    return all(dfs(v) for v in list(g) if v not in seen)
rows_out = []; cnt = collections.Counter()
ROWS = json.load(open(snap + '/named/LQT/sf_closed_new.json')); _t = {r['cls'] for r in ROWS} | {v['cls'] for v in json.load(open(snap + '/named/LQT/sf_closed.json')).values()}
for l in open(snap + '/named/LQT/sf_new.jsonl'):          # later records that are in no table of the lane
    q = json.loads(l)
    if q['cls'] not in _t and not q['kind'].startswith('OPEN'): ROWS.append(dict(cls=q['cls'], rows=q['rows'], kind=q['kind'], theta=q.get('theta'), files=q.get('aw', []) + q.get('avg', []) + q.get('pair', []), late=True))
for r in ROWS:
    c = r['cls']; S = sym.rows_to_mask(r['rows']); issues = []; aw = {}; avg = {}; pair = {}; order = set(); lows = set(); ups = set(); nonwlog = []
    for nm in r['files']:
        p = find(nm)
        if not p: issues.append('missing file ' + nm); continue
        d = json.load(open(p))
        if sym.cells_to_mask(d['S']) != S: issues.append('S of %s is not the canonical support cell for cell' % nm)
        if d.get('minagr') is not True: issues.append('minagr not true in ' + nm)
        if d.get('ghyps') or d.get('gcl'): issues.append('guarded hypotheses in ' + nm)
        hs = [classify(h, S) for h in d['hyps']]; lo = [h[1] for h in hs if h[0] == 'tlow']; up = [h[1] for h in hs if h[0] == 'tup']
        for h in hs:
            if h[0] == 'other': issues.append('hypothesis of another kind in %s: %s' % (nm, h[1]))
            if h[0] == 'order':
                order.add((h[1], h[2]))
                if not h[3]: nonwlog.append((nm, h[1], h[2]))
        key = frozenset((h[0],) + tuple(h[1:3]) for h in hs)
        m = re.search(r'_AW_s00c(\d)', nm)
        if m:
            k = int(m.group(1)); aw[k] = key; lows.add(max(lo) if lo else 0)
            if up: issues.append('upper bound on t in the AW file ' + nm)
            ok = len(d['nodes']) == 2 and d['nodes'][1].get('req') == [0, 0, k] and d['nodes'][1].get('trig') is None and (S & 1) and len(d['mrows']) == 1 and d['mrows'][0]['node'] == 1
            if ok:
                want = {}
                for (x, y) in sym.mask_to_cells(S):
                    for z in range(6):
                        v = -50 * ((x == z) + (y == z))
                        if v: want[(x, y, z)] = v
                got = {tuple(t): v for t, v in d['mrows'][0]['tco']}; gd = {tuple(t): v for t, v in d['mrows'][0]['dco']}
                wd = {(0, y): -101 for (x, y) in sym.mask_to_cells(S) if x == 0}
                ok = (got == want and gd == wd)
            if not ok: issues.append('AW file %s is not the average-word instance' % nm)
            continue
        m = re.search(r'_AVG_c(\d)', nm)
        if m: avg[int(m.group(1))] = key; ups.add(min(up) if up else None); continue
        m = re.search(r'_(C[12])_', nm)
        if m:
            pair[m.group(1)] = key; ups.add(min(up) if up else None)
            if lo: issues.append('lower bound on t in the pair file ' + nm)
            continue
        issues.append('file of unknown role ' + nm)
    if sorted(aw) != list(range(6)): issues.append('AW cases present: %s' % sorted(aw))
    if len(set(aw.values())) > 1: issues.append('the six AW files carry different hypotheses')
    if len(lows) > 1: issues.append('AW lower bounds differ: %s' % sorted(lows))
    L = max(lows) if lows else None
    if r['kind'] == 'AW0':
        if L != 0 or pair or avg: issues.append('kind AW0 but lower bound %s or further files' % L)
    else:
        if r['kind'] == 'AW+pair' and (sorted(pair) != ['C1', 'C2'] or avg): issues.append('kind AW+pair: pair files %s, AVG files %s' % (sorted(pair), sorted(avg)))
        if r['kind'] == 'AW+pair' and len(set(pair.values())) > 1: issues.append('C1 and C2 carry different hypotheses')
        if r['kind'] == 'AW+AVG' and (sorted(avg) != list(range(6)) or pair): issues.append('kind AW+AVG: AVG cases %s' % sorted(avg))
        if r['kind'] == 'AW+AVG' and len(set(avg.values())) > 1: issues.append('the six AVG files carry different hypotheses')
        if len(ups) != 1 or None in ups: issues.append('upper bounds on t of the low part: %s' % sorted(map(str, ups)))
        elif L is None or min(ups) < L: issues.append('t-ranges do not meet: AW on 50t >= %s lam, low part on 50t <= %s lam' % (L, min(ups)))
        if r.get('theta') is not None and L is not None and abs(float(r['theta']) * 50 - L) > 1e-9: issues.append('theta %s of the list differs from the AW bound %s/50' % (r['theta'], L))
    if nonwlog: issues.append('order hypotheses that are not S-preserving transpositions: %s' % nonwlog[:4])
    if not acyclic(order): issues.append('order hypotheses of the files are cyclic')
    cnt[(r['kind'], 'ok' if not issues else 'ISSUE')] += 1
    rows_out.append(dict(cls=c, in_lane_table=not r.get('late', False), kind=r['kind'], theta=r.get('theta'), files=len(r['files']), aw_lower_50t=L, low_upper_50t=sorted(map(str, ups)), order=sorted(order), issues=issues))
json.dump(dict(counts={'%s / %s' % k: v for k, v in cnt.items()}, rows=rows_out), open(outp, 'w'), indent=0)
print({'%s / %s' % k: v for k, v in sorted(cnt.items())})
for x in rows_out:
    if x['issues']: print(x['cls'], x['kind'], x['issues'][:3])
