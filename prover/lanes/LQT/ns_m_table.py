#!/usr/bin/env python3
"""ns_m_table.py: table of the m-intervals closed by the row dichotomy for block classes.  An interval is listed only if both certificates pass both verifiers (ns_verify.jsonl) and the pair passes
 ns_stmt (form of Proposition 12.2), and the EXTRA hypotheses read from the certificate files are exactly  lo*lam <= m <= hi*lam  written on the cells (i,i), (i,j) of the block.
   python3 ns_m_table.py out.md   -> ns_m_closed.json, markdown rows"""
import json, sys, collections, dq, ns_m
from fractions import Fraction as Fr
T = {('c%d' % t['cls']): t for t in json.load(open('targets.json'))}; V = {}; St = {}
for l in open('ns_verify.jsonl'): r = json.loads(l); V[r['cert']] = r
for l in open('ns_stmt.jsonl'): r = json.loads(l); St[(r['C1'], r['C2'])] = r
out = collections.OrderedDict(); lines = []; bad = []
for l in open('nscheme2.jsonl'):
    r = json.loads(l)
    if not (r.get('summary') and r['region'].startswith('free_m') and r['closing']): continue
    n = r['name']; i, j = ns_m.block(dq.parse_S(T[n]['rows'])); c1, c2 = r['closing'][0]; s = St.get((c1, c2)); v1, v2 = V.get(c1), V.get(c2)
    if not (s and s['ok'] and v1 and v2 and v1['ok'] and v2['ok']): bad.append((n, r['region'], bool(s and s['ok']), bool(v1 and v1['ok']), bool(v2 and v2['ok']))); continue
    lo, hi = Fr(0), Fr(1)
    for e in s['extra']:                                  # 'k1*D(p) >= k2*D(m)'
        a, b = e.split(' >= '); k1, p = a.split('*D'); k2, m = b.split('*D'); k1, k2, p, m = int(k1), int(k2), eval(p), eval(m)
        if p == (i, j) and m == (i, i): lo = max(lo, Fr(k2, k1 + k2))
        elif p == (i, i) and m == (i, j): hi = min(hi, Fr(k1, k1 + k2))
        else: raise AssertionError(e)
    key = (n, lo, hi)
    if key in out: continue
    out[key] = dict(cls=int(n[1:]), block=[i, j], lo=str(lo), hi=str(hi), mode=r['mode'], order=s['order'], Z=s['Z'], r=s['r'], a=s['a'], T=s['T'], c=s['c'], sides=s['sides'], tree=('T^ac' if s['cond_nodes'] else 'none'),
                    C1=c1, C1_md5=v1['cert_md5'], C1_cuts=v1['cuts'], C1_tq=v1['tq_header'], C1_r31=v1['r31_header'], C2=c2, C2_md5=v2['cert_md5'], C2_cuts=v2['cuts'], C2_tq=v2['tq_header'], C2_r31=v2['r31_header'])
rng = collections.OrderedDict()
for (n, lo, hi), d in sorted(out.items(), key=lambda x: (int(x[0][0][1:]), x[0][1], x[0][2])):
    sd = dict(d['sides']); pr = lambda p: ('{%d,%d}' % tuple(p)) if p else '–'
    lines.append('| %s | {%d,%d} | [%s, %s] | %s | (%d,%d) | %d | %d | (%d,%d) | %d | %s / %s | %s | %s (%d) | %s (%d) |' % (n[1:], d['block'][0], d['block'][1], lo, hi, ' '.join('%d≥%d' % tuple(o) for o in d['order']) or '–', d['Z'][0], d['Z'][1], d['r'], d['a'], d['T'][0], d['T'][1], d['c'],
                 pr(sd.get('U')), pr(sd.get('V')), d['tree'], d['C1_md5'], d['C1_cuts'], d['C2_md5'], d['C2_cuts']))
    rng.setdefault(n, []).append((lo, hi))
merged = {}
for n, L in rng.items():
    L = sorted(L); M = [list(L[0])]
    for lo, hi in L[1:]:
        if lo <= M[-1][1]: M[-1][1] = max(M[-1][1], hi)
        else: M.append([lo, hi])
    merged[n] = [[str(a), str(b)] for a, b in M]
json.dump(dict(intervals=list(out.values()), closed_ranges=merged), open('ns_m_closed.json', 'w'), indent=0); open(sys.argv[1], 'w').write('\n'.join(lines) + '\n')
print(len(out), 'intervals;', merged); print('not listed (verification or form check missing):', bad)
