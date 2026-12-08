#!/usr/bin/env python3
"""ns_m_an.py: summary of the m-axis scans in nscheme2.jsonl: per class and interval, closed or the number of FEASIBLE C1 instances (T^ac) with the range of their block parameter m/lam,
 and how many sit on the lower / upper end of the interval."""
import json, collections, sys, dq, ns_m
T = {('c%d' % t['cls']): t for t in json.load(open('targets.json'))}; R = [json.loads(l) for l in open('nscheme2.jsonl')]; out = collections.OrderedDict()
def iv(reg):
    a, b = reg[6:-1].split('_'); f = lambda x: eval(x.replace('o', '/')); return f(a), f(b)
for r in R:
    if not r['region'].startswith('free_m') or r['mode'] != (sys.argv[1] if len(sys.argv) > 1 else 'diag'): continue
    n = r['name']; b = ns_m.block(dq.parse_S(T[n]['rows'])); key = (n, iv(r['region'])); e = out.setdefault(key, dict(closed=None, ms=[], unk=0, c2=None))
    if r.get('summary'): e['closed'] = (r['closing'][0] if r['closing'] else None) if e['closed'] is None else e['closed']; e['c2'] = r['c2_infeasible']
    elif r['tree'] == 'ac':
        if r['C1'] == 'FEASIBLE': e['ms'].append((round(r['D']['%d%d' % b], 3), tuple(r['Z']), r['a'], ''.join('%s%d%d' % ('uv'[s], p[0], p[1]) for s, p in r['conds'])))
        elif r['C1'] == 'UNKNOWN': e['unk'] += 1
for (n, (lo, hi)), e in sorted(out.items(), key=lambda x: (int(x[0][0][1:]), x[0][1])):
    if e['closed']: print(n, '[%.1f,%.1f]' % (lo, hi), 'CLOSED', e['closed'][0][:60]); continue
    ms = sorted(e['ms']); atlo = [x for x in ms if abs(x[0] - lo) < 1e-3]; athi = [x for x in ms if abs(x[0] - hi) < 1e-3]
    print(n, '[%.1f,%.1f]' % (lo, hi), 'open; C2 inf', e['c2'], 'C1 feasible', len(ms), 'unknown', e['unk'], 'at lo', len(atlo), 'at hi', len(athi), 'interior', len(ms) - len(atlo) - len(athi), '| all at hi' if ms and len(athi) == len(ms) else '', '| all at lo' if ms and len(atlo) == len(ms) else '')
