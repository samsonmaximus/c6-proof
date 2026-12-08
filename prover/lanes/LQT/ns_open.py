#!/usr/bin/env python3
"""ns_open.py: partial results for the classes not closed by the row dichotomy (from nscheme2.jsonl): per class and mode the number of infeasible C2, the C1 verdicts, one feasible table."""
import json, collections, sys
T = json.load(open('targets.json')); R = [json.loads(l) for l in open('nscheme2.jsonl')]; closed = {r['cls'] for r in json.load(open('ns_closures.json'))}; out = []; lines = []
for t in T:
    if t['cls'] in closed: continue
    n = 'c%d' % t['cls']; rec = dict(cls=t['cls'], shape=t['shape'], rows=t['rows'], modes={})
    for mode in ('diag', 'full'):
        su = [r for r in R if r.get('summary') and r['name'] == n and r['region'] == 'frees' and r['mode'] == mode]
        if not su: continue
        last = {}
        for r in R:
            if not r.get('summary') and r['name'] == n and r['region'] == 'frees' and r['mode'] == mode and r['tree'] == 'ac':
                k = (tuple(r['Z']), r['a'], json.dumps(r['conds'])); o = last.get(k)
                if o is None or r['C1'] != 'UNKNOWN' or o['C1'] == 'UNKNOWN': last[k] = r          # a decided verdict is never replaced by UNKNOWN
        c = collections.Counter(r['C1'] for r in last.values()); ex = [r for r in last.values() if r['C1'] == 'FEASIBLE' and r['tree'] != 'none']
        rec['modes'][mode] = dict(order=su[-1]['hyps'], c2_infeasible=max(s['c2_infeasible'] for s in su), c2_total=su[-1]['c2_total'], c1_instances=len(last), feasible=c['FEASIBLE'], unknown=c['UNKNOWN'], budget_hit=su[-1]['budget_hit'],
                                  unknown_list=[dict(Z=r['Z'], a=r['a'], conds=r['conds'], cuts=r['cuts']) for r in last.values() if r['C1'] == 'UNKNOWN'],
                                  example=(dict(Z=ex[0]['Z'], a=ex[0]['a'], conds=ex[0]['conds'], D=ex[0]['D']) if ex else None))
    regs = collections.OrderedDict()
    for r in R:
        if r.get('summary') and r['name'] == n and r['region'].startswith('act') and r['region'].endswith('s'): regs[r['region']] = ('closed' if r['closing'] else 'open')
    rec['regions'] = regs; out.append(rec); d = rec['modes'].get('diag', {}); f = rec['modes'].get('full')
    exs = ''
    if d.get('example'): D = d['example']['D']; exs = ' '.join('%s=%.2f' % (k, v) for k, v in sorted(D.items()) if k[0] != k[1])
    lines.append('| %d | %s | `%s` | %s/%s | %s F, %s U | %s | %s | %s |' % (t['cls'], t['shape'], t['rows'], d.get('c2_infeasible'), d.get('c2_total'), d.get('feasible'), d.get('unknown'),
                 ('%d/%d; %d F, %d U%s' % (f['c2_infeasible'], f['c2_total'], f['feasible'], f['unknown'], ' (budget)' if f['budget_hit'] else '')) if f else 'not run',
                 (', '.join('%s %s' % (k[3:-1], v) for k, v in regs.items()) or 'not run'), exs))
json.dump(out, open('ns_open.json', 'w'), indent=0); open(sys.argv[1], 'w').write('\n'.join(lines) + '\n'); print(len(out)); print('\n'.join(l[:260] for l in lines[:30]))
