#!/usr/bin/env python3
"""ns_table.py: build ns_closures.json (one record per class closed hypothesis-free by the row dichotomy) and a markdown table, from nscheme2.jsonl, ns_stmt.jsonl, ns_verify.jsonl, val_ns.jsonl.
 A class is listed only if both certificates passed both verifiers (ns_verify) and the pair passed the form check (ns_stmt)."""
import json, collections, dq, sys
T = json.load(open('targets.json')); V = {}; St = {}; W = collections.defaultdict(list); cl = {}
for l in open('ns_verify.jsonl'): r = json.loads(l); V[r['cert']] = r
for l in open('ns_stmt.jsonl'): r = json.loads(l); St[r['C1']] = r
for l in open('val_ns.jsonl'): r = json.loads(l); W[r['cert']].append(r)
for l in open('nscheme2.jsonl'):
    r = json.loads(l)
    if r.get('summary') and r['region'] == 'frees' and r['name'] != 's4c' and r['closing']: cl[r['name']] = r['closing'][0]
out = []; lines = []
for t in T:
    n = 'c%d' % t['cls']
    if n not in cl: continue
    c1, c2 = cl[n]; s = St[c1]; assert s['ok'] and s['C2'] == c2 and V[c1]['ok'] and V[c2]['ok'] and s['hyps'] in ('free', 'order')
    S = set(dq.parse_S(t['rows'])); adj = lambda x, y: (x, y) in S or (y, x) in S
    Z = tuple(s['Z']); a = s['a']; r_ = s['r']; Tc = tuple(s['T']); c = s['c']; assert s['full_N']
    sd = dict((k, v) for k, v in s['sides']); diag = (Z[0] == Z[1] == r_ and Tc[0] == Tc[1])
    und = {frozenset(x) for x in S if x[0] != x[1]}; deg = lambda g: sum(1 for e in und if g in e)
    rec = dict(cls=t['cls'], shape=t['shape'], vc=t['vc'], forcing=t['forcing'], rows=t['rows'], before=('resists' if 'resists' in t['status'] else 'never run at depth 2'), order=s['order'], form=('diagonal' if diag else 'general'),
               Z=list(Z), r=r_, a=a, T=list(Tc), c=c, U_pair=sd.get('U'), V_pair=sd.get('V'), tree=('T^ac' if s['cond_nodes'] else 'none'),
               C1=c1, C1_md5=V[c1]['cert_md5'], C1_nodes=V[c1]['nodes'], C1_cuts=V[c1]['cuts'], C1_tq=V[c1]['tq_header'], C1_tq_cnf_md5=V[c1]['tq_cnf_md5'], C1_r31=V[c1]['r31_header'], C1_r31_cnf_md5=V[c1]['r31_cnf_md5'],
               C2=c2, C2_md5=V[c2]['cert_md5'], C2_cuts=V[c2]['cuts'], C2_tq=V[c2]['tq_header'], C2_tq_cnf_md5=V[c2]['tq_cnf_md5'], C2_r31=V[c2]['r31_header'], C2_r31_cnf_md5=V[c2]['r31_cnf_md5'],
               wl_tables=len(W[c1]), wl_all_unsat=all(x['full'] == 'UNSAT' for x in W[c1] + W[c2]), degZ=max(deg(Z[0]), deg(Z[1])),
               adj=dict(hc=any(adj(x, c) for x in Tc), qc=any(adj(x, c) for x in Z), ac=adj(a, c), qa=any(adj(x, a) for x in Z), ef=any(adj(*p) for p in sd.values())))
    out.append(rec); pr = lambda p: ('{%d,%d}' % tuple(p)) if p else '–'
    lines.append('| %d | %s | %s | %s | (%d,%d) | %d | %d | (%d,%d) | %d | %s / %s | %s | %s (%d) | %s (%d) |' % (t['cls'], t['shape'], 'R' if rec['before'] == 'resists' else '–', ' '.join('%d≥%d' % tuple(o) for o in s['order']) or '–',
                 Z[0], Z[1], r_, a, Tc[0], Tc[1], c, pr(sd.get('U')), pr(sd.get('V')), rec['tree'], V[c1]['cert_md5'], V[c1]['cuts'], V[c2]['cert_md5'], V[c2]['cuts']))
json.dump(out, open('ns_closures.json', 'w'), indent=0); open(sys.argv[1], 'w').write('\n'.join(lines) + '\n')
pat = collections.Counter((k, v) for r in out for k, v in r['adj'].items())
print(len(out), 'closed;', collections.Counter(r['shape'] for r in out), collections.Counter(r['before'] for r in out), collections.Counter(r['tree'] for r in out), 'with order', sum(1 for r in out if r['order']))
print(sorted(pat.items())); print('forcing closed', [r['cls'] for r in out if r['forcing']], 'cuts total', sum(r['C1_cuts'] + r['C2_cuts'] for r in out), 'max', max(r['C1_cuts'] for r in out), collections.Counter(r['form'] for r in out), sorted(collections.Counter(r['degZ'] for r in out).items()))
print('no wl table', [r['cls'] for r in out if not r['wl_tables']], 'wl all unsat', all(r['wl_all_unsat'] for r in out))
print('open', [t['cls'] for t in T if 'c%d' % t['cls'] not in cl])
