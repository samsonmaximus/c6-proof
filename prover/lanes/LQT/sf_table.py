#!/usr/bin/env python3
"""sf_table.py: the SAMPLE-FAMILY closures of round 5 (TPROOF section 13).  A class is listed as closed for sample families only if
  (hi) the six average-word files c<cls>_thi_AW_s00c<c>_none.json (c = 0..5) exist, pass both verifiers (ns_verify.jsonl) and sf_stmt.py (kind AW; hypotheses: order pairs and t >= 2.04 lam only), and
  (lo) the region t <= 2.04 lam is covered: EITHER one plain pair (C1, C2) with hypotheses order + t <= 2.04 lam (ns_stmt: 'free' or 'order', t_hyp), OR for every orbit of the cover by the two largest
       active diagonal cells: a plain pair without t-hypothesis (ns_reg_closed.json), or a plain pair with region + t <= 2.04 lam, or six averaging files c<cls>_act<d><c2>_tlos_AVG_c<c>.json
       (verified, sf_stmt ok, hypotheses = D(i,i) >= D(j,j) pairs and t <= 2.04 lam).
 Output sf_closed.json and one summary line per class."""
import json, os, glob, collections, sys, subprocess
import dq, ns_reg_table as nrt
T = {('c%d' % t['cls']): t for t in json.load(open('targets.json'))}; V = {}; St = {}; SF = {}
for l in open('ns_verify.jsonl'): r = json.loads(l); V[r['cert']] = r
for l in open('ns_stmt.jsonl'): r = json.loads(l); St[(r['C1'], r['C2'])] = r
for l in open('sf_stmt.jsonl'): r = json.loads(l); SF[r['cert']] = r
RC = json.load(open('ns_reg_closed.json')); out = collections.OrderedDict()
def sfok(f, kind, tneed):
    s = SF.get(f); v = V.get(f); return bool(s and v and s['ok'] and v['ok'] and s['kind'] == kind and tneed in s['hyps'] and all(h.startswith('D') or h == tneed for h in s['hyps']))
def pair(n, reg):
    best = None
    for l in open('nscheme2.jsonl'):
        r = json.loads(l)
        if r.get('summary') and r['name'] == n and r['region'] == reg and r['closing']: best = r['closing'][0]
    if not best: return None
    c1, c2 = best; s = St.get((c1, c2))
    if not s:
        p = subprocess.run(['python3', 'ns_stmt.py', 'certs/' + c1, 'certs/' + c2], capture_output=True, text=True); s = json.loads(p.stdout.splitlines()[-1])
    ok = s['ok'] and s.get('t_hyp') == ['t<=2.04lam'] and not s['extra'] and nrt.vok(c1) and nrt.vok(c2); return (c1, c2, s['hyps']) if ok else None
for n in sys.argv[1:]:
    n = 'c' + n; cls = int(n[1:]); aw = ['%s_thi_AW_s00c%d_none.json' % (n, c) for c in range(6)]; hi = all(sfok(f, 'AW', 't>=2.04lam') for f in aw); lo = None; rows = []
    p = pair(n, 'free_tlos')
    if p and p[2] in ('free', 'order'): lo = dict(kind='one plain pair on t<=2.04lam', C1=p[0], C2=p[1], C1_md5=V[p[0]]['cert_md5'], C2_md5=V[p[1]]['cert_md5'])
    else:
        st = RC['status'][n]; okall = True
        for orb in nrt.orbits(dq.parse_S(T[n]['rows'])):
            name = '{%d,%d}' % orb[0]
            if name in st['closed']:
                d = [x for x in RC['orbit_rows'][n] if tuple(x['orbit'][0]) == orb[0]][0]; assert not d.get('m_le')
                rows.append(dict(orbit=name, by='plain pair, all t', hyps=d['region'], C1=d['C1'], C2=d['C2'], C1_md5=d['C1_md5'], C2_md5=d['C2_md5'])); continue
            hit = None
            for d, e in orb:
                q = pair(n, 'act%d%d_tlos' % (d, e))
                if q and q[2].startswith('region(%d,%d)' % (d, e)): hit = dict(orbit=name, by='plain pair with t<=2.04lam', C1=q[0], C2=q[1], C1_md5=V[q[0]]['cert_md5'], C2_md5=V[q[1]]['cert_md5']); break
                av = ['%s_act%d%d_tlos_AVG_c%d.json' % (n, d, e, c) for c in range(6)]
                if all(sfok(f, 'AVG', 't<=2.04lam') for f in av): hit = dict(orbit=name, by='six averaging files (sample-family)', files=av, md5=[V[f]['cert_md5'] for f in av], cuts=[V[f]['cuts'] for f in av]); break
            okall = okall and bool(hit); rows.append(hit or dict(orbit=name, by='OPEN'))
        if okall: lo = dict(kind='region cover on t<=2.04lam', orbits=rows)
    out[n] = dict(cls=cls, closed_for_sample_families=bool(hi and lo), AW_files=aw, AW_md5=[V[f]['cert_md5'] for f in aw if f in V], AW_cuts=[V[f]['cuts'] for f in aw if f in V], hi=hi, lo=lo, uses_AVG=any('averaging' in r.get('by', '') for r in rows))
    print(cls, 'hi', hi, '| lo:', (lo['kind'] if lo else 'OPEN'), '|', [r['orbit'] + ':' + r['by'][:12] for r in rows if 'all t' not in r.get('by', '')])
json.dump(out, open('sf_closed.json', 'w'), indent=0); print('closed for sample families:', [v['cls'] for v in out.values() if v['closed_for_sample_families']])
