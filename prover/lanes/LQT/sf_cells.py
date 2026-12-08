#!/usr/bin/env python3
"""sf_cells.py: closure of class 47637 for sample families (TPROOF 13.10).  Closed only if (hi) the six average-word files on t >= 2.04 lam pass (as in sf_table_new.py) and
 (lo) EVERY cell of the cover of cells47637.py has a verified plain pair (ns_stmt 'free', t <= 2.04 lam, extra = exactly the bounds of the cell) or six verified averaging files (sf_stmt AVG) whose
 hypotheses are exactly the bounds of the cell and t <= 2.04 lam.  Rules of NOTE9 v2 are checked by sf_table_new.rules.   Output sf_cells47637.json."""
import json, os, sys
from fractions import Fraction as Fr
import cells47637 as C, sf_table_new as T, dq, sfam, grow_run
G = [Fr(x) for x in (sys.argv[1] if len(sys.argv) > 1 else '0,1/5,2/5,3/5,4/5,1').split(',')]; S = sorted(dq.parse_S(C.ROWS)); R = {}
for l in open(C.LOG): r = json.loads(l); R[r['tag']] = r
aw = ['c47637_thi_AW_s00c%d_none.json' % c for c in range(6)]; hi = T.sfok(aw, 'AW', 't>=2.04lam'); rows = []; allok = hi
for cell in C.cells(G):
    tag = 'cell_' + '_'.join('%sto%s' % (str(G[x]).replace('/', 'o'), str(G[x + 1]).replace('/', 'o')) for x in cell); r = R.get(tag); hs = C.hyp_strings(G, cell); ok = False; by = 'OPEN'
    want = sorted(json.dumps([sorted([list(c), v] for c, v in grow_run.parse(S, h)[0].items()), 0]) for h in hs if h != 'tlo')
    if r and r['kind'] == 'pair':
        s = T.St.get(tuple(r['pair'])); J = json.load(open(os.path.join('certs', r['pair'][0])))
        got = sorted(json.dumps([sorted([list(map(int, c)), v] for c, v in co), kap]) for co, kap in J['hyps'] if kap == 0)
        ok = bool(s) and s['ok'] and s['hyps'] == 'free' and s.get('t_hyp') == ['t<=2.04lam'] and got == want and all(T.vok(f) and T.rules(f, False) for f in r['pair']); by = 'pair'
    elif r and r['kind'] == 'AVG':
        ok = len(r['avg']) == 6
        for f in r['avg']:
            s = T.SF.get(f); J = json.load(open(os.path.join('certs_sf', f))); got = sorted(json.dumps([sorted([list(map(int, c)), v] for c, v in co), kap]) for co, kap in J['hyps'] if kap == 0)
            ok = ok and bool(s) and s['ok'] and s['kind'] == 'AVG' and 't<=2.04lam' in s['hyps'] and got == want and T.vok(f) and T.rules(f, True)
        by = 'AVG'
    rows.append(dict(cell=[[str(G[x]), str(G[x + 1])] for x in cell], tag=tag, by=(by if ok else 'OPEN' + ((' (' + r['kind'] + ')') if r else ' (not run)')), files=(r.get('pair') or r.get('avg') if r else None), md5=[T.V[f]['cert_md5'] for f in ((r.get('pair') or r.get('avg') or []) if r else []) if f in T.V], loop=(r or {}).get('loop')))
    allok = allok and ok
json.dump(dict(cls=47637, grid=[str(x) for x in G], closed_for_sample_families=bool(allok), hi=hi, AW_files=aw, cells=rows), open('sf_cells47637.json', 'w'), indent=0)
print('47637: hi', hi, '| cells', len(rows), {b: sum(1 for x in rows if x['by'].split(' ')[0] == b) for b in ('pair', 'AVG', 'OPEN')}, '| closed:', bool(allok)); print([(x['tag'][5:], x['by'], x['loop']) for x in rows if x['by'].startswith('OPEN')])
