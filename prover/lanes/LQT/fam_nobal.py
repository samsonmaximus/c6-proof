#!/usr/bin/env python3
"""fam_nobal.py (L-QT, round 3): is the balance of the role words needed?  Same role instances as fam_sets.py but the role words are arbitrary
 (u and v stay balanced, with the star table).   python3 fam_nobal.py TMO STAGES 'c;n1,n2,n3,n4' ...
 SAT: decoded words checked by the two brute-force hexagon programs and the demands (balance NOT required)."""
import sys, os, json, fam, fam_bf, fam_ladder
HERE = os.path.dirname(os.path.abspath(__file__)); tmo = int(sys.argv[1]); stages = sys.argv[2].split(',')
for spec in sys.argv[3:]:
    c, ls = spec.split(';'); c = int(c); leaves = [int(x) for x in ls.split(',')]; D = fam.star(c, leaves); Q = []
    for s in stages: Q += fam_ladder.reqs_of(D, s)
    r = fam.run(D, len(Q), 'F', 'req', Q, tmo=tmo, proof=True, rowsym=False, balance=False)
    out = dict(test='role words not balanced', stages=sys.argv[2], centre=c, leaves=leaves, N=r['N'], words=len(Q), result=r['result'], solve_sec=r['solve_sec'], header=r.get('header'), header_ok=r.get('header_ok'), cnf_md5=r.get('cnf_md5'), check=r.get('check'))
    if 'words' in r:
        W = [[int(ch) for ch in w] for w in r['words']]; u, v = W[0], W[1]; ok = fam_bf.table(u, v) == D and fam_bf.check_A(W) is None and fam_bf.check_B(W) is None
        for i, rq in enumerate(Q):
            rows = [x for x in range(len(u)) if (u[x], v[x]) == tuple(rq[0])]; ok = ok and W[2 + i][rows[rq[2]]] == rq[1]
        out['bf'] = ok; out['model'] = r['words']
    open(os.path.join(HERE, 'fam_nobal.jsonl'), 'a').write(json.dumps(out) + '\n'); print(json.dumps({k: x for k, x in out.items() if k not in ('model', 'header', 'cnf_md5')}), flush=True)
