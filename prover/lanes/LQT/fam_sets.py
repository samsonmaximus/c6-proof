#!/usr/bin/env python3
"""fam_sets.py (L-QT, round 3): one demand set given by STAGES (fam_ladder.py syntax, row-level) on several star tables; one role word per demand.
   python3 fam_sets.py TMO VARIANT STAGES 'c;n1,n2,n3,n4' ...      UNSAT: DRAT proof checked.  SAT: decoded words brute-force checked."""
import sys, os, json, fam, fam_bf, fam_ladder
HERE = os.path.dirname(os.path.abspath(__file__)); LOG = os.path.join(HERE, 'fam_sets.jsonl')
tmo = int(sys.argv[1]); var = sys.argv[2]; stages = sys.argv[3].split(','); done = {}
if os.path.exists(LOG):
    for l in open(LOG):
        r0 = json.loads(l)
        if r0['result'] in ('SAT', 'UNSAT'): done[(r0['stages'], r0['centre'], tuple(r0['leaves']), r0['variant'])] = r0
for spec in sys.argv[4:]:
    c, ls = spec.split(';'); c = int(c); leaves = [int(x) for x in ls.split(',')]; D = fam.star(c, leaves); Q = []
    if (sys.argv[3], c, tuple(leaves), var) in done:
        print(json.dumps(dict({k: v for k, v in done[(sys.argv[3], c, tuple(leaves), var)].items() if k not in ('model', 'vars', 'clauses')}, cached=True)), flush=True); continue
    for s in stages: Q += fam_ladder.reqs_of(D, s)
    r = fam.run(D, len(Q), var, 'req', Q, tmo=tmo, proof=True, rowsym=False)
    out = dict(stages=sys.argv[3], centre=c, leaves=leaves, N=r['N'], variant=var, words=len(Q), result=r['result'], solve_sec=r['solve_sec'], vars=r['vars'], clauses=r['clauses'], header=r.get('header'), header_ok=r.get('header_ok'), cnf_md5=r.get('cnf_md5'), check=r.get('check'), check_sec=r.get('check_sec'))
    if 'words' in r: out['bf'] = fam_bf.full_check(r['words'], D, var, Q, 'req')['ok']; out['model'] = r['words']
    open(LOG, 'a').write(json.dumps(out) + '\n'); print(json.dumps({k: v for k, v in out.items() if k not in ('model', 'vars', 'clauses')}), flush=True)
