#!/usr/bin/env python3
"""fam_pattern.py (L-QT, round 3): one fixed set of row-level demands (one role word each) on several star tables.
   python3 fam_pattern.py TMO VARIANT 'DEMANDS' 'c;n1,n2,n3,n4' ...       DEMANDS = e.g. 'C4.0 P1.0 P2.0 P4.3 A1:2.0 A1:3.0'  (class colour . row index;
   classes C, P, A<l>:, U<l>:, V<l>: )     UNSAT answers carry a DRAT proof; SAT answers are brute-force checked."""
import sys, os, json, fam, fam_bf
HERE = os.path.dirname(os.path.abspath(__file__)); LOG = os.path.join(HERE, 'fam_pattern.jsonl')
def parse(tok):
    body, r = tok.split('.'); r = int(r)
    if body[0] == 'C': return ((0, 0), int(body[1:]), r)
    if body[0] == 'P': return ((5, 5), int(body[1:]), r)
    cl, col = body.split(':'); l = int(cl[1:]); return ({'A': (l, l), 'U': (0, l), 'V': (l, 0)}[cl[0]], int(col), r)
if __name__ == '__main__':
    tmo = int(sys.argv[1]); var = sys.argv[2]; Q = [parse(t) for t in sys.argv[3].split()]
    for spec in sys.argv[4:]:
        c, ls = spec.split(';'); c = int(c); leaves = [int(x) for x in ls.split(',')]; D = fam.star(c, leaves)
        r = fam.run(D, len(Q), var, 'req', Q, tmo=tmo, proof=True, rowsym=False)
        out = dict(demands=sys.argv[3], centre=c, leaves=leaves, N=r['N'], variant=var, words=len(Q), result=r['result'], solve_sec=r['solve_sec'], header=r.get('header'), header_ok=r.get('header_ok'), cnf_md5=r.get('cnf_md5'), check=r.get('check'))
        if 'words' in r: out['bf'] = fam_bf.full_check(r['words'], D, var, Q, 'req')['ok']; out['model'] = r['words']
        open(LOG, 'a').write(json.dumps(out) + '\n'); print(json.dumps({k: v for k, v in out.items() if k != 'model'}), flush=True)
