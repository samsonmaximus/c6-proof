#!/usr/bin/env python3
"""fam_ladder.py (L-QT, round 3): LADDER at word level.  Requirements (class (a,b), colour c): the word with that role has colour c on at
 least one row of the class (class-level), or on a named row (row-level, suffix r).  All role words live in ONE family with u, v.
   python3 fam_ladder.py TMO c n1,n2,n3,n4 VARIANT STAGES [min]
 STAGES: comma list of class names, cumulative:  C = centre (0,0);  P = pinned (5,5);  A1..A4 = leaf agreement classes (l,l);
         U1..U4 = (0,l);  V1..V4 = (l,0);   suffix '*' = row-level: every row of the class, every colour;  '*r' = the first r rows only
         (rows inside a class are interchangeable, so '*r' means "r distinct rows of the class, each in every colour").
         'ALL' = C,P,A1..A4,U1..U4,V1..V4;   'ALL*' = everything row-level (= full covering with one word per (row, colour)).
 After every stage the instance is solved.  With 'min': at the first UNSAT stage, requirements are dropped greedily while the instance
 stays UNSAT (a call that is SAT or UNKNOWN keeps the requirement); the final set is re-solved with a DRAT proof.
 SAT answers are decoded and brute-force checked (fam_bf.py)."""
import sys, os, json, time, fam, fam_bf
HERE = os.path.dirname(os.path.abspath(__file__)); LOG = os.path.join(HERE, 'fam_ladder.jsonl')
def cls(name):
    if name == 'C': return (0, 0)
    if name == 'P': return (5, 5)
    l = int(name[1]); return {'A': (l, l), 'U': (0, l), 'V': (l, 0)}[name[0]]
def reqs_of(D, name):
    star = '*' in name; base, _, lim = name.partition('*'); cell = cls(base); a, b = cell; n = D[a][b]; assert n > 0, name
    cols = [c for c in range(6) if c not in cell]; nr = min(n, int(lim)) if lim else n        # 'P*2' = the first two rows of the class only
    return [(cell, c, r) for r in range(nr) for c in cols] if star else [(cell, c) for c in cols]
def solve(D, reqs, var, tmo, proof=False):
    r = fam.run(D, len(reqs), var, 'req', reqs, tmo=tmo, proof=proof)
    if 'words' in r: r['bf'] = fam_bf.full_check(r['words'], D, var, reqs, 'req'); assert r['bf']['ok'], r['bf']
    return r
if __name__ == '__main__':
    tmo = int(sys.argv[1]); c = int(sys.argv[2]); leaves = [int(x) for x in sys.argv[3].split(',')]; var = sys.argv[4]; D = fam.star(c, leaves)
    ALL = ['C', 'P', 'A1', 'A2', 'A3', 'A4', 'U1', 'U2', 'U3', 'U4', 'V1', 'V2', 'V3', 'V4']; st = []
    for s in sys.argv[5].split(','): st += (ALL if s == 'ALL' else [x + '*' for x in ALL] if s == 'ALL*' else [s])
    mini = len(sys.argv) > 6 and sys.argv[6] == 'min'; reqs = []; names = []
    for s in st:
        reqs += reqs_of(D, s); names.append(s); r = solve(D, reqs, var, tmo)
        out = dict(centre=c, leaves=leaves, N=r['N'], variant=var, stages=list(names), words=len(reqs), result=r['result'], vars=r['vars'], clauses=r['clauses'], solve_sec=r['solve_sec'], bf_ok=(r['bf']['ok'] if 'bf' in r else None))
        open(LOG, 'a').write(json.dumps(dict(out, reqs=r['reqs'])) + '\n'); print(json.dumps(out), flush=True)
        if r['result'] == 'UNSAT':
            if mini:
                cur = list(reqs); i = 0; t0 = time.time()
                while i < len(cur):
                    trial = cur[:i] + cur[i + 1:]; r2 = solve(D, trial, var, tmo) if trial else dict(result='SAT')
                    if r2['result'] == 'UNSAT': cur = trial
                    else: i += 1
                r3 = solve(D, cur, var, max(tmo, 600), proof=True)
                out = dict(centre=c, leaves=leaves, N=r3['N'], variant=var, minimal_from=list(names), minimal=[[list(q[0])] + list(q[1:]) for q in cur], words=len(cur), result=r3['result'], header=r3.get('header'), header_ok=r3.get('header_ok'),
                           cnf_md5=r3.get('cnf_md5'), check=r3.get('check'), solve_sec=r3['solve_sec'], minimise_sec=round(time.time() - t0, 1))
                open(LOG, 'a').write(json.dumps(out) + '\n'); print(json.dumps(out), flush=True)
            break
