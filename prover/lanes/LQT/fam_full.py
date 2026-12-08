#!/usr/bin/env python3
"""fam_full.py (L-QT, round 3): FULL question on the star with centre: m further balanced words, family rainbow-free and covering.
   python3 fam_full.py TMO c n1,n2,n3,n4 VARIANTS(e.g. FR) m [m ...]       UNSAT answers are re-proved with DRAT (drat-trim); SAT answers brute-force checked.
 Resumable: (D, m, variant) with a decided record in fam_full.jsonl are skipped."""
import sys, os, json, fam, fam_bf
HERE = os.path.dirname(os.path.abspath(__file__)); LOG = os.path.join(HERE, 'fam_full.jsonl')
tmo = int(sys.argv[1]); c = int(sys.argv[2]); leaves = [int(x) for x in sys.argv[3].split(',')]; variants = sys.argv[4]; D = fam.star(c, leaves); done = set()
if os.path.exists(LOG):
    for l in open(LOG):
        r = json.loads(l)
        if r['result'] in ('SAT', 'UNSAT'): done.add((json.dumps(r['D']), r['m'], r['variant']))
for m in map(int, sys.argv[5:]):
    for var in variants:
        if (json.dumps(D), m, var) in done: continue
        r = fam.run(D, m, var, 'full', tmo=tmo, proof=True); r['centre'] = c; r['leaves'] = leaves
        if 'words' in r: r['bf'] = fam_bf.full_check(r['words'], D, var)
        open(LOG, 'a').write(json.dumps(r) + '\n'); print(json.dumps({k: v for k, v in r.items() if k not in ('words', 'D', 'reqs')}), flush=True)
        if 'words' in r:
            print('SAT WORDS:')
            for w in r['words']: print('  ', w)
