#!/usr/bin/env python3
"""val_wl_sub.py (L-QT, round 2): sub-instance controls for the word-level cross-check.  For a plain depth-2 certificate and one D, solve at word
 level (L-QD's wl.py) the instance with level 1 and (a) each single conditional node, (b) no conditional node but with the trigger of every
 conditional node FORBIDDEN (p has no row of the trigger type) -- via instance surgery is not possible in wl.py, so (b) is done by decoding (a)-models.
   python3 val_wl_sub.py cert.json TMO 'D'"""
import sys, json, gzip
sys.path.insert(0, '/home/user/erdos811-workspace/prover/lanes/LQD')
import wl
SCR = '/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqt'
f = sys.argv[1]; tmo = int(sys.argv[2]); J = json.loads(gzip.open(f, 'rb').read() if f.endswith('.gz') else open(f, 'rb').read())
D = [[int(x) for x in r.split(',')] for r in sys.argv[3].split('/')]; out = []
for n in J['nodes'][2:]:
    J1 = dict(J, nodes=J['nodes'][:2] + [n]); res, words, info = wl.solve(J1, D, tmo, tag='lqt_sub', scr=SCR); trig = None
    if words:
        u, v, p = words[0], words[1], words[2]; g = str(n['req'][0]); trig = sum(1 for x in range(len(u)) if u[x] == v[x] == p[x] == g)
    out.append((n['req'], res, trig, info['sec'])); print(n['req'], res, 'rows of trigger type in the model:', trig, info['sec'], (words[2] if words else ''), flush=True)
r = dict(cert=f, D=sys.argv[3], N=6 * sum(D[0]), level1_plus_single_conditional=out); open('val_wl.jsonl', 'a').write(json.dumps(r) + '\n')
