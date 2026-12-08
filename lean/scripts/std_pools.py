#!/usr/bin/env python3
"""std_pools.py (lane L-LEAN-STD): write the cut pools of record of the class (a) standard
instances as text for Lean (lean/data/std/*.txt, one cut vector per line, format of r45lib.py),
with md5s.  Sources (read only): prover/lanes/LQH/uni2_state/engine.pkl (3-word pools of the
non-forcing tables), uni4_state/engine4.pkl (4-word pools), qa_state/state_af.pkl (3-word pools
of the forcing cubes).  The md5 of the 3-word table pools in LQH's convention
(md5(pickle.dumps([list(map(int, c)) for c in cuts]))) is compared with results_uni.jsonl."""
import os, sys, pickle, hashlib, json
L = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LQH = os.path.join(os.path.dirname(L), 'prover', 'lanes', 'LQH')
OUT = os.path.join(L, 'data', 'std')
REC = {'off': 'f460f2d11f4912874ac98a90d8667cb3', 'diag': 'e13fc4ceb65beed17740a577a643fe21'}
os.makedirs(OUT, exist_ok=True)
md5f = lambda p: hashlib.md5(open(p, 'rb').read()).hexdigest()
lines = []
def write(name, rows, src):
    p = os.path.join(OUT, name)
    with open(p, 'w') as f:
        for r in rows: f.write(' '.join(map(str, r)) + '\n')
    lines.append('%s  %s  (%d cuts; from %s)' % (md5f(p), name, len(rows), src))
e3 = pickle.load(open(os.path.join(LQH, 'uni2_state', 'engine.pkl'), 'rb'))
for std in ('off', 'diag'):
    cuts = e3['cuts_' + std]
    m = hashlib.md5(pickle.dumps([list(map(int, c)) for c in cuts])).hexdigest()
    assert m == REC[std], (std, m)
    for c in cuts: assert len(c) == 57
    write('pool3_%s.txt' % std, [list(map(int, c)) for c in cuts], 'LQH/uni2_state/engine.pkl cuts_%s, LQH cuts_md5 %s' % (std, m))
e4 = pickle.load(open(os.path.join(LQH, 'uni4_state', 'engine4.pkl'), 'rb'))
SUBS4 = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3), (0, 1, 2, 3)]
for std in ('off', 'diag'):
    rows = []
    for (ui, y, z0, zc, w) in e4['cuts_' + std]:
        assert len(y) == 6 * len(SUBS4[ui]) and len(zc) == 36 and len(w) == 5
        rows.append([int(ui)] + list(map(int, y)) + [int(z0)] + list(map(int, zc)) + list(map(int, w)))
    write('pool4_%s.txt' % std, rows, 'LQH/uni4_state/engine4.pkl cuts_%s' % std)
sa = pickle.load(open(os.path.join(LQH, 'qa_state', 'state_af.pkl'), 'rb'))
for std in ('off', 'diag'):
    cuts = sa['engine']['cuts_' + std]
    for c in cuts: assert len(c) == 57
    write('af3_%s.txt' % std, [list(map(int, c)) for c in cuts], 'LQH/qa_state/state_af.pkl engine cuts_%s' % std)
src = {f: md5f(os.path.join(LQH, f)) for f in ('uni2_state/engine.pkl', 'uni4_state/engine4.pkl', 'qa_state/state_af.pkl')}
with open(os.path.join(OUT, 'MD5SUMS'), 'w') as f:
    f.write('# written by lean/scripts/std_pools.py\n')
    for k, v in src.items(): f.write('%s  ../../../prover/lanes/LQH/%s\n' % (v, k))
    for l in lines: f.write(l + '\n')
print(open(os.path.join(OUT, 'MD5SUMS')).read())
