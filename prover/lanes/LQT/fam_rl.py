#!/usr/bin/env python3
"""fam_rl.py (L-QT, round 3): row-level ladder, then minimal contradictory demand set (fam_ladder.py + fam_rolecore.py).
   python3 fam_rl.py TMO VARIANT 'c;n1,n2,n3,n4' [STAGES] [seeds=0]"""
import sys, os, json, subprocess
HERE = os.path.dirname(os.path.abspath(__file__)); tmo = sys.argv[1]; var = sys.argv[2]; c, ls = sys.argv[3].split(';')
stages = sys.argv[4] if len(sys.argv) > 4 else 'C*,P*,A1*,A2*,A3*,A4*,U1*,V1*,U2*,V2*,U3*,V3*,U4*,V4*'; seeds = sys.argv[5].split(',') if len(sys.argv) > 5 else ['0']
o = subprocess.run(['python3', os.path.join(HERE, 'fam_ladder.py'), tmo, c, ls, var, stages], capture_output=True, text=True).stdout; print(o, flush=True); last = None
for l in o.strip().split('\n'):
    if l.startswith('{'): last = json.loads(l)
if last and last['result'] == 'UNSAT':
    for sd in seeds:
        o = subprocess.run(['python3', os.path.join(HERE, 'fam_rolecore.py'), c, ls, var, ','.join(last['stages']), sd], capture_output=True, text=True); print(o.stdout[-2500:], o.stderr[-800:], flush=True)
