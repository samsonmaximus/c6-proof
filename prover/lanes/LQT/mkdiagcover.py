#!/usr/bin/env python3
"""mkdiagcover.py (L-QT, round 2): cover file (tqcover.py format, kind 'plain') from the INFEASIBLE records of diag_cover.jsonl for one support.
   python3 mkdiagcover.py NAME      -> certs/NAME_diag.cover.json ; prints the orbits of unordered pairs of active colours WITHOUT a certificate."""
import sys, os, json
import dq, diag_cover
name = sys.argv[1]; recs = [json.loads(l) for l in open('diag_cover.jsonl')]; recs = [r for r in recs if r['name'] == name]; S = sorted(dq.parse_S(recs[0]['S']))
regs = []; done = set()
for r in recs:
    if r['result'] != 'INFEASIBLE' or tuple(r['orbit_rep']) in done: continue
    done.add(tuple(r['orbit_rep'])); hy = diag_cover.hyps(S, r['d'], r['c2'])
    regs.append(dict(name='H(%d,%d): D%d%d, D%d%d >= D(g,g) for the other active g; T(%d,%d); orbit %s' % (r['d'], r['c2'], r['d'], r['d'], r['c2'], r['c2'], r['d'], r['c2'], r['orbit']),
                     hyps=[[[[list(k), v] for k, v in sorted(co.items())], ka] for co, ka in hy], kind='plain', file=r['cert'], orbit=r['orbit']))
orbs = diag_cover.orbits(S); missing = [orb for P, orb in orbs if P not in done]
C = dict(name=name + '_diag', S=[list(s) for s in S], active=diag_cover.active(S), orbits=[orb for P, orb in orbs], uncertified_orbits=missing, regions=regs)
json.dump(C, open('certs/%s_diag.cover.json' % name, 'w')); print(name, 'active', C['active'], 'certified orbits', len(regs), 'uncertified', missing)
