#!/usr/bin/env python3
"""mkbundle.py (L-QT): build a triangle certificate (bundle + instance certificates) with the engine.  NOT part of the trust base:
the bundle is verified by tqbundle.py.
   make(name, S, hyps, classes, colours, weights, q, design) -> (ok, info)
classes = [T1,T2,T3] lists of cells; colours = (g1,c1,g2,c2,g3,c3); weights = (a1,a2,a3) integers, a1+a2+a3 <= q.
If an instance is FEASIBLE the feasible point of the engine (D and the measure of the designated word) is returned."""
import sys, os, json, time
import dq, tri
HERE = os.path.dirname(os.path.abspath(__file__))

def make(name, S, hyps, classes, colours, weights, q, design='one', tl=900, statement='', designs=None, log=None):
    assert sum(weights) <= q and min(weights) >= 1 and sorted(colours) == list(range(6))
    g = {1: colours[0], 2: colours[2], 3: colours[4]}; c = {1: colours[1], 2: colours[3], 3: colours[5]}; insts = []; recs = []
    for i in (1, 2, 3):
        j = tri.TGT[i]; des = (designs or {}).get(i, design)
        for cell in classes[i - 1]:
            cname = '%s_i%d_%d%d' % (name, i, cell[0], cell[1])
            rec, I = tri.run_one(S, hyps, tuple(cell), c[i], [tuple(s) for s in classes[j - 1]], g[j], weights[i - 1], q, des, tl, export=os.path.join(HERE, 'certs', cname + '.json'), name=cname)
            recs.append(rec)
            if log: open(log, 'a').write(json.dumps(dict(bundle=name, **rec)) + '\n')
            if rec['result'] != 'INFEASIBLE' or rec['unverified']: return False, dict(failed=cname, i=i, records=recs)
            insts.append(dict(i=i, cell=list(cell), cert=cname + '.json', design=des))
    B = dict(name=name, kind='triangle', S=[list(s) for s in sorted(S)], hyps=[[[[list(k), v] for k, v in co.items()], ka] for co, ka in hyps], classes=[[list(s) for s in T] for T in classes],
             colours=list(colours), weights=list(weights), q=q, instances=insts, statement=statement)
    path = os.path.join(HERE, 'certs', name + '.bundle.json'); json.dump(B, open(path, 'w')); return True, dict(bundle=path, records=recs)
