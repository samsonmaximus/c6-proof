#!/usr/bin/env python3
"""cover.py (L-QC): cube cover of class (b) with the universal depth-1 engine (resumable).

  python3 cover.py TAG ORDER BUDGET_SEC CAP_SEC [SEED]
    TAG    : name of the run; state in state_TAG/ (pool.pkl, status.npy), records in results_cover_TAG.jsonl, cubes_TAG.jsonl
    ORDER  : 'small'  = all classes of the shapes {5,1}, {4,2}, {4,1,1}, {2,2,2} in list order
             'six'    = the classes of shape {6} in random order (SEED)
             'lowvc'  = the classes of shape {6}, those whose off-diagonal cells are met by few colours first
             'file:F' = the masks listed in the JSON file F (list of {mask: ...}), mapped to their classes
Loop: take the next class that is not yet inside a learnt cube; run the engine on its canonical support S (shared cut pool);
  KILLED   -> shrink the UNSAT core over the 36 support literals (pure SAT calls), record the cube and the length of the clause
              log at that moment; mark every class of the census that has a member matched by the cube (= matched by one of the
              1440 images of the cube);
  FEASIBLE -> the class is recorded as resistant at depth 1 (status -1);   UNKNOWN (cap or rounding failure) -> status -2.
status.npy: one int32 per class of classb_all.bin: 0 open, c+1 = inside cube c of this run, -1 feasible at depth 1, -2 unknown,
            -3 = skipped because inside a cube of another run, -4 = skipped because FEASIBLE in another run, -5 = skipped because capped (UNKNOWN) in another run
            (environment MERGE=tag,tag: the other runs' status files are read at the start and at every checkpoint).
"""
import sys, os, json, time, ctypes, random
import numpy as np
import importlib
cq = importlib.import_module(os.environ.get('ENGINE', 'cq'))      # cq = depth 1 (design L1); cq2 = depth 2 (design RG)

HERE = os.path.dirname(os.path.abspath(__file__))
LIB = ctypes.CDLL(os.path.join(HERE, 'covlib.so'))
LIB.cover.argtypes = [ctypes.c_void_p, ctypes.c_int, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int, ctypes.c_void_p, ctypes.c_void_p]; LIB.cover.restype = ctypes.c_int
SHAPES = ['6', '51', '42', '411', '222']

def census():
    A = np.fromfile(os.path.join(HERE, 'classb_all.bin'), dtype=np.uint64)
    return np.ascontiguousarray(A & np.uint64((1 << 36) - 1)), ((A >> np.uint64(40)) & np.uint64(15)).astype(int), ((A >> np.uint64(44)) & np.uint64(1)).astype(bool)

def cube_images(G, pos, neg):
    im = sorted(set(zip(G.all_images(pos).tolist(), G.all_images(neg).tolist())))
    return np.array([p for p, n in im], dtype=np.uint64), np.array([n for p, n in im], dtype=np.uint64)

def matched(M, G, pos, neg, skip=None):
    P, N = cube_images(G, pos, neg); out = np.zeros(len(M), dtype=np.uint8)
    sk = np.ascontiguousarray(skip.astype(np.uint8)) if skip is not None else None
    LIB.cover(M.ctypes.data, len(M), P.ctypes.data, N.ctypes.data, len(P), sk.ctypes.data if sk is not None else None, out.ctypes.data)
    return out.astype(bool)

def main():
    tag, order, budget, cap = sys.argv[1], sys.argv[2], float(sys.argv[3]), float(sys.argv[4]); seed = int(sys.argv[5]) if len(sys.argv) > 5 else 811
    M, shape, forcing = census(); n = len(M); t00 = time.time()
    sd = os.path.join(HERE, 'state_' + tag); os.makedirs(sd, exist_ok=True)
    fres = os.path.join(HERE, 'results_cover_%s.jsonl' % tag); fcub = os.path.join(HERE, 'cubes_%s.jsonl' % tag)
    E = cq.Engine(boost=float(os.environ.get('BOOST', '0'))); G = E.G; c00 = time.process_time()
    status = np.zeros(n, dtype=np.int32); ncube = 0
    if os.path.exists(os.path.join(sd, 'pool.pkl')):
        E.load(os.path.join(sd, 'pool.pkl')); status = np.load(os.path.join(sd, 'status.npy'))
        cubes = [json.loads(l) for l in open(fcub)] if os.path.exists(fcub) else []
        cubes = [c for c in cubes if c['nlog'] <= len(E.log)]; ncube = len(cubes)       # cubes found after the last checkpoint are dropped
        status[status > ncube] = 0
        open(fcub, 'w').write(''.join(json.dumps(c) + '\n' for c in cubes))
        print('resumed: pool', len(E.recs) - E.nstatic, 'log', len(E.log), 'cubes', ncube, 'open', int((status == 0).sum()), flush=True)
    else:
        for f in (fcub, fres):        # a fresh start: records of an earlier process without a checkpoint must not be mixed in
            if os.path.exists(f): os.replace(f, f + '.discarded_%d' % int(time.time()))
    if order == 'small': todo = [i for i in range(n) if shape[i] != 0]
    elif order == 'six': todo = [i for i in range(n) if shape[i] == 0]; random.Random(seed).shuffle(todo)
    elif order == 'lowvc':       # shape {6}, small vertex cover number of the off-diagonal graph first (random inside each value)
        import vc; V = vc.vc_all(M); todo = [i for i in range(n) if shape[i] == 0]; random.Random(seed).shuffle(todo); todo.sort(key=lambda i: int(V[i]))
    else:
        idx = {int(m): i for i, m in enumerate(M)}; import symcanon
        todo = [r['cls'] if 'cls' in r else idx[symcanon.canon(G, int(r['mask']))] for r in json.load(open(order[5:]))]
    last = time.time(); nk = 0; others = [t for t in os.environ.get('MERGE', '').split(',') if t]
    def merge():           # classes already inside a cube of another run are skipped here (status -3); they are never claimed by this run
        for t in others:
            p = os.path.join(HERE, 'state_' + t, 'status.npy')
            if os.path.exists(p):
                try:
                    o = np.load(p); status[(status == 0) & (o > 0)] = -3
                    if os.environ.get('SKIPUNK', '1') == '1': status[(status == 0) & (o == -2)] = -5      # SKIPUNK=0: retry classes capped elsewhere
                    if os.environ.get('SKIPFEAS', '1') == '1': status[(status == 0) & (o == -1)] = -4
                except Exception: pass
    def checkpoint():
        E.dump(os.path.join(sd, 'pool.pkl')); np.save(os.path.join(sd, 'status.tmp.npy'), status); os.replace(os.path.join(sd, 'status.tmp.npy'), os.path.join(sd, 'status.npy')); merge()
    merge()
    for i in todo:
        if status[i] != 0: continue
        if time.process_time() - c00 > budget: break                  # the budget is CPU time of this process
        S = int(M[i]); t0 = time.time(); v, inf = E.kill(S, cap)
        rec = dict(cls=i, mask=S, shape=SHAPES[shape[i]], forcing=bool(forcing[i]), cells=bin(S).count('1'), verdict=v, it=inf['it'], newcuts=inf['newcuts'], newclauses=inf['newclauses'], sec=inf['sec'],
                   pool=len(E.recs) - E.nstatic, log=len(E.log), t=round(time.time() - t00, 1), cpu=round(time.process_time() - c00, 1))
        if v == 'KILLED':
            t1 = time.time(); pos, neg = E.shrink_core(inf['core'], inf['labels']); assert (S & pos) == pos and (S & neg) == 0
            t2 = time.time(); full = (ncube % 20 == 0)                      # every 20th cube: count all matched classes (statistic only)
            cov = matched(M, G, pos, neg, skip=None if full else (status != 0)); assert cov[i]
            new = cov & (status == 0); status[new] = ncube + 1
            cb = dict(cube=ncube, cls=i, mask=S, pos=pos, neg=neg, lits=bin((pos | neg) & ~cq.DIAG).count('1'), nlog=len(E.log), classes_matched=int(cov.sum()) if full else None, classes_new=int(new.sum()))
            rec['match_sec'] = round(time.time() - t2, 2)
            open(fcub, 'a').write(json.dumps(cb) + '\n'); ncube += 1
            rec.update(cube=cb['cube'], lits=cb['lits'], classes_matched=cb['classes_matched'], classes_new=cb['classes_new'], shrink_sec=round(time.time() - t1, 2))
        elif v == 'FEASIBLE':
            status[i] = -1; rec['D'] = {str(s): round(x, 5) for s, x in inf['sol']['D'].items()}; rec['eps'] = inf['sol']['eps']
            if os.environ.get('SAVEFEAS'):          # everything realise_rg.py needs (the Boolean model's allowed types, guards, LP solution)
                import pickle; pickle.dump(dict(cls=i, mask=S, inf=inf), open(os.path.join(sd, 'feas_%d.pkl' % i), 'wb'))
        else:
            status[i] = -2; rec['fail'] = inf.get('fail', 'cap')
        rec['open'] = int((status == 0).sum()); rec['covered'] = int((status > 0).sum())
        open(fres, 'a').write(json.dumps(rec) + '\n'); nk += 1
        if time.time() - last > 300: checkpoint(); last = time.time(); print(json.dumps({k: rec[k] for k in ('t', 'cpu', 'pool', 'log', 'open', 'covered')}), 'cubes', ncube, flush=True)
    checkpoint()
    print('done', tag, 'supports processed', nk, 'cubes', ncube, 'covered', int((status > 0).sum()), 'feasible', int((status == -1).sum()), 'unknown', int((status == -2).sum()), 'open', int((status == 0).sum()), round(time.time() - t00), flush=True)

if __name__ == '__main__':
    main()
