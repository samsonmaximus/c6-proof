#!/usr/bin/env python3
"""std_cubes.py (lane L-LEAN-STD): cubes that cover the standard images of one table of record.

  std_cubes.py TAG OUT.txt [LIMIT]

TAG 0..4 = S1diag, S1off, M1, M2diag, M2off (the tags of lean_qa's records, data/qa/records.txt).
For the table's formula (kind, rule of record, pool: TABLES below) the base clause set is the one
Lean defines (`stdengine dimacs`, no cubes).  Greedy cover: an image not yet covered is solved
under its 36 cell literals (CaDiCaL via pysat); the failed assumptions are shrunk by deletion
(the literal of the standard cell is kept); the cube is added and every image it matches is
covered.  Output: one line `pos neg` (36-bit masks) per cube.  Untrusted: every cube is checked
by Lean (batch modules), and the matching of the records by a Lean computation."""
import os, sys, subprocess, time, json
import numpy as np
from pysat.solvers import Solver
L = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SP = os.environ.get('STDTMP', os.path.join(L, '.lake', 'std'))
TABLES = {0: ('3:0,0,1', 0, 'pool3_diag.txt'), 1: ('3:0,1,2', 0, 'pool3_off.txt'),
          2: ('3:0,0,1', 1, 'pool3_diag.txt'), 3: ('4:0,0,1,2', 1, 'pool4_diag.txt'),
          4: ('4:0,1,2,3', 1, 'pool4_off.txt')}

def records(path=None):
    """(img, h, tag) of the 737,157 records of lean_qa's data/qa/records.txt (Pieces.decodeRecAt)."""
    path = path or os.path.join(L, 'data', 'qa', 'records.txt')
    b = open(path, 'rb').read()
    n = len(b) // 9
    a = np.frombuffer(b[:9 * n], dtype=np.uint8).reshape(n, 9).astype(np.uint64) - np.uint64(48)
    v = np.zeros(n, dtype=object)
    out = []
    for i in range(n):
        x = 0
        for j in range(8, -1, -1): x = x * 64 + int(a[i, j])
        out.append((x % (1 << 36), (x >> 36) % (1 << 11), x >> 47))
    return out

def base_cnf(kind, rule, pool, out):
    subprocess.run([os.path.join(L, '.lake', 'build', 'bin', 'stdengine'), 'dimacs', kind, str(rule),
                    os.path.join(L, 'data', 'std', pool), '-', out], check=True, stdout=subprocess.DEVNULL)
    cls = []; qv = None
    for line in open(out):
        if line.startswith('c qvars'): qv = list(map(int, line.split()[2:]))
        elif line[0] in 'cp': continue
        else: cls.append(list(map(int, line.split()))[:-1])
    return cls, qv

def cover(kind, rule, pool, ims, stdbit, log=None, limit=None):
    os.makedirs(SP, exist_ok=True)
    cnf = os.path.join(SP, 'base_%s_%d.cnf' % (kind.replace(':', '_').replace(',', ''), rule))
    cls, qv = base_cnf(kind, rule, pool, cnf)
    os.remove(cnf)
    assert all(q > 0 for q in qv)
    s = Solver(name='cadical153', bootstrap_with=cls)
    lit = lambda j, pos: qv[j] if pos else -qv[j]
    cell_of = {qv[j]: j for j in range(36)}
    ims = np.asarray(ims, dtype=np.uint64)
    assert ((ims >> np.uint64(stdbit)) & np.uint64(1)).all()
    covered = np.zeros(len(ims), bool); cubes = []; nsolve = 0; t0 = time.time()
    order = np.random.default_rng(811).permutation(len(ims))   # random order: larger cubes first
    for i in order:
        if covered[i]: continue
        if limit and len(cubes) >= limit: break
        im = int(ims[i]); a = [lit(j, (im >> j) & 1) for j in range(36)]
        nsolve += 1
        if s.solve(assumptions=a):
            raise RuntimeError('image %d (%d) not refuted' % (i, im))
        core = list(s.get_core()); k = 0
        while k < len(core):
            if core[k] == qv[stdbit]: k += 1; continue
            t = core[:k] + core[k + 1:]; nsolve += 1
            if not s.solve(assumptions=t):
                c2 = set(s.get_core()); core = [x for x in t if x in c2 or x == qv[stdbit]]
            else: k += 1
        if qv[stdbit] not in core: core.append(qv[stdbit])
        pm = sum(1 << cell_of[x] for x in core if x > 0); nm = sum(1 << cell_of[-x] for x in core if x < 0)
        cubes.append((pm, nm))
        covered |= ((ims & np.uint64(pm)) == np.uint64(pm)) & ((ims & np.uint64(nm)) == 0)
        if log and len(cubes) % 200 == 0:
            print('cubes', len(cubes), 'covered', int(covered.sum()), 'of', len(ims), 'solves', nsolve,
                  'time %.0f' % (time.time() - t0), file=log, flush=True)
    return cubes, int(covered.sum()), nsolve, time.time() - t0

if __name__ == '__main__':
    tag = int(sys.argv[1]); out = sys.argv[2]; limit = int(sys.argv[3]) if len(sys.argv) > 3 else None
    kind, rule, pool = TABLES[tag]
    recs = records()
    ims = sorted({r[0] for r in recs if r[2] == tag})
    stdbit = 1 if kind in ('3:0,1,2', '4:0,1,2,3') else 0
    cubes, cov, ns, dt = cover(kind, rule, pool, ims, stdbit, log=sys.stderr, limit=limit)
    with open(out, 'w') as f:
        for p, n in cubes: f.write('%d %d\n' % (p, n))
    print(json.dumps(dict(tag=tag, kind=kind, rule=rule, pool=pool, images=len(ims), cubes=len(cubes),
                          covered=cov, solves=ns, seconds=round(dt, 1))))
