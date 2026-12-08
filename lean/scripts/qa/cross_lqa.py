#!/usr/bin/env python3
"""cross_lqa.py (L-LEAN-QA): compare the formulas Lean checks with L-QA's formulas (independent encoders).

  python3 -I scripts/cross_lqa.py SCRATCH [piece ...]

Lean's formulas (`qadump`) and L-QA's (gen_phia.py / pieces.py, imported unchanged) use different variable
numbers for the permutation and LEX variables (Lean: order of Mathlib's permsOfList, the LEX encoding of
Census/Gen.lean; L-QA: itertools order, gen_phi.py's LEX).  The clauses over the 36 cell variables only are
comparable: NSC, DIAGA, NONF, the cube / listed / record blocking clauses and the units.  For each formula this
checks that the two sets of such clauses are equal (after L-QA's own deduplication; Lean's lists may repeat a
clause), and prints the counts.  Exit status 1 on a difference.
"""
import sys, os, json, subprocess
import numpy as np
Q = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))
LQA = os.path.join(Q, '..', 'prover', 'lanes', 'LQA'); sys.path.insert(0, LQA)
import gen_phia as GP
SC = sys.argv[1]; os.makedirs(SC, exist_ok=True)
pieces = [int(x) for x in sys.argv[2:]] or [0, 1, 100, 200, 332]

def lean_cls(args):
    out = os.path.join(SC, 'x.cnf')
    subprocess.run([Q + '/.lake/build/bin/qadump'] + args + [out], check=True)
    cls = []
    for l in open(out):
        if l.startswith('p'): continue
        cls.append(tuple(int(x) for x in l.split()[:-1]))
    os.remove(out)
    return cls

def s_only(cls):
    return {frozenset(c) for c in cls if all(abs(l) <= 36 for l in c)}

D = json.load(open(os.path.join(LQA, 'data', 'forcing.json')))
bad = 0
for b, base in ((0, '33'), (1, '6')):
    L = lean_cls(['fb', str(b)])
    q = GP.BASE33 if base == '33' else GP.BASE6
    units = {GP.S(6 * r + q[r]) for r in range(6)}
    fam = []
    GP.scope(lambda cl, f: fam.append((tuple(sorted(set(cl))), f)), 'forcing', False, base)
    pos1 = sum(1 << (u - 1) for u in units)
    for ci, (std, level, P0, N0) in enumerate(D['cubes']):
        for g in range(1440):
            P, N = GP.img(P0, g), GP.img(N0, g)
            if N & pos1: continue
            fam.append((tuple([-GP.S(c) for c in range(36) if P >> c & 1] + [GP.S(c) for c in range(36) if N >> c & 1]), 'CUBE'))
    for R in D['R']:
        for Rg in sorted({GP.img(R, g) for g in range(1440)}):
            if (~Rg) & ((1 << 36) - 1) & pos1: continue
            fam.append((tuple(GP.block_mask(Rg)), 'LISTED'))
    A = {frozenset(c) for c, f in fam if f in ('NSC', 'DIAGA', 'BASE', 'CUBE', 'LISTED')
         and (f == 'BASE' or not any(l in units for l in c))}
    B = s_only(L)
    nc = len({frozenset(c) for c, f in fam if f == 'CUBE'}); nl = len({frozenset(c) for c, f in fam if f == 'LISTED'})
    r = dict(formula='fb%d' % b, lean_clauses=len(L), lean_cell_only=len(B), lqa_cell_only=len(A), equal=A == B,
             lqa_distinct_cube_images=nc, lqa_distinct_listed_images=nl)
    print(json.dumps(r), flush=True); bad += A != B

Z = np.load(os.path.join(LQA, 'data', 'nf.npz')); LEX = Z['lex']
leaves = {}
for l in open(os.path.join(LQA, 'tree_k5000.txt')):
    t = l.split(); leaves[int(t[0])] = [int(x) for x in t[2].split(',')] if len(t) > 2 and t[2] else []
base = []
GP.scope(lambda cl, f: base.append((tuple(sorted(set(cl))), f)), 'nonforcing', True, None)
for k in pieces:
    lits = leaves[k]; uset = set(lits)
    pos1 = sum(1 << (u - 1) for u in lits if u > 0); neg1 = sum(1 << (-u - 1) for u in lits if u < 0)
    m = ((LEX & np.uint64(neg1)) == 0) & ((LEX & np.uint64(pos1)) == np.uint64(pos1))
    A = {frozenset(c) for c, f in base if f in ('NSC', 'DIAGA', 'NONF') and not any(l in uset for l in c)}
    A |= {frozenset(GP.block_mask(int(R))) for R in LEX[m].tolist()} | {frozenset([u]) for u in lits}
    L = lean_cls(['piece', str(k)]); B = s_only(L)
    r = dict(formula='p%d' % k, lean_clauses=len(L), lean_cell_only=len(B), lqa_cell_only=len(A), equal=A == B,
             records=int(m.sum()))
    print(json.dumps(r), flush=True); bad += A != B
sys.exit(1 if bad else 0)
