#!/usr/bin/env python3
"""defect_links.py (L-QT, round 2, task 1): links whose SOURCE is a defect cell and/or whose TARGET is a heavy transposition cell, a defect
cell or a union of cells, at a FIXED matrix D of support 8 (Evidence).
   python3 defect_links.py a,b,c,T DESIGN [q] [tl]
 Support 8: D(1,2)=D(2,1)=a, D(0,3)=D(3,0)=b, D(0,1)=D(1,0)=c.  At the failing points c is heavy and a, b are tiny:
 heavy pair H = {(0,1),(1,0)}; defect cells: (0,3),(3,0) (outside the mask {0,1,2}) and (1,2),(2,1) (outside the mask {0,1,3}).
 For every source cell s in SRC, colour c != colours of s, and every target (class, colour g) in TGT:  e = largest feasible fraction (grid 1/q)
 of the target class on which a word covering an s-row in colour c differs from g.   'dead' = infeasible without the row."""
import sys, json, time, os, s8, tri
a, b, c, T = map(int, sys.argv[1].split(',')); design = sys.argv[2]; q = int(sys.argv[3]) if len(sys.argv) > 3 else 16; tl = float(sys.argv[4]) if len(sys.argv) > 4 else 60
hy = s8.fix(a, b, c, T); OUT = 'defect_links.jsonl'
SRC = [(0, 3), (3, 0), (1, 2), (2, 1), (0, 1), (1, 0)]
TGT = [('H01:0', [(0, 1)], 0), ('H01:1', [(0, 1)], 1), ('H10:0', [(1, 0)], 0), ('H10:1', [(1, 0)], 1), ('H both:0', [(0, 1), (1, 0)], 0), ('H both:1', [(0, 1), (1, 0)], 1),
       ('def03:0', [(0, 3)], 0), ('def03:3', [(0, 3)], 3), ('def30:3', [(3, 0)], 3), ('def 03+30:3', [(0, 3), (3, 0)], 3), ('def 03+30:0', [(0, 3), (3, 0)], 0), ('def12:1', [(1, 2)], 1), ('def12:2', [(1, 2)], 2), ('def 12+21:2', [(1, 2), (2, 1)], 2),
       ('all defect:2', [(0, 3), (3, 0), (1, 2), (2, 1)], 2), ('u=0 rows:0', [(0, 0), (0, 1), (0, 3)], 0), ('v=0 rows:0', [(0, 0), (1, 0), (3, 0)], 0), ('u=1 rows:1', [(1, 1), (1, 0), (1, 2)], 1),
       ('A0:0', [(0, 0)], 0), ('A1:1', [(1, 1)], 1), ('A2:2', [(2, 2)], 2), ('A3:3', [(3, 3)], 3), ('A4:4', [(4, 4)], 4), ('A5:5', [(5, 5)], 5)]
done = set()
if os.path.exists(OUT):
    for l in open(OUT):
        r = json.loads(l)
        if r['D'] == [a, b, c, T] and r['design'] == design and r['q'] == q: done.add((tuple(r['src']), r['c'], r['tgt']))
for s in SRC:
    for col in range(6):
        if col in s: continue
        dead = False
        for name, cells, g in TGT:
            if g == col or (tuple(s), col, name) in done: continue
            if dead: e, st = -1.0 / q, 'dead'
            else:
                t0 = time.time(); e, st, _ = tri.max_eps(s8.S8, hy, s, col, cells, g, design, q, tl); dead = st == 'dead'
            r = dict(D=[a, b, c, T], design=design, q=q, src=list(s), c=col, tgt=name, emax=e, status=st); open(OUT, 'a').write(json.dumps(r) + '\n')
print('done')
