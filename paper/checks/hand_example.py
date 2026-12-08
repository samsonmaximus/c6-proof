#!/usr/bin/env python3
"""Check the hand-worked example of Section 2 of the paper (Proposition "a table excluded by hand").

The support S0 below is not split-compatible and is a union of permutation matrices.  The script
re-derives every step of the proof in the text: each forbidden pair of cells really closes a rainbow
hexagon through a cell of S0, and the case analysis is exhaustive.  It uses no SAT solver.
"""
import itertools, sys

C = range(6)
S0 = {(0,3),(0,4),(0,5),(1,0),(1,2),(1,4),(2,0),(2,3),(2,4),(3,0),(3,5),(4,2),(4,3),(5,1)}

# 1. S0 lies in no mask, and every cell lies on a permutation inside S0.
masks = []
for B in itertools.combinations(C, 3):
    if 0 in B:
        masks.append({(x, y) for x in C for y in C if (x in B) == (y in B)})
        masks.append({(x, y) for x in C for y in C if (x in B) != (y in B)})
assert not any(S0 <= m for m in masks), "S0 is split-compatible"
perms_in = [p for p in itertools.permutations(C) if all((x, p[x]) in S0 for x in C)]
assert {(x, p[x]) for p in perms_in for x in C} == S0, "S0 has no total support"

# 2. The hexagon rule: a cell (x,z) of D_uw and a cell (y,z') of D_vw cannot both be present
#    if x,z,y,z' are distinct and the two remaining colours form a cell of S0 (in either order).
def clash(pcell, qcell):
    x, z = pcell; y, zz = qcell
    if len({x, z, y, zz}) < 4: return False
    s, t = [c for c in C if c not in (x, z, y, zz)]
    return (s, t) in S0 or (t, s) in S0

# 3. The proof.  P = supp D_uw contains (0,4); Q = supp D_vw contains (3,4).
P_yes, Q_yes = {(0, 4)}, {(3, 4)}
Q_no = {q for q in itertools.product(C, C) if clash((0, 4), q)}
P_no = {p for p in itertools.product(C, C) if clash(p, (3, 4))}
assert {(3,5),(1,5),(2,1),(2,3)} <= Q_no and {(0,5),(1,2),(1,5),(2,5)} <= P_no

# Rows with u=1, v=2 exist ((1,2) is a cell of S0); w has some colour z there.
z_options = [z for z in C if (1, z) not in P_no and (2, z) not in Q_no]
assert z_options == [0, 4], z_options

# w takes colour 5 on rows of some type (x,y,5) with (x,y) in S0.
five = [(x, y) for (x, y) in sorted(S0) if (x, 5) not in P_no and (y, 5) not in Q_no]
assert five == [(3,0),(3,5),(4,2)], five
for z in z_options:                      # in either case of z ...
    for (x, y) in five:                  # ... every candidate type (x,y,5) closes a hexagon
        assert clash((x, 5), (2, z)) or clash((1, z), (y, 5)), (z, x, y)
print("hand example: all steps verified;", len(S0), "cells,", len(perms_in), "permutations inside S0")
