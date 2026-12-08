#!/usr/bin/env python3
"""mk_data.py (L-LEAN-QA): the class (a) data of lane L-QA as Lean modules and data files.

  python3 -I scripts/mk_data.py            (run from lean/)

Inputs (read only, md5-checked against prover/lanes/LQA/data/MD5SUMS):
  prover/lanes/LQA/data/nf.npz      737,157 non-forcing class (a) list entries: lex-leader, tag, record image
  prover/lanes/LQA/data/nf_h.npy    h_k (index into gen_phia.G) with h_k . img_k = lex_k
  prover/lanes/LQA/data/forcing.json  355 cubes (std, level, pos, neg), 179 listed supports
  prover/lanes/LQA/tree_k5000.txt   the 333 leaves of the split tree (piece id, count, cube)
  prover/lanes/REF_45/residue54_identity.json  which lane (LQD / LQR) closes each of the 54 named supports
Outputs:
  data/qa/records.txt          the 737,157 records sorted by piece, 9 characters each (no newline):
                               v = img + 2^36 h + 2^47 tag, digits of 6 bits, least significant first, char 48 + digit;
                               tag 0 S1diag, 1 S1off, 2 M1, 3 M2diag, 4 M2off, 5 named (L-QD), 6 named (L-QR).
                               For tags 0-4 img is L-QA's record image I_k; for the named, the residue mask of
                               LQH/residue_final.json (the support the certificates name), with h recomputed.
  Erdos811/QA/Tree.lean        the split tree (as an `STree` term), piece starts and counts
  Erdos811/QA/FData.lean       the 355 cubes and 179 listed supports
Nothing here is trusted: a wrong record makes a piece check fail, and the meaning of every list is in Lean.
"""
import os, sys, json, hashlib, itertools, collections
import numpy as np

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..'))
LQA = ROOT + '/prover/lanes/LQA'; QA = ROOT + '/lean'

def md5(p):
    return hashlib.md5(open(p, 'rb').read()).hexdigest()
want = dict(l.split()[::-1] for l in open(LQA + '/data/MD5SUMS'))
for f in ('nf.npz', 'nf_h.npy', 'forcing.json'):
    assert md5(LQA + '/data/' + f) == want[f], f

PERMS = list(itertools.permutations(range(6)))
G = [(q, tr) for q in PERMS for tr in (0, 1)]
def cell_map(g):
    q, tr = G[g]
    return [(6 * q[c % 6] + q[c // 6]) if tr else (6 * q[c // 6] + q[c % 6]) for c in range(36)]
CMAP = np.array([cell_map(g) for g in range(1440)], dtype=np.int64)
def img(mask, g):
    o = 0
    for c in range(36):
        if mask >> c & 1: o |= 1 << int(CMAP[g, c])
    return o

Z = np.load(LQA + '/data/nf.npz'); H = np.load(LQA + '/data/nf_h.npy')
lex = Z['lex'].astype(np.uint64); tag = Z['tag'].astype(np.int64); im = Z['img'].astype(np.uint64)
h = H.astype(np.int64)
n = len(lex); assert n == 737157
# h . img = lex for all
L = np.zeros(n, dtype=np.uint64)
for c in range(36):
    L |= ((im >> np.uint64(c)) & np.uint64(1)) << CMAP[h, c].astype(np.uint64)
assert (L == lex).all()
# named: residue masks and lanes
rid = json.load(open(ROOT + '/prover/lanes/REF_45/residue54_identity.json'))
res = json.load(open(ROOT + '/prover/lanes/LQH/residue_final.json'))
assert len(rid) == 54 and all(r['mask'] == res[r['residue_index']]['mask'] for r in rid)
canon = {}
for r in rid:
    m = r['mask']; ims = [img(m, g) for g in range(1440)]; Lm = min(ims)
    canon[Lm] = (m, ims.index(Lm), 5 if r['lane'] == 'LQD' else 6)
named = np.nonzero(tag == 5)[0]; assert len(named) == 54
for i in named:
    m, g, t = canon[int(lex[i])]
    im[i] = m; h[i] = g; tag[i] = t
assert collections.Counter(tag.tolist()) == {0: 666006, 1: 69909, 2: 66, 3: 1116, 4: 6, 5: 3, 6: 51}
L = np.zeros(n, dtype=np.uint64)
for c in range(36):
    L |= ((im >> np.uint64(c)) & np.uint64(1)) << CMAP[h, c].astype(np.uint64)
assert (L == lex).all()

# tree
leaves = []
for l in open(LQA + '/tree_k5000.txt'):
    t = l.split(); lits = [int(x) for x in t[2].split(',')] if len(t) > 2 and t[2] else []
    leaves.append((int(t[0]), int(t[1]), lits))
assert [p for p, _, _ in leaves] == list(range(len(leaves))) and len(leaves) == 333
piece = np.full(n, -1, dtype=np.int64)
for pid, cnt, lits in leaves:
    pos = sum(1 << (u - 1) for u in lits if u > 0); neg = sum(1 << (-u - 1) for u in lits if u < 0)
    m = ((lex & np.uint64(neg)) == 0) & ((lex & np.uint64(pos)) == np.uint64(pos))
    assert int(m.sum()) == cnt and (piece[m] == -1).all()
    piece[m] = pid
assert (piece >= 0).all()
order = np.argsort(piece, kind='stable')
starts = []; counts = []; s = 0
for pid, cnt, _ in leaves:
    starts.append(s); counts.append(cnt); s += cnt
v = im[order].astype(object)
out = bytearray()
for k, i in enumerate(order):
    x = int(im[i]) + (int(h[i]) << 36) + (int(tag[i]) << 47)
    assert int(im[i]) < 1 << 36 and int(h[i]) < 1440
    for j in range(9):
        out.append(48 + (x & 63)); x >>= 6
    assert x == 0
os.makedirs(QA + '/data/qa', exist_ok=True)
open(QA + '/data/qa/records.txt', 'wb').write(bytes(out))

# the tree as a term: build from the leaves (prefix-free, complete: checked by reconstruction)
def build(ls, depth):
    if len(ls) == 1 and len(ls[0][2]) == depth:
        return ('leaf', ls[0][0])
    v = abs(ls[0][2][depth]) - 1
    lo = [x for x in ls if x[2][depth] == -(v + 1)]; hi = [x for x in ls if x[2][depth] == v + 1]
    assert len(lo) + len(hi) == len(ls) and lo and hi
    return ('node', v, build(lo, depth + 1), build(hi, depth + 1))
T = build(leaves, 0)
def term(t):
    if t[0] == 'leaf': return '.leaf'
    return '(.node %d %s %s)' % (t[1], term(t[2]), term(t[3]))
def cubes(t):
    if t[0] == 'leaf': return [[]]
    return [[-(t[1] + 1)] + c for c in cubes(t[2])] + [[t[1] + 1] + c for c in cubes(t[3])]
assert cubes(T) == [l for _, _, l in leaves]
tl = term(T)
lines = []; cur = ''
for tok in tl.split(' '):
    if len(cur) + len(tok) > 100: lines.append('  ' + cur.rstrip()); cur = ''
    cur += tok + ' '
lines.append('  ' + cur.rstrip())
src = '''/-
The split tree of the non-forcing part (lane L-QA, `prover/lanes/LQA/tree_k5000.txt`, 333 leaves), and the
positions of the records of each piece in `data/qa/records.txt`.  Generated by `scripts/mk_data.py`.  No Mathlib.
Nothing here is trusted: the tree's leaves cover every assignment by a theorem about every `STree`
(`Erdos811/QA/Pieces.lean`), and wrong positions make a piece check fail.
-/
namespace Erdos811.QA

/-- A decision tree over cell variables: `node v lo hi` branches on the 0-based variable `v` (`lo`: false). -/
inductive STree where
  | leaf : STree
  | node : Nat → STree → STree → STree
deriving Inhabited

set_option maxRecDepth 4000 in
/-- The split tree of L-QA (K = 5000), leaves in the order of the piece numbers. -/
def tree : STree :=
%s

/-- The first record of piece `k`. -/
def pieceStart : Array Nat := #[%s]

/-- The number of records of piece `k`. -/
def pieceCount : Array Nat := #[%s]

end Erdos811.QA
''' % ('\n'.join(lines), ', '.join(map(str, starts)), ', '.join(map(str, counts)))
open(QA + '/Erdos811/QA/Tree.lean', 'w').write(src)

D = json.load(open(LQA + '/data/forcing.json'))
assert len(D['cubes']) == 355 and len(D['R']) == 179
cl = ['  ⟨%d, %s, %d, %d, %d⟩' % (i, 'true' if std == 'off' else 'false', lev, p, q) for i, (std, lev, p, q) in enumerate(D['cubes'])]
src = '''/-
The forcing data of lane L-QA (`prover/lanes/LQA/data/forcing.json`, md5 %s): the 355 cubes of class (a)
(index, `off` = standard literal off the diagonal, level 1 or 2, masks of the cells forced in and out) and
the 179 listed supports.  Generated by `scripts/mk_data.py`.  No Mathlib.
-/
namespace Erdos811.QA

/-- A cube of class (a): `off` is true for the cubes standard off the diagonal (L-QA `std = off`). -/
structure CubeN where
  idx : Nat
  off : Bool
  level : Nat
  pos : Nat
  neg : Nat
deriving Inhabited, Repr

/-- The 355 cubes. -/
def cubesN : List CubeN := [
%s]

/-- The 179 listed supports (masks). -/
def listedN : List Nat := [%s]

end Erdos811.QA
''' % (want['forcing.json'], ',\n'.join(cl), ', '.join(map(str, D['R'])))
open(QA + '/Erdos811/QA/FData.lean', 'w').write(src)
print(json.dumps(dict(records=n, bytes=len(out), pieces=len(leaves), md5_records=hashlib.md5(bytes(out)).hexdigest(),
                      tags=dict(collections.Counter(tag.tolist())))))
