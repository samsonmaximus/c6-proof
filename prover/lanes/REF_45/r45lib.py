# r45lib.py (REF_45): own encoder for the L-QH standard instances (QPROOF sections 1-5), written from QPROOF.
# It imports no lane code.  Inputs taken from the lane: the support list (supports.bin), the kill tables
# (status / cell / row arrays) and the integer cut vectors (engine.pkl, engine4.pkl).
#
# Conventions (data layout of the stored tables; these are facts about the files, not about the encoder):
#   support = 36-bit integer, bit 6x+y <-> cell (x,y) of supp D_uv  (x = colour of u, y = colour of v)
#   3-word cut = 57 integers: y_u[6], y_v[6], y_s[6], z0, z_cell[36], w_us, w_vs
#   4-word cut = (scope index, y[6*|U|], z0, z_cell[36], w[5]); scopes SUBS, pairs PAIRS below
#   cell code = 36a+6b+c ; row code = 216a+36b+6c1+c2
# The variable numbering and the clause order follow the lane's files ONLY so that the md5 of my CNF can be
# compared with the md5 recorded by the lane; the content of every clause is derived here.
import itertools, hashlib
import numpy as np

COL = range(6)
ORD6 = list(itertools.permutations(COL))            # lexicographic
PAIRS4 = [(0, 2), (1, 2), (0, 3), (1, 3), (2, 3)]
SUBS4 = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3), (0, 1, 2, 3)]

# ---------------------------------------------------------------- split-compatible masks (20)
def sc_masks():
    """list of 20 sets of cells: B x B u Bc x Bc and its complement, B a 3-set containing colour 0"""
    out = []
    for B in itertools.combinations(COL, 3):
        if 0 not in B: continue
        same = {(x, y) for x in COL for y in COL if (x in B) == (y in B)}
        out.append(same)
        out.append({(x, y) for x in COL for y in COL} - same)
    return out
SCM = sc_masks()
SCM_INT = [sum(1 << (6 * x + y) for (x, y) in s) for s in SCM]
def is_sc(mask): return any(mask & ~m == 0 for m in SCM_INT)

# ---------------------------------------------------------------- the group of order 1440
def cellmap(p, swap):
    """image cell index of each cell under: rename all colours by p; if swap, exchange the roles of u and v"""
    g = [0] * 36
    for x in COL:
        for y in COL:
            g[6 * x + y] = (6 * p[y] + p[x]) if swap else (6 * p[x] + p[y])
    return g
def apply_int(mask, g):
    out = 0
    for i in range(36):
        if (mask >> i) & 1: out |= 1 << g[i]
    return out
_TAB = {}
def _table(g):
    """three lookup tables (12 bits each) for the bit permutation g"""
    key = tuple(g)
    t = _TAB.get(key)
    if t is None:
        vals = np.arange(4096, dtype=np.uint64); t = []
        for ch in range(3):
            o = np.zeros(4096, dtype=np.uint64)
            for b in range(12):
                o |= ((vals >> np.uint64(b)) & np.uint64(1)) << np.uint64(g[12 * ch + b])
            t.append(o)
        _TAB[key] = t
    return t
def apply_arr(arr, g):
    t = _table(g); M = np.uint64(4095)
    return t[0][(arr & M).astype(np.intp)] | t[1][((arr >> np.uint64(12)) & M).astype(np.intp)] | t[2][((arr >> np.uint64(24)) & M).astype(np.intp)]
GROUP = [cellmap(p, sw) for p in ORD6 for sw in (False, True)]
def canon_arr(arr):
    """minimum image over the 1440 group elements (own canonical form)"""
    arr = np.asarray(arr, dtype=np.uint64); best = arr.copy()
    for g in GROUP: np.minimum(best, apply_arr(arr, g), out=best)
    return best
def canon_int(mask): return min(apply_int(mask, g) for g in GROUP)

# ---------------------------------------------------------------- pointings -> standard position
def maps3(a, b, c):
    """group elements carrying the pointing (a,b;c) to the standard one: (0,1;2) if a != b, (0,0;1) if a == b"""
    out = []
    for p in ORD6:
        if a != b:
            if (p[a], p[b], p[c]) == (0, 1, 2): out.append(cellmap(p, False))
            if (p[b], p[a], p[c]) == (0, 1, 2): out.append(cellmap(p, True))   # after the swap the row has type (b,a)
        elif (p[a], p[c]) == (0, 1):
            out.append(cellmap(p, False)); out.append(cellmap(p, True))
    return out
def maps4(a, b, c1, c2):
    """pointing (a,b;{c1,c2}) -> (0,1;{2,3}) if a != b, (0,0;{1,2}) if a == b (s1, s2 may be exchanged)"""
    out = []
    for p in ORD6:
        if a != b:
            if {p[c1], p[c2]} != {2, 3}: continue
            if (p[a], p[b]) == (0, 1): out.append(cellmap(p, False))
            if (p[b], p[a]) == (0, 1): out.append(cellmap(p, True))
        elif p[a] == 0 and {p[c1], p[c2]} == {1, 2}:
            out.append(cellmap(p, False)); out.append(cellmap(p, True))
    return out
def std_images(masks, codes, words):
    """masks: uint64 array; codes: pointing codes (cell code for words=3, row code for words=4).
    Returns the minimal image over all maps to standard position (the convention of the stored tables)."""
    masks = np.asarray(masks, dtype=np.uint64); codes = np.asarray(codes); out = np.zeros(len(masks), dtype=np.uint64)
    for code in np.unique(codes):
        code = int(code); sel = np.nonzero(codes == code)[0]
        if words == 3:
            a, b, c = code // 36, (code // 6) % 6, code % 6
            assert c not in (a, b); ml = maps3(a, b, c); assert len(ml) == (12 if a != b else 48)
        else:
            a, b, c1, c2 = code // 216, (code // 36) % 6, (code // 6) % 6, code % 6
            assert c1 != c2 and c1 not in (a, b) and c2 not in (a, b); ml = maps4(a, b, c1, c2); assert len(ml) == (8 if a != b else 24)
        sub = masks[sel]
        assert ((sub >> np.uint64(6 * a + b)) & np.uint64(1)).all(), 'pointed cell not in the support'
        best = None
        for g in ml:
            im = apply_arr(sub, g); best = im if best is None else np.minimum(best, im)
        out[sel] = best
    return out

# ---------------------------------------------------------------- F_std, three words (levels S1, M1)
class Std3:
    """Standard 3-word instance for the standard type std = (a,b,c).
    Variables: S(x,y) 1..36, P(x,z) 37..72 [pair (u,s)], Q(y,z) 73..108 [pair (v,s)], m 109, G_us 110, G_vs 111,
    sel_us,n 112..131, sel_vs,n 132..151, A(x,y,z) 152..367."""
    NV = 367
    def __init__(self, std, cuts):
        self.std = tuple(std); a, b, c = self.std
        S = self.S; P = self.P; Q = self.Q; A = self.A
        base = []
        # REQ: if the cell (a,b) is in the support, the row of type (a,b) is covered in colour c by s
        base.append([-S(a, b), P(a, c)]); base.append([-S(a, b), Q(b, c)])
        # RF on the triple (u,v,s): one cell of each pair support, six distinct colours
        for (c1, c2, c3, c4, c5, c6) in ORD6:
            # cell (c1,c6) of (u,s), cell (c2,c3) of (u,v), cell (c4,c5) of (v,s)
            base.append([-P(c1, c6), -S(c2, c3), -Q(c4, c5)])
        # MIN: m -> (G_p or the pair p is sc); sel_p,n -> pair support inside mask n
        for G, sel, V in ((110, 112, P), (111, 132, Q)):
            base.append([-109, G] + [sel + n for n in range(20)])
            for n in range(20):
                for x in COL:
                    for z in COL:
                        if (x, z) not in SCM[n]: base.append([-(sel + n), -V(x, z)])
        # LINK: a present type has present pair projections
        for x in COL:
            for y in COL:
                for z in COL:
                    base += [[-A(x, y, z), S(x, y)], [-A(x, y, z), P(x, z)], [-A(x, y, z), Q(y, z)]]
        self.base = base
        self.cutcl = [self.cut_clause(cut) for cut in cuts]
        self.ncuts = len(cuts)
    @staticmethod
    def S(x, y): return 1 + 6 * x + y
    @staticmethod
    def P(x, z): return 37 + 6 * x + z
    @staticmethod
    def Q(y, z): return 73 + 6 * y + z
    @staticmethod
    def A(x, y, z): return 152 + 36 * x + 6 * y + z
    def cut_data(self, cut):
        cut = [int(v) for v in cut]
        assert len(cut) == 57
        y = (cut[0:6], cut[6:12], cut[12:18]); z0 = cut[18]; zc = cut[19:55]; w_us, w_vs = cut[55], cut[56]
        # validity conditions of the cut rule (QPROOF section 2)
        assert sum(y[0]) + sum(y[1]) + sum(y[2]) == 0
        assert z0 >= 0 and all(v >= 0 for v in zc) and w_us >= 0 and w_vs >= 0
        assert z0 + sum(zc) > 0
        return y, z0, zc, w_us, w_vs
    def g(self, cut):
        y, z0, zc, w_us, w_vs = self.cut_data(cut); out = {}
        for t in itertools.product(COL, repeat=3):
            v = y[0][t[0]] + y[1][t[1]] + y[2][t[2]]          # balance terms
            if t == self.std: v += z0                          # requirement: the standard type
            v += zc[6 * t[0] + t[1]]                           # requirement {u:x, v:y}, a cell of S
            e_uv = 1 if t[0] == t[1] else 0
            v += w_us * ((1 if t[0] == t[2] else 0) - e_uv)    # fact agr(u,s) - agr(u,v) >= 0
            v += w_vs * ((1 if t[1] == t[2] else 0) - e_uv)    # fact agr(v,s) - agr(u,v) >= 0
            out[t] = v
        return out
    def cut_clause(self, cut):
        y, z0, zc, w_us, w_vs = self.cut_data(cut); a, b, c = self.std
        guards = [-self.S(i // 6, i % 6) for i in range(36) if zc[i] > 0]
        if z0 > 0 and zc[6 * a + b] == 0: guards.append(-self.S(a, b))      # the standard type exists only if (a,b) in S
        if w_us > 0: guards.append(-110)
        if w_vs > 0: guards.append(-111)
        g = self.g(cut)
        return guards + [self.A(*t) for t in itertools.product(COL, repeat=3) if g[t] > 0]
    def clauses(self): return self.base + self.cutcl
    M_VAR = 109

# ---------------------------------------------------------------- F_std, four words (level S2, M2)
class Std4:
    """Standard 4-word instance, words 0 = u, 1 = v, 2 = s1, 3 = s2, standard type std (4 colours).
    Variables are numbered in order of first use (as in the lane's file, for the md5 comparison):
    S(x,y) = 1+6x+y, then m, then per pair of PAIRS4: G, 20 selectors, the 36 q's in order of first use, ...
    A_U(tau) only for the types that occur in a cut clause.
    NOTE: the REQ units and z0 are NOT guarded by S(std cell): every support used with this instance must contain
    the standard cell (checked by the caller)."""
    def __init__(self, std, cuts):
        self.std = tuple(std); self.ids = {}
        var = self.var; q = self.q
        for x in COL:
            for y in COL: q(0, 1, x, y)
        cl = []; self.m = var('m')
        for (i, j) in PAIRS4:
            G = var(('G', i, j)); sel = [var(('sel', i, j, n)) for n in range(20)]
            cl.append([-self.m, G] + sel)
            for n in range(20):
                for x in COL:
                    for y in COL:
                        if (x, y) not in SCM[n]: cl.append([-sel[n], -q(i, j, x, y)])
        # REQ: the pair projections of the standard type are present (pairs other than (u,v))
        for (i, j) in PAIRS4: cl.append([q(i, j, self.std[i], self.std[j])])
        # RF on the four triples i<j<l
        for i, j, l in itertools.combinations(range(4), 3):
            for (c1, c2, c3, c4, c5, c6) in ORD6:
                cl.append([-q(i, l, c1, c6), -q(i, j, c2, c3), -q(j, l, c4, c5)])
        self.nbase = len(cl); self.ncuts = len(cuts); self.cut_idx = []      # positions of the cut clauses in cl
        for cut in cuts:
            c = self.cut_clause(cut, cl); self.cut_idx.append(len(cl)); cl.append(c)
        self.cl = cl
    def var(self, key):
        if key not in self.ids: self.ids[key] = len(self.ids) + 1
        return self.ids[key]
    def q(self, i, j, x, y): return self.var(('q', i, j, x, y))
    def g(self, cut):
        ui, y, z0, zc, w = cut; U = SUBS4[ui]; n = len(U)
        y = [int(v) for v in y]; zc = [int(v) for v in zc]; w = [int(v) for v in w]; z0 = int(z0)
        assert len(y) == 6 * n and len(zc) == 36 and len(w) == 5
        assert sum(y) == 0 and z0 >= 0 and min(zc) >= 0 and min(w) >= 0 and z0 + sum(zc) > 0
        uv = (0 in U) and (1 in U)
        # cell requirements {u:x, v:y} and the agreement facts need both u and v in the scope
        assert uv or sum(zc) == 0
        for k, (i, j) in enumerate(PAIRS4): assert w[k] == 0 or (uv and i in U and j in U)
        out = {}
        for t in itertools.product(COL, repeat=n):
            col = {U[k]: t[k] for k in range(n)}
            v = sum(y[6 * k + t[k]] for k in range(n))
            if all(col[wd] == self.std[wd] for wd in U): v += z0       # the standard type restricted to U
            if uv:
                v += zc[6 * col[0] + col[1]]
                for k, (i, j) in enumerate(PAIRS4):
                    if w[k] > 0: v += w[k] * ((1 if col[i] == col[j] else 0) - (1 if col[0] == col[1] else 0))
            out[t] = v
        return U, zc, w, out
    def cut_clause(self, cut, cl):
        U, zc, w, g = self.g(cut); n = len(U); ui = cut[0]
        clause = [-self.q(0, 1, i // 6, i % 6) for i in range(36) if zc[i] > 0]
        clause += [-self.var(('G', i, j)) for k, (i, j) in enumerate(PAIRS4) if w[k] > 0]
        for t in itertools.product(COL, repeat=n):
            if g[t] > 0:
                key = ('A', ui, t)
                if key not in self.ids:
                    v = self.var(key)
                    for k1, k2 in itertools.combinations(range(n), 2): cl.append([-v, self.q(U[k1], U[k2], t[k1], t[k2])])
                clause.append(self.ids[key])
        return clause
    def clauses(self): return self.cl

# ---------------------------------------------------------------- batch CNF
def batch_cnf(fstd_clauses, nvars, mlit, images, stdcell):
    """F_std + unit(mlit) + {t_i -> 36 literals of image_i} + (t_1 v ... v t_B), text in DIMACS."""
    cl = list(fstd_clauses); cl.append([mlit]); top = nvars; big = []
    for im in images:
        im = int(im)
        assert (im >> (6 * stdcell[0] + stdcell[1])) & 1, 'standard cell not in the image'
        top += 1; big.append(top)
        for j in range(36): cl.append([-top, (1 + j) if (im >> j) & 1 else -(1 + j)])
    cl.append(big)
    txt = 'p cnf %d %d\n' % (top, len(cl)) + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cl)
    return txt, top, len(cl)
def md5(txt): return hashlib.md5(txt.encode()).hexdigest()

# ---------------------------------------------------------------- the list
def load_tables(LQH):
    import pickle
    T = {}
    T['sup'] = np.fromfile(LQH + '/supports.bin', dtype=np.uint64)
    T['status3'] = np.load(LQH + '/uni2_state/status_nfd.npy'); T['cell3'] = np.load(LQH + '/uni2_state/cell_nfd.npy')
    T['status4'] = np.load(LQH + '/uni4_state/status_r3.npy'); T['row4'] = np.load(LQH + '/uni4_state/row_r3.npy')
    T['e3'] = pickle.load(open(LQH + '/uni2_state/engine.pkl', 'rb')); T['e4'] = pickle.load(open(LQH + '/uni4_state/engine4.pkl', 'rb'))
    return T
def kills_of(T, kind, level, std):
    """indices (into supports.bin) of the kills of one table, in list order (the slices of the batch records)"""
    if kind == 3:
        cell = T['cell3'].astype(np.int64); isd = (cell // 36) == ((cell // 6) % 6)
        return np.nonzero((T['status3'] == level) & (isd == (std == 'diag')))[0]
    row = T['row4'].astype(np.int64); isd = (row // 216) == ((row // 36) % 6)
    return np.nonzero((T['status4'] == 4) & (isd == (std == 'diag')))[0]
