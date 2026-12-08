#!/usr/bin/env python3
"""val_sem.py (L-QT): semantic validation of the triangle rule on REAL rainbow-free families (validation (b) and control (d)).
 For a family W (m words x N rows), row sets T1,T2,T3 and colours (g1,c1,g2,c2,g3,c3):
   m_i(x) := min over words w with w(x) = c_i of  #{y in T_j : w(y) != g_j} / |T_j|      (j = target of link i; 1->3, 3->2, 2->1)
 (b) avg m_1 + avg m_2 + avg m_3 >= 1 must hold whenever every row of T_i is covered in colour c_i (minimising word by word is the
     adversary's best choice of W_i(x), so this is the strongest form of the averaged inequality).
 (d) for a weight vector alpha: the CONSEQUENCE "some i and x in T_i have m_i(x) >= alpha_i" must hold if sum alpha <= 1;
     for sum alpha > 1 it fails on real families (such a 'rule' would be unsound).
 Families: (i) the full split family at N = 12 and random covering subfamilies of split families at N = 12, 18;
           (ii) L-QB's 116 saved RF families (not covering: only row sets all of whose rows are covered in the colour needed).
"""
import sys, json, glob, itertools, random, os, collections
import numpy as np
ARR = [p for p in itertools.permutations(range(6)) if p[0] < p[2] and p[0] < p[4]]          # 240 triangles up to rotation
TGT = {0: 2, 2: 1, 1: 0}                                                                   # index form of 1->3, 3->2, 2->1

def hexfree(W):
    """brute-force RF test (pair supports), used for the small families only."""
    m = len(W); sup = {}
    for i in range(m):
        for j in range(m):
            if i != j: sup[(i, j)] = set(zip(W[i].tolist(), W[j].tolist()))
    for i, j, l in itertools.combinations(range(m), 3):
        for (p, q, s) in itertools.permutations((i, j, l)):
            for (a, f) in sup[(p, s)]:
                if a == f: continue
                for (b, c) in sup[(p, q)]:
                    if b == c or len({a, f, b, c}) < 4: continue
                    for (d, e) in sup[(q, s)]:
                        if len({a, f, b, c, d, e}) == 6: return False
    return True

class Fam:
    def __init__(self, W):
        self.W = np.asarray(W, dtype=np.int8); self.m, self.N = self.W.shape
        self.cov = [[np.nonzero(self.W[:, x] == c)[0] for c in range(6)] for x in range(self.N)]
    def cnt(self, T, g): return (self.W[:, T] != g).sum(axis=1)
    def mins(self, Ts, arr):
        """m_i(x) for i = 0,1,2 as arrays over T_i; None if a row is not covered."""
        g = (arr[0], arr[2], arr[4]); c = (arr[1], arr[3], arr[5]); out = []
        for i in range(3):
            j = TGT[i]; cn = self.cnt(Ts[j], g[j]); v = []
            for x in Ts[i]:
                ws = self.cov[x][c[i]]
                if len(ws) == 0: return None
                v.append(cn[ws].min() / len(Ts[j]))
            out.append(np.array(v))
        return out

def test(F, Ts_list, alphas_ok, alphas_bad, stat, tag):
    for Ts in Ts_list:
        for arr in ARR:
            ms = F.mins(Ts, arr)
            if ms is None: stat[tag + ' not covered'] += 1; continue
            s = sum(float(v.mean()) for v in ms); stat[tag + ' evaluated'] += 1
            stat[tag + ' min sum'] = min(stat.get(tag + ' min sum', 9.0), s)
            if s < 1 - 1e-9: stat[tag + ' VIOLATIONS of sum >= 1'] += 1
            for al in alphas_ok:
                if not any((ms[i] >= al[i] - 1e-12).any() for i in range(3)): stat[tag + ' VIOLATIONS of the consequence, valid weights'] += 1
            for al in alphas_bad:
                stat[tag + ' wrong-weight trials'] += 1
                if not any((ms[i] >= al[i] - 1e-12).any() for i in range(3)): stat[tag + ' wrong weights (sum > 1): consequence FALSE'] += 1

def classes(F, rnd, u, v, n_sets=6):
    """row classes of (u,v) (cells), unions of two cells, and random row sets; returns a list of triples of row-index arrays."""
    cells = collections.defaultdict(list)
    for x in range(F.N): cells[(int(F.W[u, x]), int(F.W[v, x]))].append(x)
    cl = [np.array(r) for r in cells.values()]; out = []
    for _ in range(n_sets):
        out.append([cl[rnd.randrange(len(cl))] for _ in range(3)])
        t = []
        for _ in range(3):
            a, b = rnd.randrange(len(cl)), rnd.randrange(len(cl)); t.append(np.unique(np.concatenate([cl[a], cl[b]])))
        out.append(t)
        out.append([np.array(sorted(rnd.sample(range(F.N), rnd.randint(1, F.N)))) for _ in range(3)])
    return out

def split_family(N, rnd, size=None):
    """words of the split family with colour split B = {0,1,2} and a row split R (|R| = N/2): w maps R onto B-colours (balanced) and the
    rest onto the other colours, or the other way round.  size=None: all words (N = 12 only)."""
    k = N // 6; base = [c for c in range(3) for _ in range(k)]
    R = sorted(rnd.sample(range(N), N // 2)); Rc = [x for x in range(N) if x not in R]
    if size is None:
        halves = sorted(set(itertools.permutations(base)))
        ws = []
        for h in halves:
            for g in halves:
                w = [0] * N
                for x, c in zip(R, h): w[x] = c
                for x, c in zip(Rc, g): w[x] = c + 3
                ws.append(w)
                w = [0] * N
                for x, c in zip(R, h): w[x] = c + 3
                for x, c in zip(Rc, g): w[x] = c
                ws.append(w)
        return np.array(ws)
    ws = []
    while True:
        for _ in range(size):
            h = base[:]; g = base[:]; rnd.shuffle(h); rnd.shuffle(g); w = [0] * N; fl = rnd.random() < 0.5
            for x, c in zip(R, h): w[x] = c + (3 if fl else 0)
            for x, c in zip(Rc, g): w[x] = c + (0 if fl else 3)
            ws.append(w)
        W = np.array(ws)
        if all((W[:, x] == c).any() for x in range(N) for c in range(6)): return W

if __name__ == '__main__':
    rnd = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 811); stat = collections.Counter()
    alphas_ok = [(1 / 3, 1 / 3, 1 / 3), (0.5, 0.25, 0.25), (0.25, 0.5, 0.25), (0.25, 0.25, 0.5), (0.8, 0.1, 0.1), (0.1, 0.8, 0.1), (0.1, 0.1, 0.8), (1.0, 0.0, 0.0), (0.0, 0.5, 0.5)]
    alphas_bad = [(0.34, 0.34, 0.34), (0.4, 0.4, 0.4), (0.5, 0.5, 0.5), (0.7, 0.7, 0.7), (1.0, 1.0, 1.0), (0.6, 0.3, 0.3)]
    # (i) covering split families
    F = Fam(split_family(12, rnd)); assert all(len(F.cov[x][c]) for x in range(12) for c in range(6))
    for _ in range(4):
        u, v = rnd.sample(range(F.m), 2); test(F, classes(F, rnd, u, v, 4), alphas_ok, alphas_bad, stat, 'full split family N=12:')
    for N, size, reps in ((12, 40, 12), (18, 60, 8), (24, 120, 4)):
        for _ in range(reps):
            W = split_family(N, rnd, size); F = Fam(W)
            if N == 12 and len(W) <= 40: assert hexfree(W[:20])
            u, v = rnd.sample(range(F.m), 2); test(F, classes(F, rnd, u, v, 4), alphas_ok, alphas_bad, stat, 'random covering split subfamily N=%d:' % N)
    # (ii) L-QB's saved RF families
    nf = 0
    for f in sorted(glob.glob('/home/user/erdos811-workspace/prover/lanes/LQB/data/models/*.json')):
        J = json.load(open(f)); ws = J.get('words')
        if isinstance(ws, (list, tuple)) and len(ws) == 2 and isinstance(ws[1], list): ws = ws[1]
        if not ws or not isinstance(ws[0], str) or len(ws) < 3: continue
        F = Fam([[int(c) for c in w] for w in ws]); nf += 1
        cells = collections.defaultdict(list)
        for x in range(F.N): cells[(int(F.W[0, x]), int(F.W[1, x]))].append(x)
        cl = [np.array(r) for r in cells.values()]
        # all triples of single cells would be too many: sample, plus single rows (every covered row triple)
        trs = [[cl[rnd.randrange(len(cl))] for _ in range(3)] for _ in range(12)] + [[np.array([rnd.randrange(F.N)]) for _ in range(3)] for _ in range(12)]
        test(F, trs, alphas_ok, [], stat, 'L-QB families (covered classes only):')
    stat['L-QB families used'] = nf
    print(json.dumps({k: (round(v, 6) if isinstance(v, float) else v) for k, v in sorted(stat.items())}, indent=1))
