#!/usr/bin/env python3
"""cutval.py (L-QC): semantic tests of the cut clauses on REAL words (validation (ii)) and negative controls.
Uses the verifier's derivation of the clauses (cqverify.image / cut_clause), not the engine.

  python3 cutval.py CERT.json [--families] [--random=K] [--lqdwords] [--rgwords] [--seed=N] [--maxcl=M]

A configuration is: balanced words u, v and, for some of the 150 labels (a,b,c), a balanced word w_abc with w_abc(x) = c on a
row x with (u(x), v(x)) = (a,b).  Truth values:  s(a,b) = [some row has (u,v) = (a,b)],  A_w(x,y,z) = [some row has
(u,v,w) = (x,y,z)],  G(w,0) = [agr(u,w) >= agr(u,v)],  G(w,1) = [agr(v,w) >= agr(u,v)].
The cut rule is a counting statement about ANY balanced words, so every cut clause all of whose nodes have a word must be TRUE.
(Clauses that use a label whose base cell is present but for which no word was found are skipped and counted.)
  --families : u, v from the 116 real RF families of LQB/data/models (several pairs per family), w_abc = family words
  --random=K : K random configurations (random and near-u / near-v words, N = 12..48).  For a certificate of design RG (round 2)
               the five words of every diagonal cell are forced on ONE row, and the join variables B, G12 get their truth values;
               for design RGL the conditional word of every triggered key (CPROOF 10) is built too (--nocond: NEGATIVE CONTROL,
               the conditional word avoids the colour c3 on every row with u = v = g, so its requirement is violated)
  --lqdwords : the explicit depth-1 realisations LQD/words/classb_*_L1_*.json and this lane's words/c_*_L1_*.json; there the WHOLE universal CNF (base clauses and
               all cut clauses) must be satisfied by the configuration (the support is FEASIBLE at depth 1: no false kill)
Negative controls (printed for every source): the same clauses with (a) the negative s-literals removed, (b) the guard literals
-G removed, (c) the positive s-literals removed, are evaluated too; the number of FALSE clauses is reported.  A sound guard
is one whose removal produces false clauses on some real configuration.
"""
import sys, json, glob, random, itertools, os
import numpy as np
import cqverify as V

WCELLS = np.array([6 * a + b for a, b, c in V.WLIST])

def load_clauses(J, maxcl=None, seed=0):
    idx = list(range(len(J['clauses'])))
    if maxcl and len(idx) > maxcl: idx = sorted(random.Random(seed).sample(idx, maxcl))
    return [V.cut_clause(V.image(J['cuts'][J['clauses'][i][0]], J['clauses'][i][1], J['clauses'][i][2])) for i in idx]

def kinds(cls):
    """per literal: 0 = A (positive), 1 = +s, 2 = -s, 3 = -G; and the label index of each clause's nodes."""
    flat = np.concatenate([np.array(c, dtype=np.int64) for c in cls]); off = np.cumsum([0] + [len(c) for c in cls])[:-1]
    av = np.abs(flat); kind = np.where(av <= 36, np.where(flat > 0, 1, 2), 0); lab = av <= V.NVARS
    CB = V.NVARS2 + 1; DB = CB + 330 * len(V.CLIST); clab = (av >= CB) & (av < DB); cjoin = av >= DB; join = (av > V.NVARS) & (av < CB)
    rel = np.where(clab, (av - CB) % 330, (av - 37) % 330); isG = (av > 36) & (lab | clab) & ((rel == 72) | (rel == 73))
    jrel = np.where(cjoin, (av - DB) % 1353, (av - V.NVARS - 1) % 1353); isG |= (join | cjoin) & (jrel == 36)   # join variables: G12 or B
    kind = np.where(isG, 3, kind)
    kind = np.where((flat < 0) & (av > 36) & ~isG, 4, kind)                 # negative A literal: trigger of a conditional word (design RGL)
    assert np.all((av <= 36) | isG | ((lab | clab) & (rel >= 114)) | ((join | cjoin) & (jrel >= 57))) and np.all((flat > 0) | (kind >= 2))
    wid = np.where((av > 36) & lab, (av - 37) // 330, -1)
    return flat, off, kind, wid

def assignment(u, v, W, rg=False, rgl=False):
    """truth vector (index = variable number) for words u, v and W = {(a,b,c): word} (design RGL: also {('c',a,c,g,c3): word});
    unknown words: everything false."""
    N = len(u); t = sum(a == b for a, b in zip(u, v)); val = np.zeros((V.NVARS3 if rgl else (V.NVARS2 if rg else V.NVARS)) + 1, dtype=bool)
    for a, b in set(zip(u, v)): val[V.v_s(a, b)] = True
    masks = V.sc_masks()
    for w, word in W.items():
        for x, y, z in set(zip(u, v, word)): val[V.v_A(w, x, y, z)] = True
        for side, o in ((0, u), (1, v)):
            sup = set(zip(o, word))
            for x, z in sup: val[V.v_P(w, x, z) if side == 0 else V.v_R(w, x, z)] = True
            val[V.v_G(w, side)] = sum(p == q for p, q in zip(o, word)) >= t
            for k, M in enumerate(masks): val[V.v_sel(w, side, k)] = sup <= M
    if rg:                                        # join nodes: both words must be present (they are chosen on one row by cover_words)
        for j in V.JLIST:
            a, c1, c2 = j
            if (a, a, c1) not in W or (a, a, c2) not in W: continue
            w1, w2 = W[(a, a, c1)], W[(a, a, c2)]
            for x, y, z1, z2 in set(zip(u, v, w1, w2)): val[V.v_B(j, x, y, z1, z2)] = True
            sup = set(zip(w1, w2))
            for z1, z2 in sup: val[V.v_Q12(j, z1, z2)] = True
            val[V.v_G12(j)] = sum(p == q for p, q in zip(w1, w2)) >= t
            for k, M in enumerate(masks): val[V.v_sel12(j, k)] = sup <= M
    if rgl:                                       # conditional join nodes (u, v, p, q) of the keys that have a word
        for key in V.CLIST:
            if key not in W: continue
            w1, w2 = W[(key[1], key[1], key[2])], W[key]
            for x, y, z1, z2 in set(zip(u, v, w1, w2)): val[V.v_B(key, x, y, z1, z2)] = True
            sup = set(zip(w1, w2))
            for z1, z2 in sup: val[V.v_Q12(key, z1, z2)] = True
            val[V.v_G12(key)] = sum(p == q for p, q in zip(w1, w2)) >= t
            for k, M in enumerate(masks): val[V.v_sel12(key, k)] = sup <= M
    return val

def evaluate(val, flat, off, kind, wid, have):
    """returns (#clauses evaluated, #false, #false without -s, #false without -G, #false without +s, #skipped)."""
    lit = val[np.abs(flat)] == (flat > 0)
    missing = (wid >= 0) & ~have[np.maximum(wid, 0)] & val[1 + WCELLS[np.maximum(wid, 0)]]      # a label whose base cell is present but which has no word
    skip = np.logical_or.reduceat(missing, off)
    out = []
    for drop in (None, 2, 3, 1, 4):
        l = lit if drop is None else (lit & (kind != drop))
        out.append(int((~np.logical_or.reduceat(l, off) & ~skip).sum()))
    return int((~skip).sum()), out[0], out[1], out[2], out[3], int(skip.sum()), out[4]

def balanced(N, rnd):
    w = [c for c in range(6) for _ in range(N // 6)]; rnd.shuffle(w); return w

def near(base, rnd, k):
    """a balanced word obtained from `base` by k random transpositions of rows."""
    w = list(base)
    for _ in range(k):
        i, j = rnd.randrange(len(w)), rnd.randrange(len(w)); w[i], w[j] = w[j], w[i]
    return w

def force(w, x, c, rnd):
    """make w(x) = c by exchanging two rows (keeps the word balanced)."""
    if w[x] != c:
        j = rnd.choice([i for i in range(len(w)) if w[i] == c]); w[x], w[j] = w[j], w[x]
    return w

def cover_words(u, v, rnd, pool=None, onerow=False, cond=None):
    W = {}; N = len(u); fixed = {}
    for (a, b, c) in V.WLIST:
        rows = [x for x in range(N) if u[x] == a and v[x] == b]
        if not rows: continue
        if onerow and a == b:                     # design RG: the five words of a diagonal cell cover ONE row
            rows = [fixed.setdefault(a, rnd.choice(rows))]
        if pool is not None:
            cand = [w for w in pool if any(w[x] == c for x in rows)]
            if cand: W[(a, b, c)] = rnd.choice(cand)
        else:
            x = rnd.choice(rows); r = rnd.random()
            w = balanced(N, rnd) if r < 0.3 else near(u if r < 0.65 else v, rnd, rnd.choice([1, 2, 3, 5, 8]))
            W[(a, b, c)] = force(w, x, c, rnd)
    if cond:                                      # design RGL: a word for every TRIGGERED key (a row with u = v = p = g exists)
        for key in V.CLIST:
            _, a, c, g, c3 = key; p = W.get((a, a, c))
            if p is None: continue
            rows = [x for x in range(N) if u[x] == g and v[x] == g and p[x] == g]
            if not rows: continue
            r = rnd.random(); w = balanced(N, rnd) if r < 0.3 else near(u if r < 0.55 else (v if r < 0.8 else p), rnd, rnd.choice([1, 2, 3, 5, 8]))
            if cond == 'nocover':                 # NEGATIVE CONTROL: q avoids the colour c3 on every row with u = v = g (requirement violated)
                gg = [x for x in range(N) if u[x] == g and v[x] == g]; other = [x for x in range(N) if not (u[x] == g and v[x] == g)]
                for x in gg:
                    if w[x] == c3:
                        ys = [y for y in other if w[y] != c3]
                        if ys: y = rnd.choice(ys); w[x], w[y] = w[y], w[x]
                W[key] = w
            else: W[key] = force(w, rnd.choice(rows), c3, rnd)
    return W

def main():
    args = [a for a in sys.argv[1:] if not a.startswith('--')]; opts = {a.split('=')[0]: (a.split('=')[1] if '=' in a else '1') for a in sys.argv[1:] if a.startswith('--')}
    rnd = random.Random(int(opts.get('--seed', 1))); J = json.load(open(args[0])); rgl = J.get('design') in ('RGL', 'S', 'SP'); rg = J.get('design') == 'RG' or rgl
    if rgl: V.set_keys(J['design'])
    cls = load_clauses(J, int(opts['--maxcl']) if '--maxcl' in opts else None); flat, off, kind, wid = kinds(cls)
    print(json.dumps(dict(cert=os.path.basename(args[0]), clauses_tested=len(cls), of=len(J['clauses']))), flush=True)
    def run(name, configs):
        tot = np.zeros(7, dtype=np.int64); n = 0; nc = 0
        for u, v, W in configs:
            have = np.zeros(150, dtype=bool)
            for w in W:
                if w in V.WNUM: have[V.WNUM[w]] = True
                else: nc += 1
            tot += np.array(evaluate(assignment(u, v, W, rg, rgl), flat, off, kind, wid, have)); n += 1
        print(json.dumps(dict(source=name, configurations=n, clause_evaluations=int(tot[0]), FALSE=int(tot[1]), control_false_without_neg_s=int(tot[2]), control_false_without_guard_G=int(tot[3]),
                              control_false_without_pos_s=int(tot[4]), skipped_missing_word=int(tot[5]), **(dict(conditional_words=nc, control_false_without_trigger=int(tot[6])) if rgl else {}))), flush=True)
    if '--families' in opts:
        def gen():
            for f in sorted(glob.glob('/home/user/erdos811-workspace/prover/lanes/LQB/data/models/*.json')):
                Jf = json.load(open(f)); ws = Jf.get('words')
                if isinstance(ws, (list, tuple)) and len(ws) == 2 and isinstance(ws[1], list): ws = ws[1]
                if not ws or not isinstance(ws[0], str): continue
                words = [[int(c) for c in w] for w in ws]; prof = {tuple(w.count(c) for c in range(6)) for w in words}
                if len(prof) != 1: continue
                kap = prof.pop()
                if len(set(kap)) > 1:      # unbalanced world: pad with pinned rows (padding lemma)
                    K = max(kap); pad = [c for c in range(6) for _ in range(K - kap[c])]; words = [w + pad for w in words]
                for _ in range(int(opts.get('--pairs', 4))):
                    u, v = rnd.sample(words, 2); yield u, v, cover_words(u, v, rnd, pool=words)
        run('real families (LQB/data/models), words of the family', gen())
    if '--random' in opts:
        def gen():
            for _ in range(int(opts['--random'])):
                N = rnd.choice([12, 18, 24, 30, 36, 48]); u = balanced(N, rnd); r = rnd.random()
                v = balanced(N, rnd) if r < 0.25 else near(u, rnd, rnd.choice([2, 3, 4, 6, 9, 14]))
                yield u, v, cover_words(u, v, rnd, onerow=rg and '--norow' not in opts, cond=(('nocover' if '--nocond' in opts else 'cover') if rgl else None))      # --norow: negative control for design RG
        run('random balanced words' + ((' (design RG: the words of a diagonal cell are forced on one row)' if '--norow' not in opts else ' (design RG, NEGATIVE CONTROL: the words of a diagonal cell are on independent rows; false clauses are expected)') if rg else '')
            + ((' (design RGL: conditional words cover a row of type (g,g,g))' if '--nocond' not in opts else ' (design RGL, NEGATIVE CONTROL: conditional words do not cover; false clauses are expected)') if rgl else ''), gen())
    if '--lqdwords' in opts:
        base = V.base_cnf(); bflat = np.concatenate([np.array(c, dtype=np.int64) for c in base]); boff = np.cumsum([0] + [len(c) for c in base])[:-1]
        for f in sorted(glob.glob('/home/user/erdos811-workspace/prover/lanes/LQD/words/classb_*_L1_*.json')) + sorted(glob.glob(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'words', 'c_*_L1_*.json'))):
            Jw = json.load(open(f)); W = {}
            if 'nodes' in Jw:        # L-QD format
                words = {int(k): [int(c) for c in s] for k, s in Jw['words'].items()}; u, v = words[0], words[1]
                for nd in Jw['nodes'][1:]:
                    a, b, c = nd['req']; W[(a, b, c)] = words[nd['new'][0]]
            else:                    # this lane's format (realise_c.py): label 'abc' -> word
                u = [int(c) for c in Jw['u']]; v = [int(c) for c in Jw['v']]
                for k, s in Jw['words'].items(): W[tuple(int(c) for c in k)] = [int(c) for c in s]
            S = set(zip(u, v)); assert all(((a, b) in S) == ((a, b, c) in W) for (a, b, c) in V.WLIST), 'not a complete depth-1 design'
            val = assignment(u, v, W); have = np.zeros(150, dtype=bool)
            for w in W: have[V.WNUM[w]] = True
            bfalse = int((~np.logical_or.reduceat(val[np.abs(bflat)] == (bflat > 0), boff)).sum())
            ev = evaluate(val, flat, off, kind, wid, have)
            print(json.dumps(dict(source=os.path.basename(f), N=len(u), words=len(W), base_clauses=len(base), base_FALSE=bfalse, cut_clauses_evaluated=ev[0], cut_FALSE=ev[1], control_false_without_neg_s=ev[2],
                                  control_false_without_guard_G=ev[3], control_false_without_pos_s=ev[4], skipped=ev[5])), flush=True)
    if '--rgwords' in opts:                       # explicit words that satisfy everything design RG uses (realise_rg.py / rg7probe.py):
        assert rg and not rgl                     # the WHOLE universal RG CNF (base, join clauses, all cut clauses) must be true on them
        base = V.base_cnf() + V.join_cnf(); bflat = np.concatenate([np.array(c, dtype=np.int64) for c in base]); boff = np.cumsum([0] + [len(c) for c in base])[:-1]
        for f in sorted(glob.glob(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'words', 'c_*_RG*_N*.json'))):
            Jw = json.load(open(f)); u = [int(c) for c in Jw['u']]; v = [int(c) for c in Jw['v']]; W = {tuple(int(c) for c in k): [int(c) for c in x] for k, x in Jw['words'].items()}
            S = set(zip(u, v)); assert all(((a, b) in S) == ((a, b, c) in W) for (a, b, c) in V.WLIST), 'not a complete design'
            val = assignment(u, v, W, True); have = np.zeros(150, dtype=bool)
            for w in W: have[V.WNUM[w]] = True
            bfalse = int((~np.logical_or.reduceat(val[np.abs(bflat)] == (bflat > 0), boff)).sum()); ev = evaluate(val, flat, off, kind, wid, have)
            print(json.dumps(dict(source=os.path.basename(f), N=len(u), words=len(W), base_and_join_clauses=len(base), base_FALSE=bfalse, cut_clauses_evaluated=ev[0], cut_FALSE=ev[1], control_false_without_neg_s=ev[2],
                                  control_false_without_guard_G=ev[3], control_false_without_pos_s=ev[4], skipped=ev[5])), flush=True)

if __name__ == '__main__':
    main()
