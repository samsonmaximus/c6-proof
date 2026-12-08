# r45_sem.py (REF_45): semantic test of the cut pools of record on real words, exact integer arithmetic.
# For random tuples of balanced N-words (u,v,s) or (u,v,s1,s2), moved to standard position through a row whose type is
# a legal pointing, the TRUE assignment (exact pair supports, present types, G = [agr >= agr(u,v)], sel = [support in
# mask], m = [rule holds for the pairs of the tuple]) must satisfy every clause of F_std other than the RF clauses
# (random words are not rainbow-free; RF clauses are checked separately against a brute-force hexagon search).
# Words: u, v realise a support of the list (sum of permutation matrices) or are random; s is random or a perturbed copy.
import sys, random, itertools, json, time, collections
import numpy as np
import r45lib as L
ROOT = '/home/user/erdos811-workspace'; LQH = ROOT + '/prover/lanes/LQH'; HERE = ROOT + '/prover/lanes/REF_45'
T = L.load_tables(LQH); import pickle as _pk; T['e3'] = _pk.load(open(LQH + '/qa_state/state_af.pkl', 'rb'))['engine']; random.seed(4546); NTRY = int(sys.argv[1]) if len(sys.argv) > 1 else 1500
sup = T['sup']
def words_for(S, mult):
    """u, v with supp D_uv = S: union of permutations inside S covering S, each taken 1..mult times"""
    perms = [p for p in L.ORD6 if all((S >> (6 * a + p[a])) & 1 for a in range(6))]
    random.shuffle(perms); cov = 0; use = []
    for p in perms:
        pm = sum(1 << (6 * a + p[a]) for a in range(6))
        if pm & ~cov: use.append(p); cov |= pm
    assert cov == S
    use = [p for p in use for _ in range(random.randint(1, mult))]
    u = [a for p in use for a in range(6)]; v = [p[a] for p in use for a in range(6)]
    return u, v
def rand_word(N):
    w = [c for c in range(6) for _ in range(N // 6)]; random.shuffle(w); return w
def perturbed(w, nsw):
    w = list(w)
    for _ in range(nsw):
        i, j = random.randrange(len(w)), random.randrange(len(w)); w[i], w[j] = w[j], w[i]
    return w
def supp(p, q): return {(p[r], q[r]) for r in range(len(p))}
def maskof(cells): return sum(1 << (6 * x + y) for (x, y) in cells)
agr = lambda p, q: sum(1 for r in range(len(p)) if p[r] == q[r])
def check(words, F, kind):
    """words already in standard position.  Returns number of violated non-RF clauses and bookkeeping."""
    nw = len(words); N = len(words[0]); val = {}
    pairs = list(itertools.combinations(range(nw), 2))
    SUP = {p: supp(words[p[0]], words[p[1]]) for p in pairs}; t = agr(words[0], words[1])
    rule = all(L.is_sc(maskof(SUP[p])) or agr(words[p[0]], words[p[1]]) >= t for p in pairs if p != (0, 1))
    if kind == 3:
        for x in range(6):
            for y in range(6):
                val[F.S(x, y)] = (x, y) in SUP[(0, 1)]; val[F.P(x, y)] = (x, y) in SUP[(0, 2)]; val[F.Q(x, y)] = (x, y) in SUP[(1, 2)]
        val[109] = rule
        for G, sel, p in ((110, 112, (0, 2)), (111, 132, (1, 2))):
            val[G] = agr(words[p[0]], words[p[1]]) >= t
            for n in range(20): val[sel + n] = SUP[p] <= L.SCM[n]
        types = {tuple(w[r] for w in words) for r in range(N)}
        for tt in itertools.product(range(6), repeat=3): val[F.A(*tt)] = tt in types
        clauses = F.clauses(); rfset = set(range(2, 722))
    else:
        for key, v in F.ids.items():
            if key == 'm': val[v] = rule
            elif key[0] == 'q': val[v] = (key[3], key[4]) in SUP[(key[1], key[2])]
            elif key[0] == 'G': val[v] = agr(words[key[1]], words[key[2]]) >= t
            elif key[0] == 'sel': val[v] = SUP[(key[1], key[2])] <= L.SCM[key[3]]
            elif key[0] == 'A':
                U = L.SUBS4[key[1]]; val[v] = any(tuple(words[w][r] for w in U) == key[2] for r in range(N))
        clauses = F.clauses(); rfset = set(range(F.nbase - 4 * 720, F.nbase))
    bad = 0; active = 0
    cutset = set(range(len(F.base), len(clauses))) if kind == 3 else set(F.cut_idx)
    for k, c in enumerate(clauses):
        if k in rfset: continue
        guards_true = all(val[-l] for l in c if l < 0)
        if k in cutset and guards_true: active += 1
        if not any((val[l] if l > 0 else not val[-l]) for l in c): bad += 1
    # RF clauses against brute force
    rfviol = any(not any((val[l] if l > 0 else not val[-l]) for l in clauses[k]) for k in rfset)
    hexa = False
    for i, j, l in itertools.combinations(range(nw), 3):
        A = SUP[(i, j)]; B = SUP[(i, l)]; Cq = SUP[(j, l)]
        for (b, c) in A:
            for (a, f) in B:
                for (d, e) in Cq:
                    if len({a, b, c, d, e, f}) == 6: hexa = True
    return bad, active, rule, rfviol == hexa
stats = collections.Counter(); t0 = time.time(); out = {}
for kind in (3,):
    Fs = {}
    for std in ('off', 'diag'):
        Fs[std] = L.Std3((0, 1, 2) if std == 'off' else (0, 0, 1), T['e3']['cuts_' + std]) if kind == 3 else L.Std4((0, 1, 2, 3) if std == 'off' else (0, 0, 1, 2), T['e4']['cuts_' + std])
    for it in range(NTRY):
        mode = it % 3
        if mode < 2:
            S = int(sup[random.randrange(len(sup))]); u, v = words_for(S, 1 if mode == 0 else 3)
        else:
            N = 6 * random.randint(2, 8); u = rand_word(N); v = rand_word(N)
        N = len(u); others = []
        for _ in range(kind - 2):
            r = random.random()
            others.append(rand_word(N) if r < 0.4 else perturbed(u if r < 0.7 else v, random.randint(1, max(2, N // 3))))
        words = [u, v] + others
        rows = [r for r in range(N) if all(w[r] not in (u[r], v[r]) for w in others) and len({w[r] for w in others}) == len(others)]
        if not rows: stats['%d no row' % kind] += 1; continue
        r = random.choice(rows); a, b = u[r], v[r]
        if kind == 3: ml = L.maps3(a, b, others[0][r])
        else: ml = L.maps4(a, b, others[0][r], others[1][r])
        g = random.choice(ml)          # ANY map to standard position must give a true configuration
        # decode the cell map g into (p, swap): g[6x+y] = 6p[x]+p[y] or 6p[y]+p[x]
        sw = None
        for p in L.ORD6:
            for s_ in (False, True):
                if L.cellmap(p, s_) == g: sw = (p, s_)
        p, s_ = sw
        W = [[p[c] for c in w] for w in words]
        if s_: W[0], W[1] = W[1], W[0]
        std = 'diag' if a == b else 'off'
        if kind == 4 and W[2][r] != Fs[std].std[2]: W[2], W[3] = W[3], W[2]      # exchange s1, s2 if needed
        assert tuple(w[r] for w in W) == Fs[std].std
        bad, active, rule, rfok = check(W, Fs[std], kind)
        stats['%d-word %s configs' % (kind, std)] += 1; stats['%d-word %s active cut clauses' % (kind, std)] += active
        stats['%d-word %s rule holds' % (kind, std)] += int(rule)
        stats['%d-word VIOLATED clauses' % kind] += bad; stats['%d-word RF mismatch' % kind] += int(not rfok)
        if bad: print('VIOLATION', kind, std, W, flush=True)
    print(kind, round(time.time() - t0, 1), dict(stats), flush=True)
json.dump(dict(stats), open(HERE + '/sem_cube.json', 'w'), indent=1)
