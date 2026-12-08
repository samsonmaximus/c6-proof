#!/usr/bin/env python3
"""rwl.py (L-QR): word-level cross-check of a tree instance (coverage nodes, depth <= 2) at a given N with a FIXED D.
Own encoder and own brute-force checker; no engine code, no L-QD code.

   python3 rwl.py cert.json k [count] [timeout] [mode=hyp|viol] [seed]     (N = 6k; D sampled by a small integer program)
   python3 rwl.py cert.json D=r0,r1,r2,r3,r4,r5 [timeout]                  (rows of D as 6-digit strings, e.g. 011111,...)

Encoding (rows x in [N], words 0 = u, 1 = v fixed from D, words >= 2 free):
  X[i,x,c] one-hot per row, exactly k rows per colour (sequential counter);
  T[i,j,a,b] >= X[i,x,a] & X[j,x,b]  (upper bound of the pair support), for pairs inside a node;
  RF: for words i<j<l inside a node and every ordering (a..f) of the colours: not(T[i,l,a,f] & T[i,j,b,c] & T[j,l,d,e]);
  rule of record for pairs inside a node other than (u,v):  G or one of the 20 sc masks;  G -> agreement >= t = agr(u,v);
  node cov(P, sigma, c) with new word w: R[n,x] -> row x has P-type sigma and w(x) = c; unconditional: OR_x R[n,x];
      conditional: (some row has P-type sigma) -> OR_x R[n,x].
  Symmetry breaking (sound: rows with the same (u,v)-type are interchangeable): word 2 is non-decreasing inside every (u,v)-block.
A model is decoded with --modelalllits=1, checked against the CNF, and the words are checked by brute force (check_words).
"""
import sys, json, itertools, subprocess, os, time, random
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

CAD = '/home/user/erdos811-workspace/solvers/cadical/build/cadical'
SCR = '/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqr'
K = range(6)


def masks20():
    out = []
    for B in itertools.combinations(K, 3):
        if 0 in B:
            out.append({(a, b) for a in K for b in K if (a in B) == (b in B)}); out.append({(a, b) for a in K for b in K if (a in B) != (b in B)})
    return out


def layout(D):
    k = sum(D[0]); assert all(sum(r) == k for r in D) and all(sum(D[a][b] for a in K) == k for b in K)
    rows = [(a, b) for a in K for b in K for _ in range(D[a][b])]
    return k, [r[0] for r in rows], [r[1] for r in rows]


def encode(J, D, symbreak=True):
    S = {tuple(s) for s in J['S']}; assert S == {(a, b) for a in K for b in K if D[a][b] > 0}, 'support of D is not S'
    for co, ka in J.get('hyps', []): assert sum(x * D[c[0]][c[1]] for c, x in co) >= ka * sum(D[0]), 'D violates a hypothesis'
    k, u, v = layout(D); N = 6 * k; t = sum(D[a][a] for a in K); nodes = J['nodes']; nw = 1 + max(max(n['words']) for n in nodes)
    vp = IDPool(); cl = []; fixed = {0: u, 1: v}
    def X(i, x, c):
        if i in fixed: return fixed[i][x] == c           # constant
        return vp.id(('X', i, x, c))
    for i in range(2, nw):
        for x in range(N):
            cl.append([X(i, x, c) for c in K])
            for c, d in itertools.combinations(K, 2): cl.append([-X(i, x, c), -X(i, x, d)])
        for c in K: cl += CardEnc.equals(lits=[X(i, x, c) for x in range(N)], bound=k, vpool=vp, encoding=EncType.seqcounter).clauses
    if symbreak and nw > 2:
        for x in range(N - 1):
            if (u[x], v[x]) == (u[x + 1], v[x + 1]):
                for c in K:
                    for d in range(c): cl.append([-X(2, x, c), -X(2, x + 1, d)])
    pairs = set(); triples = set()
    for n in nodes:
        pairs |= {p for p in itertools.combinations(n['words'], 2) if p != (0, 1)}; triples |= set(itertools.combinations(n['words'], 3))
    T = lambda i, j, a, b: vp.id(('T', i, j, a, b))
    for (i, j) in sorted(pairs):
        for x in range(N):
            for a in K:
                la = X(i, x, a)
                if la is False: continue
                for b in K:
                    lb = X(j, x, b)
                    if lb is False: continue
                    cl.append([T(i, j, a, b)] + [-l for l in (la, lb) if l is not True])
    for (i, j, l) in sorted(triples):
        for (a, b, c, d, e, f) in itertools.permutations(K):
            lits = []; sat = False
            for (p, q, cp, cq) in ((i, l, a, f), (i, j, b, c), (j, l, d, e)):
                if (p, q) == (0, 1): sat = sat or (cp, cq) not in S
                else: lits.append(-T(p, q, cp, cq))
            if not sat: cl.append(lits)
    if J['minagr']:
        M = masks20()
        for (i, j) in sorted(pairs):
            G = vp.id(('G', i, j)); sel = [vp.id(('sel', i, j, m)) for m in range(20)]; cl.append([G] + sel)
            for m in range(20):
                for a in K:
                    for b in K:
                        if (a, b) not in M[m]: cl.append([-sel[m], -T(i, j, a, b)])
            es = []
            for x in range(N):
                e = vp.id(('E', i, j, x)); es.append(e)
                for c in K:                              # e & X_i(x,c) -> X_j(x,c)
                    li, lj = X(i, x, c), X(j, x, c)
                    if li is False or lj is True: continue
                    cl.append([-e] + ([-li] if li is not True else []) + ([lj] if lj is not False else []))
            for c_ in CardEnc.atleast(lits=es, bound=t, vpool=vp, encoding=EncType.seqcounter).clauses: cl.append([-G] + c_)
    for n in nodes[1:]:
        assert len(n['parents']) == 1 and len(n['new']) == 1
        P = nodes[n['parents'][0]]; req = n['req']; sig = req[:-1]; w = n['new'][0]
        rows = [x for x in range(N) if (u[x], v[x]) == (sig[0], sig[1])]; rs = []
        for x in rows:
            r = vp.id(('R', n['id'], x)); rs.append(r); cl.append([-r, X(w, x, req[-1])])
            for y, c in zip(P['words'][2:], sig[2:]): cl.append([-r, X(y, x, c)])
        if n['trig'] is None:
            assert P['id'] == 0 or P['req'] == sig; cl.append(rs)
        else:
            assert P['parents'] == [0] and P['trig'] is None, 'depth <= 2 only'
            pres = vp.id(('pres', P['id'], tuple(sig)))
            for x in rows: cl.append([pres] + [-X(y, x, c) for y, c in zip(P['words'][2:], sig[2:])])
            cl.append([-pres] + rs)
    return cl, vp, dict(u=u, v=v, N=N, k=k, nw=nw, t=t)


def solve(J, D, tmo=300, tag='rwl', drat=False):
    t0 = time.time(); cl, vp, info = encode(J, D); cnf = '%s/%s_%d.cnf' % (SCR, tag, os.getpid()); sol = cnf + '.sol'; proof = cnf + '.drat'
    with open(cnf, 'w') as f:
        f.write('p cnf %d %d\n' % (vp.top, len(cl)))
        for c in cl: f.write(' '.join(map(str, c)) + ' 0\n')
    cmd = ['nice', '-n', '10', CAD, '-q', '--modelalllits=1', '-t', str(int(tmo)), '-w', sol, cnf] + ([proof, '--no-binary'] if drat else [])
    subprocess.run(cmd, capture_output=True, text=True)
    res = 'UNKNOWN'; words = None; rec = dict(N=info['N'], t=info['t'], vars=vp.top, clauses=len(cl))
    if os.path.exists(sol):
        L = open(sol).read().split('\n')
        if L[0].startswith('s SAT'):
            res = 'SAT'; Mo = set()
            for l in L[1:]:
                if l.startswith('v'): Mo |= {int(x) for x in l.split()[1:] if int(x) > 0}
            assert all(any((l in Mo) if l > 0 else (-l not in Mo) for l in c) for c in cl), 'decoded model does not satisfy the CNF'
            words = [info['u'], info['v']]
            for i in range(2, info['nw']):
                wd = []
                for x in range(info['N']):
                    cs = [c for c in K if vp.id(('X', i, x, c)) in Mo]; assert len(cs) == 1; wd.append(cs[0])
                words.append(wd)
        elif L[0].startswith('s UNSAT'): res = 'UNSAT'
        os.remove(sol)
    if drat and res == 'UNSAT':
        r = subprocess.run(['nice', '-n', '10', '/home/user/erdos811-workspace/solvers/drat-trim/drat-trim', cnf, proof, '-t', '1000'], capture_output=True)
        ver = [l for l in r.stdout.decode('latin1').replace('\r', '\n').split('\n') if l.startswith('s ')]; rec['drat'] = ver[0] if ver else 'no verdict'
    for f in (cnf, proof):
        if os.path.exists(f): os.remove(f)
    rec['sec'] = round(time.time() - t0, 1)
    return res, words, rec


# ------------------------------------------------------------------ brute-force check of explicit words
def hexagon(p, q, s):
    """rows (x,y,z) with p(x),p(y),q(y),q(z),s(z),s(x) six distinct colours, by direct search on rows."""
    N = len(p)
    for y in range(N):
        if p[y] == q[y]: continue
        for x in range(N):
            if len({p[x], p[y], q[y], s[x]}) < 4: continue
            for z in range(N):
                if len({p[x], p[y], q[y], q[z], s[z], s[x]}) == 6: return (x, y, z)
    return None


def check_words(J, words):
    """words: list of colour lists.  Returns a list of failures (empty = the configuration is a genuine word configuration)."""
    S = {tuple(s) for s in J['S']}; N = len(words[0]); k = N // 6; bad = []; M = masks20(); nodes = J['nodes']
    for i, w in enumerate(words):
        if len(w) != N or any(w.count(c) != k for c in K): bad.append('balance %d' % i)
    u, v = words[0], words[1]
    if {(u[x], v[x]) for x in range(N)} != S: bad.append('supp D_uv != S')
    D = [[sum(1 for x in range(N) if (u[x], v[x]) == (a, b)) for b in K] for a in K]
    for co, ka in J.get('hyps', []):
        if sum(x * D[c[0]][c[1]] for c, x in co) < ka * k: bad.append('hypothesis')
    t = sum(1 for x in range(N) if u[x] == v[x]); exists = {0: True}
    for n in nodes[1:]:
        P = nodes[n['parents'][0]]; sig = tuple(n['req'][:-1]); w = n['new'][0]
        rows = [x for x in range(N) if tuple(words[y][x] for y in P['words']) == sig]
        ex = exists[P['id']] and (n['trig'] is None or bool(rows)); exists[n['id']] = ex
        if n['trig'] is None and exists[P['id']] and not rows: bad.append('unconditional node %d: sigma absent' % n['id'])
        if ex and not any(words[w][x] == n['req'][-1] for x in rows): bad.append('requirement %d' % n['id'])
    for n in nodes:
        if not exists[n['id']]: continue
        for (i, j, l) in itertools.combinations(n['words'], 3):
            h = hexagon(words[i], words[j], words[l])
            if h: bad.append('hexagon %s rows %s' % ((i, j, l), h))
        for (i, j) in itertools.combinations(n['words'], 2):
            if (i, j) == (0, 1): continue
            sup = {(words[i][x], words[j][x]) for x in range(N)}; agr = sum(1 for x in range(N) if words[i][x] == words[j][x])
            if not (any(sup <= m for m in M) or agr >= t): bad.append('rule %s' % ((i, j),))
    return bad, exists


# ------------------------------------------------------------------ sampling D
def sample_D(J, k, rng, viol=False, tries=6):
    """integer D with support exactly S, all lines = k, satisfying (viol=False) or violating at least one (viol=True) hypothesis."""
    from scipy.optimize import milp, LinearConstraint, Bounds
    import numpy as np
    S = [tuple(s) for s in J['S']]; n = len(S); hyps = J.get('hyps', [])
    A = np.zeros((12, n))
    for i, (a, b) in enumerate(S): A[a, i] = 1; A[6 + b, i] = 1
    H = np.zeros((len(hyps), n))
    for h, (co, ka) in enumerate(hyps):
        assert ka == 0
        for c, x in co: H[h, S.index(tuple(c))] = x
    for _ in range(tries):
        cons = [LinearConstraint(A, k, k)]
        if not viol and len(hyps): cons.append(LinearConstraint(H, 0, np.inf))
        if viol:
            h = rng.randrange(len(hyps)); cons.append(LinearConstraint(H[h:h + 1], -np.inf, -1))
        r = milp(c=np.array([rng.random() - 0.5 for _ in range(n)]), constraints=cons, integrality=np.ones(n), bounds=Bounds(1, k))
        if r.status != 0: continue
        D = [[0] * 6 for _ in K]
        for i, (a, b) in enumerate(S): D[a][b] = int(round(r.x[i]))
        return D
    return None


if __name__ == '__main__':
    J = __import__('rcert').load(sys.argv[1]); a = sys.argv[2]
    if a.startswith('D='):
        D = json.loads(a[2:]) if a[2] == '[' else [[int(ch) for ch in r] for r in a[2:].split(',')]; tmo = int(sys.argv[3]) if len(sys.argv) > 3 else 300; Ds = [D]
    else:
        k = int(a); count = int(sys.argv[3]) if len(sys.argv) > 3 else 3; tmo = int(sys.argv[4]) if len(sys.argv) > 4 else 300
        mode = sys.argv[5] if len(sys.argv) > 5 else 'hyp'; rng = random.Random(int(sys.argv[6]) if len(sys.argv) > 6 else 1); Ds = []; seen = set()
        for _ in range(count * 4):
            D = sample_D(J, k, rng, viol=(mode == 'viol'))
            if D and str(D) not in seen: seen.add(str(D)); Ds.append(D)
            if len(Ds) == count: break
    for D in Ds:
        J2 = J if all(sum(x * D[c[0]][c[1]] for c, x in co) >= 0 for co, ka in J.get('hyps', [])) else dict(J, hyps=[])
        res, words, rec = solve(J2, D, tmo)
        rec.update(cert=os.path.basename(sys.argv[1]), D=[','.join(map(str, r)) for r in D], hyps_hold=(J2 is J), result=res)
        if res == 'SAT':
            bad, exists = check_words(J2, words); rec['bruteforce'] = 'OK' if not bad else bad[:5]; rec['existing_nodes'] = sum(exists.values())
            rec['words'] = [''.join(map(str, w)) for w in words]
        print(json.dumps(rec), flush=True); open(SCR + '/rwl.jsonl', 'a').write(json.dumps(rec) + '\n')
