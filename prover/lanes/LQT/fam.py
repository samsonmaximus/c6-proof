#!/usr/bin/env python3
"""fam.py (L-QT, round 3): WORD-LEVEL search for a whole family {u, v, w_1..w_m} on the 4-leaf star with centre (or any pair table D),
through the perfect-matching form of the hexagon condition (LEAD_PM/NOTE4.md section 1; tested by pm_fact.py).  Own encoder.

Fixed:  u = 0^k 1^k .. 5^k,  v laid out from the integer table D (rows of class (a,b) = rows with u = a, v = b, consecutive).
Unknown: m balanced words w_1..w_m (variables X[j][x][c], one-hot per row, exactly k rows per colour).
RF:     for rows x < y and an edge e = {a,b} of K6:  G(x,y,e) is TRUE (constant) if u or v has {w(x),w(y)} = e, else a variable with
        X[j][x][a] & X[j][y][b] -> G  and  X[j][x][b] & X[j][y][a] -> G  for every j.   For every row triple x < y < z, every perfect
        matching M of K6 and every bijection (e1,e2,e3) of M onto the three pairs:  not(G(x,y,e1) & G(y,z,e2) & G(x,z,e3)).
        (G is only implied, never forced false, so a model's G may be larger than the true graph; that only strengthens the constraint
        on the model's G, and the true graph satisfies all clauses whenever the model's G does: SAT models are rainbow-free families.
        Conversely a rainbow-free family satisfies the CNF with G := the true graph.)
COVER:  mode 'full': every row, every colour is taken by some word of the family.
        mode 'req':  a list of requirements (class (a,b), colour c); requirement number i is met by the word w_{i+1}: w_{i+1} has colour c
        on at least one row of the class.  (Different requirement words may coincide as words; m = number of requirements.)
        A requirement (class, colour, r) names the r-th row of the class instead ("row-level"); with all rows and all colours not taken
        by u, v this is exactly full covering with one word per (row, colour), i.e. no bound on the number of words.
RULE:   variant 'R': every pair of words other than (u,v) is split-compatible or agrees on at least agr(u,v) rows.   variant 'F': no rule.
SYMMETRY BREAKING (all implied by "the lexicographically smallest matrix under row permutations inside classes [and word permutations]"):
        rows:  inside every class w_1 is non-decreasing; where w_1 is constant on two consecutive rows, w_2 is non-decreasing   (always;
               in mode 'req' the roles of the words are invariant under row permutations inside a class);
        words: mode 'full' only:  w_1 <= w_2 <= ... <= w_m lexicographically on the first LEX rows.
"""
import sys, os, json, itertools, subprocess, time, hashlib, shutil
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
CAD = '/home/user/erdos811-workspace/solvers/cadical/build/cadical'; DRAT = '/home/user/erdos811-workspace/solvers/drat-trim/drat-trim'
SCR = '/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqt/fam'
EDGES = [(a, b) for a in range(6) for b in range(a + 1, 6)]; EID = {e: i for i, e in enumerate(EDGES)}
def _pms():
    out = []
    def rec(rem, cur):
        if not rem: out.append(tuple(cur)); return
        a = rem[0]
        for b in rem[1:]: rec([c for c in rem if c not in (a, b)], cur + [(a, b)])
    rec(list(range(6)), []); return out
PMS = _pms(); assert len(PMS) == 15
HEX = [(EID[e1], EID[e2], EID[e3]) for M in PMS for e1, e2, e3 in itertools.permutations(M)]; assert len(HEX) == 90
MASKS = []
for B in itertools.combinations(range(6), 3):
    if 0 in B: MASKS += [{(a, b) for a in range(6) for b in range(6) if (a in B) == (b in B)}, {(a, b) for a in range(6) for b in range(6) if (a in B) != (b in B)}]

def star(c, leaves):
    lam = c + sum(leaves); D = [[0] * 6 for _ in range(6)]; D[0][0] = c; D[5][5] = lam
    for l, n in enumerate(leaves, 1): D[0][l] = D[l][0] = n; D[l][l] = lam - n
    return D
def layout(D):
    k = sum(D[0]); assert all(sum(r) == k for r in D) and all(sum(D[a][b] for a in range(6)) == k for b in range(6))
    u = [a for a in range(6) for _ in range(k)]; v = [b for a in range(6) for b in range(6) for _ in range(D[a][b])]; return u, v, k

class Enc:
    def __init__(s, D, m, variant='F', cover='full', reqs=None, lex=None, rowsym=True, wordsym=None, tri=None):
        s.D = D; s.u, s.v, s.k = layout(D); s.N = N = 6 * s.k; s.m = m; s.variant = variant; s.cover = cover; s.reqs = reqs or []
        s.t = sum(D[a][a] for a in range(6)); s.cl = []; s.hexn = 0
        pairs = [(x, y) for x in range(N) for y in range(x + 1, N)]; s.pid = {p: i for i, p in enumerate(pairs)}
        # G variables first (ids 1..), constants = 0
        s.G = []; nv = 0
        for (x, y) in pairs:
            row = []
            for (a, b) in EDGES:
                if {s.u[x], s.u[y]} == {a, b} or {s.v[x], s.v[y]} == {a, b}: row.append(0)
                else: nv += 1; row.append(nv)
            s.G.append(row)
        s.nG = nv; s.X0 = nv; s.vp = IDPool(start_from=nv + m * N * 6 + 1)
        s.rowsym = rowsym
        s.tri = tri    # None = all row triples; else an iterable of triples (for a relaxed instance)
    def X(s, j, x, c): return s.X0 + (j * s.N + x) * 6 + c + 1
    def body(s):
        N, m, cl = s.N, s.m, s.cl; u, v, k = s.u, s.v, s.k
        for j in range(m):
            for x in range(N):
                cl.append([s.X(j, x, c) for c in range(6)])
                for c, d in itertools.combinations(range(6), 2): cl.append([-s.X(j, x, c), -s.X(j, x, d)])
            if not getattr(s, 'balance', True): continue          # test option: role words NOT required to be balanced
            for c in range(6): cl.extend(CardEnc.equals(lits=[s.X(j, x, c) for x in range(N)], bound=k, vpool=s.vp, encoding=EncType.seqcounter).clauses)
        for (x, y), i in s.pid.items():
            g = s.G[i]
            for e, (a, b) in enumerate(EDGES):
                if not g[e]: continue
                for j in range(m): cl.append([-s.X(j, x, a), -s.X(j, y, b), g[e]]); cl.append([-s.X(j, x, b), -s.X(j, y, a), g[e]])
        if s.cover == 'full':
            for x in range(N):
                for c in range(6):
                    if c not in (u[x], v[x]): cl.append([s.X(j, x, c) for j in range(m)])
        elif s.cover == 'shared':    # row-level requirements (class, colour, r) met by ANY of the m words; no roles
            for rq in s.reqs:
                (a, b), c = rq[0], rq[1]; rows = [x for x in range(N) if (u[x], v[x]) == (a, b)]; cl.append([s.X(j, rows[rq[2]], c) for j in range(m)])
        elif s.cover == 'sel':       # full covering with one selector per (row, colour): for assumption-based core search (fam_core.py)
            s.sel = {}
            for x in range(N):
                for c in range(6):
                    if c not in (u[x], v[x]): s.sel[(x, c)] = s.vp.id(('sel', x, c)); cl.append([-s.sel[(x, c)]] + [s.X(j, x, c) for j in range(m)])
        else:
            assert len(s.reqs) <= m
            for i, rq in enumerate(s.reqs):
                (a, b), c = rq[0], rq[1]; rows = [x for x in range(N) if (u[x], v[x]) == (a, b)]; assert rows, (a, b)
                if len(rq) > 2: rows = [rows[rq[2]]]          # row-level requirement: the rq[2]-th row of the class
                cl.append([s.X(i, x, c) for x in rows])
        # row symmetry, role form ('role'): inside a class T the rows are interchangeable; let i_1 < i_2 < ... be the class-level role words of T;
        # then WLOG word i_j has its colour on one of the first j rows of T (induction: permute the rows of T not yet used).  Classes are
        # independent factors of the symmetry group, so this can be combined with any breaking used on OTHER classes.
        roleclasses = set()
        if s.rowsym == 'role' and s.cover == 'req' and not any(len(rq) > 2 for rq in s.reqs):
            seen = {}
            for i, rq in enumerate(s.reqs):
                (a, b), c = rq[0], rq[1]; rows = [x for x in range(N) if (u[x], v[x]) == (a, b)]; j = seen.get((a, b), 0); seen[(a, b)] = j + 1; roleclasses.add((a, b))
                if j + 1 < len(rows): cl.append([s.X(i, x, c) for x in rows[:j + 1]])
        # row symmetry, sorting form: w_1 non-decreasing inside a class, ties by w_2 (classes without role words when rowsym == 'role';
        # not valid when a requirement names a single row of a class)
        if m >= 1 and s.rowsym and s.cover not in ('shared', 'sel') and not any(len(rq) > 2 for rq in s.reqs):
            for x in range(N - 1):
                if (u[x], v[x]) != (u[x + 1], v[x + 1]) or (u[x], v[x]) in roleclasses: continue
                for a in range(6):
                    for b in range(a): cl.append([-s.X(0, x, a), -s.X(0, x + 1, b)])
                if m >= 2:
                    for c in range(6):
                        for a in range(6):
                            for b in range(a): cl.append([-s.X(0, x, c), -s.X(0, x + 1, c), -s.X(1, x, a), -s.X(1, x + 1, b)])
        return cl
    def wordsym(s, L):
        """w_j <= w_{j+1} lexicographically on the first L rows (mode 'full')."""
        cl = s.cl
        for j in range(s.m - 1):
            eq = None    # eq = "equal on all rows before x" (None = true)
            for x in range(L):
                for a in range(6):
                    for b in range(a): cl.append(([-eq] if eq else []) + [-s.X(j, x, a), -s.X(j + 1, x, b)])
                if x < L - 1:
                    ne = s.vp.id(('eq', j, x))
                    for c in range(6): cl.append(([-eq] if eq else []) + [-s.X(j, x, c), -s.X(j + 1, x, c), ne])     # equal here and before -> ne
                    # ne is only needed in the direction "all equal so far -> ne true"; the constraints guarded by ne are then enforced.
                    eq = ne
    def rule(s):
        """every pair of words except (u,v): sc or agreement >= t."""
        N, m, cl, vp = s.N, s.m, s.cl, s.vp; fixed = {-2: s.u, -1: s.v}
        def lit(i, x, c): return (fixed[i][x] == c) if i < 0 else s.X(i, x, c)
        ws = [-2, -1] + list(range(m))
        for i, j in itertools.combinations(ws, 2):
            if (i, j) == (-2, -1): continue
            q = {}
            for a in range(6):
                for b in range(6): q[(a, b)] = vp.id(('q', i, j, a, b))
            for x in range(N):
                for a in range(6):
                    la = lit(i, x, a)
                    if la is False: continue
                    for b in range(6):
                        lb = lit(j, x, b)
                        if lb is False: continue
                        cl.append([q[(a, b)]] + ([-la] if la is not True else []) + ([-lb] if lb is not True else []))
            Gv = vp.id(('agr', i, j)); sel = [vp.id(('sel', i, j, mm)) for mm in range(20)]; cl.append([Gv] + sel)
            for mm, M in enumerate(MASKS):
                for a in range(6):
                    for b in range(6):
                        if (a, b) not in M: cl.append([-sel[mm], -q[(a, b)]])
            es = []
            for x in range(N):
                e = vp.id(('e', i, j, x)); es.append(e)
                for c in range(6):
                    li, lj = lit(i, x, c), lit(j, x, c)
                    if li is False or lj is True: continue
                    cl.append([-e] + ([-li] if li is not True else []) + ([lj] if lj is not False else []))
            for c_ in CardEnc.atleast(lits=es, bound=s.t, vpool=vp, encoding=EncType.seqcounter).clauses: cl.append([-Gv] + c_)
    def hexfile(s, path):
        """hexagon clauses (depend only on D and on the triple set); returns the number of clauses."""
        N = s.N; n = 0
        with open(path, 'w') as f:
            it = s.tri if s.tri is not None else itertools.combinations(range(N), 3)
            for x, y, z in it:
                gxy, gyz, gxz = s.G[s.pid[(x, y)]], s.G[s.pid[(y, z)]], s.G[s.pid[(x, z)]]; out = []
                for e1, e2, e3 in HEX:
                    a, b, c = gxy[e1], gyz[e2], gxz[e3]; t = ''
                    if a: t += '-%d ' % a
                    if b: t += '-%d ' % b
                    if c: t += '-%d ' % c
                    assert t, 'u, v alone carry a hexagon'
                    out.append(t + '0\n')
                f.write(''.join(out)); n += 90
        return n
    def write(s, path, hexpath):
        nh = sum(1 for _ in open(hexpath)); nv = s.vp.top if s.vp.top > s.X0 + s.m * s.N * 6 else s.X0 + s.m * s.N * 6
        with open(path, 'w') as f:
            f.write('p cnf %d %d\n' % (nv, len(s.cl) + nh))
            for c in s.cl: f.write(' '.join(map(str, c)) + ' 0\n')
            with open(hexpath) as h: shutil.copyfileobj(h, f)
        return nv, len(s.cl) + nh
    def decode(s, model):
        M = set(l for l in model if l > 0)
        return [''.join(map(str, s.u)), ''.join(map(str, s.v))] + [''.join(str(next(c for c in range(6) if s.X(j, x, c) in M)) for x in range(s.N)) for j in range(s.m)]

def hexcache(E, tag):
    p = '%s/hex_%s.cnf' % (SCR, tag)
    if not os.path.exists(p): E.hexfile(p + '.tmp'); os.rename(p + '.tmp', p)
    return p

def run(D, m, variant='F', cover='full', reqs=None, tmo=600, lex=20, proof=False, tag=None, keep=False, wordsym=None, rowsym=True, extra=(), hook=None, balance=True):
    """returns record; SAT -> words (decoded, NOT yet brute-force checked here); UNSAT with proof=True -> drat-trim verdict."""
    t0 = time.time(); E = Enc(D, m, variant, cover, reqs, rowsym=rowsym); E.balance = balance; E.body()
    if wordsym is None: wordsym = (cover in ('full', 'shared'))
    if wordsym and m >= 2: E.wordsym(min(lex, E.N))
    if variant == 'R': E.rule()
    if hook is not None: E.cl.extend(hook(E))            # extra clauses of a hypothesis test (fam_inv.py); may use E.vp for new variables
    dtag = 'D' + '_'.join(''.join(map(str, r)) for r in D) if max(max(r) for r in D) < 10 else 'D' + hashlib.md5(json.dumps(D).encode()).hexdigest()[:10]
    hp = hexcache(E, dtag); tag = tag or '%s_m%d_%s_%s_%d' % (dtag, m, variant, cover, os.getpid()); cnf = '%s/%s.cnf' % (SCR, tag); nv, nc = E.write(cnf, hp); tb = time.time() - t0
    sol = cnf + '.sol'; prf = cnf + '.drat'; cmd = ['nice', '-n', '10', CAD, '-q', '--modelalllits=1', '-t', str(int(tmo)), '-w', sol] + list(extra) + [cnf] + ([prf] if proof else [])
    t1 = time.time(); subprocess.run(cmd, capture_output=True, text=True); ts = time.time() - t1
    rec = dict(D=D, N=E.N, lam=E.k, m=m, variant=variant, cover=cover, reqs=[[list(rq[0])] + list(rq[1:]) for rq in (reqs or [])], wordsym=bool(wordsym and m >= 2), rowsym=rowsym, balance=balance, lex=lex, vars=nv, clauses=nc, build_sec=round(tb, 1), solve_sec=round(ts, 1), result='UNKNOWN')
    if os.path.exists(sol):
        L = open(sol).read().split('\n')
        if L[0].startswith('s SAT'):
            model = [int(t) for l in L[1:] if l.startswith('v') for t in l.split()[1:]]; rec['result'] = 'SAT'; rec['words'] = E.decode(model)
        elif L[0].startswith('s UNSAT'):
            rec['result'] = 'UNSAT'
            if proof:
                rec['header'] = open(cnf).readline().strip(); rec['file_clauses'] = sum(1 for _ in open(cnf)) - 1; rec['header_ok'] = rec['file_clauses'] == nc
                rec['cnf_md5'] = hashlib.md5(open(cnf, 'rb').read()).hexdigest(); t2 = time.time()
                o = subprocess.run(['nice', '-n', '10', DRAT, cnf, prf, '-t', '20000'], capture_output=True, text=True).stdout
                rec['check'] = 's VERIFIED' if 's VERIFIED' in o else ('NOT VERIFIED: ' + o[-200:]); rec['check_sec'] = round(time.time() - t2, 1); rec['proof_bytes'] = os.path.getsize(prf)
        os.remove(sol)
    if os.path.exists(prf): os.remove(prf)
    if not keep: os.remove(cnf)
    else: rec['cnf'] = cnf
    return rec

if __name__ == '__main__':
    # python3 fam.py c n1,n2,n3,n4 m VARIANT [tmo] [proof]            (full covering)
    c = int(sys.argv[1]); leaves = [int(x) for x in sys.argv[2].split(',')]; m = int(sys.argv[3]); var = sys.argv[4]; tmo = int(sys.argv[5]) if len(sys.argv) > 5 else 600
    r = run(star(c, leaves), m, var, 'full', tmo=tmo, proof=(len(sys.argv) > 6 and sys.argv[6] == 'proof'))
    r['centre'] = c; r['leaves'] = leaves; open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'fam.jsonl'), 'a').write(json.dumps(r) + '\n'); print(json.dumps({k: v for k, v in r.items() if k not in ('words', 'D')}), flush=True)
    if 'words' in r:
        for w in r['words']: print('  ', w)
