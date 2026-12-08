# r45_wl.py (REF_45): word-level check, own encoding (no cut, no type variable, no lane code).
# Instance(N, S, pointing, rule): balanced N-words u, v, s (and s2) with
#   supp D_uv = S exactly; a row x with (u,v,s)(x) = (a,b,c)  [resp. (u,v,s1,s2)(x) = (a,b,c1,c2)];
#   no rainbow hexagon among the words (every triple, every three rows: via the pair supports);
#   rule = True: every pair of words other than (u,v) is sc or has agreement >= agr(u,v).
# A covering RF family of balanced N-words containing a pair of support S (pair of record if rule) contains such
# words for EVERY pointing with (a,b) in S; so a killed pointing must give UNSAT for every N.
# WLOG u = 0^k 1^k ... 5^k (rows sorted by u) and the pointed row is the first row with u = a.
import itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
import r45lib as L
COL = range(6)
SP = '/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/ref45'
CAD = '/home/user/erdos811-workspace/solvers/cadical/build/cadical'
def instance(N, S, pointing, rule, rf=True):
    k = N // 6; assert N == 6 * k
    cells = [(i // 6, i % 6) for i in range(36) if (S >> i) & 1]
    nw = 2 + (len(pointing) - 2); cnt = [0]
    def new():
        cnt[0] += 1; return cnt[0]
    X = [[[new() for c in COL] for r in range(N)] for w in range(nw)]          # X[w][r][c]: word w has colour c at row r
    cl = []
    for w in range(nw):
        for r in range(N):
            cl.append([X[w][r][c] for c in COL])
            for c1, c2 in itertools.combinations(COL, 2): cl.append([-X[w][r][c1], -X[w][r][c2]])
        for c in COL:                                                           # balanced: exactly k rows of each colour
            lits = [X[w][r][c] for r in range(N)]
            e = CardEnc.equals(lits=lits, bound=k, top_id=cnt[0], encoding=EncType.seqcounter)
            cnt[0] = max(cnt[0], e.nv); cl += e.clauses
    for r in range(N): cl.append([X[0][r][r // k]])                             # u fixed
    # exact support of (u,v)
    for r in range(N):
        a = r // k
        for b in COL:
            if (a, b) not in cells: cl.append([-X[1][r][b]])
    for (a, b) in cells: cl.append([X[1][r][b] for r in range(a * k, (a + 1) * k)])
    # pointed row = first row with u = a
    a, b = pointing[0], pointing[1]; r0 = a * k
    cl.append([X[1][r0][b]])
    for j, c in enumerate(pointing[2:]): cl.append([X[2 + j][r0][c]])
    # pair supports (upper bounds) and the hexagon condition on every triple of words
    q = {}
    for i, j in itertools.combinations(range(nw), 2):
        q[(i, j)] = [[new() for y in COL] for x in COL]
        for r in range(N):
            for x in COL:
                for y in COL: cl.append([-X[i][r][x], -X[j][r][y], q[(i, j)][x][y]])
    if rf:
        for i, j, l in itertools.combinations(range(nw), 3):
            for (c1, c2, c3, c4, c5, c6) in L.ORD6:
                cl.append([-q[(i, l)][c1][c6], -q[(i, j)][c2][c3], -q[(j, l)][c4][c5]])
    if rule:
        # e_uv[r] is forced true when u(r) = v(r)
        euv = [new() for r in range(N)]
        for r in range(N): cl.append([-X[1][r][r // k], euv[r]])
        for (i, j) in q:
            if (i, j) == (0, 1): continue
            G = new(); sel = [new() for n in range(20)]
            cl.append([G] + sel)
            for n in range(20):
                for x in COL:
                    for y in COL:
                        if (x, y) not in L.SCM[n]: cl.append([-sel[n], -q[(i, j)][x][y]])
            ep = [new() for r in range(N)]                                      # ep[r] true only if w_i(r) = w_j(r)
            for r in range(N):
                d = [new() for c in COL]
                cl.append([-ep[r]] + d)
                for c in COL: cl += [[-d[c], X[i][r][c]], [-d[c], X[j][r][c]]]
            # G -> agr(i,j) >= agr(u,v):  #ep + #(not euv) >= N
            e = CardEnc.atleast(lits=ep + [-v for v in euv], bound=N, top_id=cnt[0], encoding=EncType.seqcounter)
            cnt[0] = max(cnt[0], e.nv)
            for c in e.clauses: cl.append([-G] + c)
    return cl, X, nw
def solve(N, S, pointing, rule, rf=True, check=True, timeout=300):
    """returns ('SAT', words) | ('UNSAT', None) | ('TIMEOUT', None); CaDiCaL binary, niced, with a timeout"""
    import subprocess, os
    cl, X, nw = instance(N, S, pointing, rule, rf)
    nv = max(abs(l) for c in cl for l in c)
    fn = '%s/wl_%d.cnf' % (SP, os.getpid())
    open(fn, 'w').write('p cnf %d %d\n' % (nv, len(cl)) + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cl))
    o = subprocess.run(['nice', '-n', '10', 'timeout', str(timeout), CAD, '-q', fn], capture_output=True, text=True).stdout
    os.remove(fn)
    if 's UNSATISFIABLE' in o: return 'UNSAT', None
    if 's SATISFIABLE' not in o: return 'TIMEOUT', None
    M = set()
    for x in o.split('\n'):
        if x.startswith('v '): M |= {int(v) for v in x[2:].split() if int(v) > 0}
    W = [[next(c for c in COL if X[w][r][c] in M) for r in range(N)] for w in range(nw)]
    if check: assert verify(N, S, pointing, rule, W, rf)
    return 'SAT', W
def verify(N, S, pointing, rule, W, rf=True):
    """brute-force check of a model, from the definitions"""
    k = N // 6; nw = len(W)
    if any(w.count(c) != k for w in W for c in COL): return False
    sup = lambda p, q: {(p[r], q[r]) for r in range(N)}
    if sum(1 << (6 * x + y) for (x, y) in sup(W[0], W[1])) != S: return False
    if not any(tuple(W[w][r] for w in range(nw)) == tuple(pointing) for r in range(N)): return False
    if rf:
        for i, j, l in itertools.combinations(range(nw), 3):
            for x in range(N):
                for y in range(N):
                    for z in range(N):
                        if len({W[i][x], W[l][x], W[i][y], W[j][y], W[j][z], W[l][z]}) == 6: return False
    if rule:
        agr = lambda p, q: sum(1 for r in range(N) if p[r] == q[r]); t = agr(W[0], W[1])
        for i, j in itertools.combinations(range(nw), 2):
            if (i, j) == (0, 1): continue
            m = sum(1 << (6 * x + y) for (x, y) in sup(W[i], W[j]))
            if not (L.is_sc(m) or agr(W[i], W[j]) >= t): return False
    return True
