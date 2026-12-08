# rcover3.py (L-QR round 3): rcover2.py generalised to class (b): the pairs and the comparisons run over a colour set A that every stabiliser
#   element preserves: A = the ACTIVE diagonal colours (scheme 'act', default) or all diagonal colours (scheme 'diag').  Certificates: certs/b<IDX>_*.
#   Every D satisfies H_A(x,y) for the two largest cells D(x,x), D(y,y) with x, y in A (|A| >= 2 is asserted).
# (text of rcover2.py:) the cover of D-space re-derived FROM THE CERTIFICATES ALONE, for every unordered pair of diagonal colours.
#   Input per support: the certificates certs/r<IDX>_* that the verification log (rv.jsonl) records as certified for exactly this file content (md5).
#   For every pair {x,y} of diagonal colours of S, H(x,y) := {D(x,x) >= D(g,g), D(y,y) >= D(g,g) : g another diagonal colour}  (computed here, not read from logs).
#   The pair is COVERED if there is a stabiliser element g = (pi, sw) of S (enumerated here over all 720 x 2 candidates) and
#     (a) one certificate whose hypotheses, mapped by g, all belong to H(x,y), or
#     (b) two certificates whose mapped hypotheses are  H1 + {h}  and  H2 + {-h}  with H1, H2 subsets of H(x,y)  (a split of the region by h).
#         rcover3: the two may be mapped by two different stabiliser elements g1, g2 (and may be the same file): if h(D) >= 0 use g1, else g2.
#   Then every D with H(x,y) is, after g^-1, a D satisfying the hypotheses of a certified instance.  Since every D satisfies H(x,y) for its two largest
#   diagonal cells, K(S) follows when all pairs are covered.
#   python3 rcover3.py IDX [IDX ...]      -> scratch cover3.jsonl, table on stdout
import sys, json, glob, os, itertools
import rlist, rcert
SCR = '/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqr/'
if not os.path.isdir(SCR): SCR = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'logs') + '/'
RV = {}
for f in ('rv.jsonl', 'rv_gz.jsonl'):
    if os.path.exists(SCR + f):
        for l in open(SCR + f):
            r = json.loads(l); RV[(r['cert'], r['cert_md5'])] = r
def certified(v):
    if v['result'].startswith('REGION EMPTY') or v['result'].startswith('INFEASIBLE BY ONE CUT'): return v['cuts_verified_from_multipliers'] >= 1
    return v['result'] == 's UNSATISFIABLE' and v['check'] == 's VERIFIED' and v['header_ok'] and v['header'].split()[-1] == str(v['file_clauses'])
def stab(S):
    out = []
    for pi in itertools.permutations(range(6)):
        for sw in (0, 1):
            if {((pi[b], pi[a]) if sw else (pi[a], pi[b])) for a, b in S} == S: out.append((pi, sw))
    return out
def mapped(h, g):
    pi, sw = g; co, ka = h; return (frozenset((((pi[b], pi[a]) if sw else (pi[a], pi[b])), x) for (a, b), x in co), ka)
def neg(h): return (frozenset((s, -x) for s, x in h[0]), -h[1])
def cover(idx, scheme='act', prefix='b'):
    e = rlist.load('x')[idx]; S = e['S']; diag = rlist.active(S) if scheme == 'act' else [c for c in range(6) if (c, c) in S]; G = stab(S); certs = []
    assert len(diag) >= 2 and all({pi[c] for c in diag} == set(diag) for pi, sw in G)
    for p in sorted(glob.glob('certs/%s%d_*.json' % (prefix, idx)) + glob.glob('certs/%s%d_*.json.gz' % (prefix, idx))):
        v = RV.get((rcert.name(p), rcert.md5(p)))
        if not v or not certified(v): continue
        J = rcert.load(p)
        if {tuple(s) for s in J['S']} != set(S): continue
        certs.append((os.path.basename(p), [(frozenset((tuple(s), x) for s, x in co), ka) for co, ka in J['hyps']]))
    rows = []; allok = True
    for x, y in itertools.combinations(diag, 2):
        H = {(frozenset({((z, z), 1), ((g, g), -1)}), 0) for z in (x, y) for g in diag if g not in (x, y)}; found = None
        singles = {}                                    # residual hypothesis h -> (certificate, g): mapped hypotheses = subset of H + {h}
        for g in G:
            rest = [(n, [h for h in (mapped(h, g) for h in hy) if h not in H]) for n, hy in certs]
            one = next((n for n, r in rest if not r), None)
            if one: found = dict(kind='one', certs=[one], pi=''.join(map(str, g[0])), sw=g[1]); break
            for n, r in rest:
                if len(r) == 1 and r[0][1] == 0: singles.setdefault(r[0], (n, g))
        if not found:                                   # split: (cert1, g1) for h >= 0 and (cert2, g2) for -h >= 0; the two may be one certificate under two symmetries
            for h, (n1, g1) in singles.items():
                if neg(h) in singles:
                    n2, g2 = singles[neg(h)]
                    found = dict(kind='split', certs=[n1, n2], pi=''.join(map(str, g1[0])) + ' / ' + ''.join(map(str, g2[0])), sw='%d / %d' % (g1[1], g2[1]),
                                 h=' + '.join('D(%d,%d)' % c for c, x in sorted(h[0]) if x > 0) + ' ≥ ' + ' + '.join('D(%d,%d)' % c for c, x in sorted(h[0]) if x < 0)); break
        rows.append(((x, y), found)); allok &= bool(found)
    return allok, rows, len(G), [n for n, h in certs]
def cover_ord(idx, scheme='act', prefix='b'):
    """Order cover: every D satisfies D(s1,s1) >= D(s2,s2) >= ... for SOME total order (s1, s2, ...) of the colours of A (ties arbitrary).
    For every total order: one certificate and one stabiliser element whose mapped hypotheses are all of the form D(x,x) >= D(y,y) with x before y.
    This contains the pair cover (a) and covers regions split further by comparisons of diagonal cells (also by symmetry)."""
    e = rlist.load('x')[idx]; S = e['S']; A = rlist.active(S) if scheme == 'act' else [c for c in range(6) if (c, c) in S]; G = stab(S); certs = []
    assert len(A) >= 2 and all({pi[c] for c in A} == set(A) for pi, sw in G)
    for p in sorted(glob.glob('certs/%s%d_*.json' % (prefix, idx)) + glob.glob('certs/%s%d_*.json.gz' % (prefix, idx))):
        v = RV.get((rcert.name(p), rcert.md5(p)))
        if not v or not certified(v): continue
        J = rcert.load(p)
        if {tuple(s) for s in J['S']} != set(S): continue
        certs.append((os.path.basename(p), [(frozenset((tuple(s), x) for s, x in co), ka) for co, ka in J['hyps']]))
    maps = [(n, g, [mapped(h, g) for h in hy]) for n, hy in certs for g in G]; rows = []; allok = True
    def implied(h, rank):
        co, ka = h; d = dict(co)
        if ka != 0 or len(d) != 2 or sorted(d.values()) != [-1, 1]: return False
        (x,) = [s for s, c in d.items() if c == 1]; (y,) = [s for s, c in d.items() if c == -1]
        return x[0] == x[1] and y[0] == y[1] and x[0] in rank and y[0] in rank and rank[x[0]] < rank[y[0]]
    for sigma in itertools.permutations(A):
        rank = {c: i for i, c in enumerate(sigma)}; f = next(((n, g) for n, g, hy in maps if all(implied(h, rank) for h in hy)), None)
        rows.append((sigma, dict(cert=f[0], pi=''.join(map(str, f[1][0])), sw=f[1][1]) if f else None)); allok &= bool(f)
    return allok, rows, len(G), [n for n, h in certs]
if __name__ == '__main__':
    for idx in map(int, sys.argv[1:]):
        ok, rows, ng, names = cover(idx); print('#%d: %d certified certificates, |Stab| = %d, all %d pairs covered: %s' % (idx, len(names), ng, len(rows), ok))
        for P, f in rows: print('   {%d,%d}:' % P, (f['kind'], f['certs'], 'pi=' + f['pi'], 'swap' if f['sw'] else '', f.get('h', '')) if f else 'NOT COVERED')
        open(SCR + 'cover3.jsonl', 'a').write(json.dumps(dict(idx=idx, ok=ok, rows=[[list(P), f] for P, f in rows])) + '\n')
