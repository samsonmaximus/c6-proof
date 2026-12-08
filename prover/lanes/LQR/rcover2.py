# rcover2.py (L-QR round 2): the cover of D-space re-derived FROM THE CERTIFICATES ALONE, for every unordered pair of diagonal colours.
#   Input per support: the certificates certs/r<IDX>_* that the verification log (rv.jsonl) records as certified for exactly this file content (md5).
#   For every pair {x,y} of diagonal colours of S, H(x,y) := {D(x,x) >= D(g,g), D(y,y) >= D(g,g) : g another diagonal colour}  (computed here, not read from logs).
#   The pair is COVERED if there is a stabiliser element g = (pi, sw) of S (enumerated here over all 720 x 2 candidates) and
#     (a) one certificate whose hypotheses, mapped by g, all belong to H(x,y), or
#     (b) two certificates whose mapped hypotheses are  H1 + {h}  and  H2 + {-h}  with H1, H2 subsets of H(x,y)  (a split of the region by h).
#   Then every D with H(x,y) is, after g^-1, a D satisfying the hypotheses of a certified instance.  Since every D satisfies H(x,y) for its two largest
#   diagonal cells, K(S) follows when all pairs are covered.
#   python3 rcover2.py IDX [IDX ...]      -> scratch cover2.jsonl, table on stdout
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
def cover(idx):
    e = rlist.load('all')[idx]; S = e['S']; diag = [c for c in range(6) if (c, c) in S]; G = stab(S); certs = []
    for p in sorted(glob.glob('certs/r%d_*.json' % idx) + glob.glob('certs/r%d_*.json.gz' % idx)):
        v = RV.get((rcert.name(p), rcert.md5(p)))
        if not v or not certified(v): continue
        J = rcert.load(p)
        if {tuple(s) for s in J['S']} != set(S): continue
        certs.append((os.path.basename(p), [(frozenset((tuple(s), x) for s, x in co), ka) for co, ka in J['hyps']]))
    rows = []; allok = True
    for x, y in itertools.combinations(diag, 2):
        H = {(frozenset({((z, z), 1), ((g, g), -1)}), 0) for z in (x, y) for g in diag if g not in (x, y)}; found = None
        for g in G:
            rest = [(n, [h for h in (mapped(h, g) for h in hy) if h not in H]) for n, hy in certs]
            one = next((n for n, r in rest if not r), None)
            if one: found = dict(kind='one', certs=[one], pi=''.join(map(str, g[0])), sw=g[1]); break
            for (n1, r1), (n2, r2) in itertools.combinations(rest, 2):
                if len(r1) == 1 and len(r2) == 1 and r2[0] == neg(r1[0]) and r1[0][1] == 0:
                    found = dict(kind='split', certs=[n1, n2], pi=''.join(map(str, g[0])), sw=g[1],
                                 h=' + '.join('D(%d,%d)' % s for s, c in sorted(r1[0][0]) if c > 0) + ' ≥ ' + ' + '.join('D(%d,%d)' % s for s, c in sorted(r1[0][0]) if c < 0)); break
            if found: break
        rows.append(((x, y), found)); allok &= bool(found)
    return allok, rows, len(G), [n for n, h in certs]
if __name__ == '__main__':
    for idx in map(int, sys.argv[1:]):
        ok, rows, ng, names = cover(idx); print('#%d: %d certified certificates, |Stab| = %d, all %d pairs covered: %s' % (idx, len(names), ng, len(rows), ok))
        for P, f in rows: print('   {%d,%d}:' % P, (f['kind'], f['certs'], 'pi=' + f['pi'], 'swap' if f['sw'] else '', f.get('h', '')) if f else 'NOT COVERED')
        open(SCR + 'cover2.jsonl', 'a').write(json.dumps(dict(idx=idx, ok=ok, rows=[[list(P), f] for P, f in rows])) + '\n')
