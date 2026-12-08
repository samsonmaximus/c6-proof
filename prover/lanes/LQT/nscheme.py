#!/usr/bin/env python3
"""nscheme.py (L-QT, round 4): the two-certificate scheme of TPROOF section 11 for an arbitrary full-diagonal support (general form, section 12).
 Colours (h, c, q, a, e, f) = a permutation of 0..5.   N_{ef} = words with no cell {e,f} against u or v.
   C2(h,c,q): w' covers a row of A_h in colour c and w' != q on ALL of A_q                        (zero row on the type (q,q,q))
   C1(q,a,e,f): w covers a row of A_q in colour a and w in N_{ef}, with the tree TREE below w       (zero row on the {e,f}-types)
 If both are infeasible on a region of D-space, no covering RF family has a pair of record with support S and D in the region:
 Z := {z in A_q: some word with colour a at z is not in N_{ef}};  w' avoids q on Z (Lemma 10.3);  C2 => Z != A_q;  a word covering z outside Z in colour a
 is in N_{ef};  C1 => contradiction.
   python3 nscheme.py NAME 'rowstring' TL [tree=ac] [hyp ...]  [only=q,a] [first] [budget=SEC]       hyp = 'xy>=zw' (D(x,y) >= D(z,w))
 Scan: all C2 (depth 1), then C1 for the colour choices whose C2 is infeasible.  Certificates are exported for infeasible instances."""
import sys, os, json, time, itertools
import dq, grow_run, diag_cover
HERE = os.path.dirname(os.path.abspath(__file__)); LOG = os.path.join(HERE, 'nscheme.jsonl')
def tree_nodes(tree, q, a, S):
    out = []
    for tr in (tree.split('+') if tree else []):
        if tr == 'ac': out += [((g, g, g), c3) for g in (q, a) if (g, g) in S for c3 in range(6) if c3 != g]
        elif tr == 'c': out += [((a, a, a), c3) for c3 in range(6) if c3 != a] if (a, a) in S else []
        elif tr == 'hand': out += [((g, g, g), c3) for g in range(6) if g not in (q, a) and (g, g) in S for c3 in range(6) if c3 not in (q, a, g)]
        else: raise ValueError(tr)
    return [x for x in out if x[0] != (q, q, a)]
def C2(S, hy, h, c, q, tl, export=None):
    I = dq.Inst(S, minagr=True, hyps=hy); n = I.add_cov(0, (h, h), c); I.add_mrow(n, {(q, q, q): -1}, {}); I.finalize(); res, it = I.run(tlimit=tl)
    if res == 'INFEASIBLE' and export and I.unverified == 0: I.export(export, name=os.path.basename(export)[:-5])
    return res, len(I.cuts)
def C1(S, hy, q, a, e, f, tree, tl, export=None):
    I = dq.Inst(S, minagr=True, hyps=hy); n = I.add_cov(0, (q, q), a)
    I.add_mrow(n, {(s[0], s[1], x): -1 for s in S for x in range(6) if {s[0], x} == {e, f} or {s[1], x} == {e, f}}, {})
    for sig, c3 in tree_nodes(tree, q, a, set(S)): I.add_cov(n, sig, c3)
    I.finalize(); res, it = I.run(tlimit=tl); D = None
    if res == 'FEASIBLE': D = {'%d%d' % I.S[t]: round(v, 4) for t, v in I.model['sol'][0].items()}
    if res == 'INFEASIBLE' and export and I.unverified == 0: I.export(export, name=os.path.basename(export)[:-5])
    return res, len(I.cuts), len(I.nodes), D
if __name__ == '__main__':
    name = sys.argv[1]; S = sorted(dq.parse_S(sys.argv[2])); tl = float(sys.argv[3]); tree = 'ac'; hy = []; hs = []; only = None; first = False; budget = 1e9
    for x in sys.argv[4:]:
        if x.startswith('tree='): tree = x[5:]
        elif x == 'first': first = True
        elif x.startswith('budget='): budget = float(x[7:])
        elif x.startswith('only='): only = tuple(int(y) for y in x[5:].split(','))
        else: hy.append(grow_run.parse(S, x)); hs.append(x)
    Sset = set(S); diag = [g for g in range(6) if (g, g) in Sset]; t0 = time.time(); c2 = {}
    for h, q in itertools.permutations(diag, 2):
        for c in range(6):
            if c in (h, q): continue
            res, cuts = C2(S, hy, h, c, q, min(tl, 30)); c2[(h, c, q)] = res
    good2 = sorted(k for k, v in c2.items() if v == 'INFEASIBLE'); print(name, 'C2 infeasible for', len(good2), 'of', len(c2), 'triples (h,c,q)', round(time.time() - t0, 1), flush=True)
    found = []; seen = set(); G = diag_cover.stab(S) if not hy else [(tuple(range(6)), 0)]; ntry = 0; stop = False
    for q in diag:
        for a in range(6):
            if a == q or (only and (q, a) != only) or stop: continue
            rest = [x for x in range(6) if x not in (q, a)]
            for e, f in itertools.combinations(rest, 2):
                if stop or time.time() - t0 > budget: stop = True; break
                key = min((pi[q], pi[a], tuple(sorted((pi[e], pi[f])))) for pi, sw in G)      # hypothesis-free instances are equivariant under Stab(S)
                if key in seen: continue
                seen.add(key); ntry += 1
                h, c = [x for x in rest if x not in (e, f)]; opts = [(hh, cc) for hh, cc in ((h, c), (c, h)) if c2.get((hh, cc, q)) == 'INFEASIBLE']
                if not opts: continue
                tag = '%s_ns_C1_q%da%d_N%d%d_%s' % (name, q, a, e, f, tree.replace('+', '')); res, cuts, nodes, D = C1(S, hy, q, a, e, f, tree, tl, export=os.path.join(HERE, 'certs', tag + '.json'))
                out = dict(name=name, S=sys.argv[2], hyps=hs, tree=tree, q=q, a=a, ef=[e, f], c2_options=opts, C1=res, cuts=cuts, nodes=nodes, D=D, cert=(tag + '.json' if res == 'INFEASIBLE' else None), sec=round(time.time() - t0, 1))
                open(LOG, 'a').write(json.dumps(out) + '\n'); print(json.dumps({k: v for k, v in out.items() if k not in ('S', 'D')}), flush=True)
                if res == 'INFEASIBLE':
                    hh, cc = opts[0]; t2 = '%s_ns_C2_h%dc%dq%d' % (name, hh, cc, q); C2(S, hy, hh, cc, q, 60, export=os.path.join(HERE, 'certs', t2 + '.json')); found.append((tag, t2))
                    if first: stop = True
    summ = dict(name=name, S=sys.argv[2], hyps=hs, tree=tree, summary=True, c2_infeasible=len(good2), c2_total=len(c2), c1_tried=ntry, closing=found, sec=round(time.time() - t0, 1), budget_hit=(time.time() - t0 > budget))
    open(LOG, 'a').write(json.dumps(summ) + '\n'); print(name, 'CLOSING PAIRS:', found, 'C1 tried', ntry, round(time.time() - t0, 1), flush=True)
