#!/usr/bin/env python3
"""diag_cover.py (L-QT, round 2): L-QR's scheme "diag" (RPROOF_head.md section 2a) for a FULL-DIAGONAL support, restricted to the ACTIVE colours.
 A colour g is PINNED if (g,g) is the only cell of S in row g and in column g (then D(g,g) = lam); otherwise it is ACTIVE.
 For an ordered pair (d, c2) of active colours:
   hypotheses H(d,c2):  D(d,d) >= D(g,g) and D(c2,c2) >= D(g,g) for every active colour g outside {d, c2}        (kappa = 0)
   instance T(d,c2):    p covers a (d,d)-row in colour c2;  for every colour g outside {d,c2} and c3 outside {d,c2,g}: IF a row of
                        (u,v,p)-type (g,g,g) exists, a word covers one such row in colour c3;  then growth (grow.py) if FEASIBLE.
 Every D has an unordered pair {d,c2} of active colours carrying the two largest D(g,g), g active; so if for every orbit of unordered pairs
 under Stab(S) one pair of the orbit (in one orientation) is certified, the support is excluded (TPROOF section 8).
   python3 diag_cover.py NAME 'rowstring' TL [mode=out] [only=d,c2]
 Resumable: orbits with an INFEASIBLE record in diag_cover.jsonl are skipped."""
import sys, os, json, time, itertools
import dq, grow
HERE = os.path.dirname(os.path.abspath(__file__)); LOG = os.path.join(HERE, 'diag_cover.jsonl')
def stab(S):
    S = set(S); return [(pi, sw) for pi in itertools.permutations(range(6)) for sw in (0, 1) if {((pi[b], pi[a]) if sw else (pi[a], pi[b])) for a, b in S} == S]
def active(S):
    return [g for g in range(6) if (g, g) in S and any((a, b) in S and a != b and g in (a, b) for a in range(6) for b in range(6))]
def orbits(S):
    G = stab(S); act = active(S); seen = set(); out = []
    for P in itertools.combinations(act, 2):
        if P in seen: continue
        orb = sorted({tuple(sorted((pi[P[0]], pi[P[1]]))) for pi, sw in G}); seen |= set(orb); out.append((P, orb))
    return out
def hyps(S, d, c2):
    return [({(x, x): 1, (g, g): -1}, 0) for x in (d, c2) for g in active(S) if g not in (d, c2)]
def hand(d, c2):
    base = [g for g in range(6) if g not in (d, c2)]; return [((g, g, g), c3) for g in base for c3 in base if c3 != g]
if __name__ == '__main__':
    name = sys.argv[1]; S = sorted(dq.parse_S(sys.argv[2])); tl = float(sys.argv[3]); mode = 'out'; only = None
    for a in sys.argv[4:]:
        if a.startswith('mode='): mode = a[5:]
        if a.startswith('only='): only = tuple(int(x) for x in a[5:].split(','))
    assert all((g, g) in S for g in range(6)), 'full-diagonal supports only'
    done = set()
    if os.path.exists(LOG):
        for l in open(LOG):
            r = json.loads(l)
            if r['name'] == name and r['result'] == 'INFEASIBLE': done.add(tuple(r['orbit_rep']))
    for P, orb in orbits(S):
        if P in done: continue
        for d, c2 in ((P[1], P[0]), (P[0], P[1])):
            if only and (d, c2) != only: continue
            tag = '%s_diag_%d%d' % (name, d, c2); t0 = time.time()
            res, rec = grow.grow(S, [((d, d), c2)], hyps(S, d, c2), tl, tag=tag, l2={0: hand(d, c2)}, mode=mode, export=os.path.join(HERE, 'certs', tag + '.json'))
            out = dict(name=name, S=sys.argv[2], orbit_rep=list(P), orbit=[list(x) for x in orb], d=d, c2=c2, mode=mode, tl=tl, result=res, rounds=[(x['nodes'], x['result'], x['cuts'], x['sec']) for x in rec['rounds']],
                       last_D=([x.get('D') for x in rec['rounds'] if x.get('D')] or [None])[-1], cert=(os.path.basename(rec['cert']) if rec.get('cert') else None), sec=round(time.time() - t0, 1))
            open(LOG, 'a').write(json.dumps(out) + '\n'); print(json.dumps({k: v for k, v in out.items() if k not in ('S', 'last_D')}), flush=True)
            if res == 'INFEASIBLE': break
