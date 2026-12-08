#!/usr/bin/env python3
"""ns_reg_table.py: closures by the COVER BY THE TWO LARGEST ACTIVE DIAGONAL CELLS (TPROOF section 8 and 12.7(d)).
 For a class: the orbits of unordered pairs {d,c2} of active colours under Stab(S) (colour permutations, with or without the exchange of u and v) are recomputed here; the class is listed as closed only if
 for EVERY orbit there is a pair of certificates (C1, C2) such that  (1) both files pass both verifiers (ns_verify.jsonl; for tqverify either drat-trim 's VERIFIED' or 'empty clause from a verified cut'),
 (2) the pair passes ns_stmt.py with hypotheses  region(d,c2)  or  region(d,c2)+order  for a pair {d,c2} of that orbit.
   python3 ns_reg_table.py out.md  -> ns_reg_closed.json (closed classes, one row per orbit) and the status of every region of every open class."""
import json, sys, itertools, collections, os, dq, ns_m
from fractions import Fraction as Fr
MC = json.load(open('ns_m_closed.json'))['closed_ranges'] if os.path.exists('ns_m_closed.json') else {}
def m_upper(n, s):
    """the certificate pair s has, besides region and order, exactly the hypothesis m <= theta*lam on the block cells -> theta if the range [theta*lam, lam] of the class is closed by m-interval certificates (ns_m_closed.json); else None."""
    b = ns_m.block(dq.parse_S(T[n]['rows']))
    if b is None or len(s.get('extra', [])) != 1: return None
    a, c = s['extra'][0].split(' >= '); k1, p = a.split('*D'); k2, m = c.split('*D'); k1, k2, p, m = int(k1), int(k2), eval(p), eval(m)
    if not (p == (b[0], b[0]) and m == (b[0], b[1])): return None
    th = Fr(k1, k1 + k2)
    return th if any(hi == '1' and Fr(lo) <= th for lo, hi in MC.get(n, [])) else None
T = {('c%d' % t['cls']): t for t in json.load(open('targets.json'))}; V = {}; St = {}
for l in open('ns_verify.jsonl'): r = json.loads(l); V[r['cert']] = r
for l in open('ns_stmt.jsonl'): r = json.loads(l); St[(r['C1'], r['C2'])] = r
def vok(c):
    v = V.get(c); return bool(v) and v['tq_result'] == 's UNSATISFIABLE' and v['tq_header_ok'] and v['tq_check'] in ('s VERIFIED', 'not needed: empty clause from a verified cut') and v['r31_result'] == 's UNSATISFIABLE' and v['r31_check'] == 's VERIFIED'
def orbits(S):
    S = set(S); G = [(pi, sw) for pi in itertools.permutations(range(6)) for sw in (0, 1) if {((pi[b], pi[a]) if sw else (pi[a], pi[b])) for a, b in S} == S]
    act = [g for g in range(6) if (g, g) in S and any(a != b and g in (a, b) for a, b in S)]; seen = set(); out = []
    for P in itertools.combinations(act, 2):
        if P in seen: continue
        orb = sorted({tuple(sorted((pi[P[0]], pi[P[1]]))) for pi, sw in G}); seen |= set(orb); out.append(orb)
    return out
cand = collections.defaultdict(list)
for l in open('nscheme2.jsonl'):
    r = json.loads(l)
    if r.get('summary') and r['region'].startswith('act') and r['closing']: cand[r['name']].append((r['closing'][0], r['mode']))
if os.path.exists('pc_import.jsonl'):                       # pairs found by the PC job list (pc_import.py)
    for l in open('pc_import.jsonl'):
        r = json.loads(l); cand['c%d' % r['cls']].append(((r['C1'], r['C2']), 'pc'))
open_names = [n for n in T if n in cand]; closed = collections.OrderedDict(); status = collections.OrderedDict(); lines = []; orbit_rows = collections.OrderedDict()
for n in sorted(open_names, key=lambda x: int(x[1:])):
    orbs = orbits(dq.parse_S(T[n]['rows'])); rows = []; st = []
    for orb in orbs:
        hit = None
        for (c1, c2), mode in cand[n]:
            s = St.get((c1, c2))
            if not (s and s['ok'] and s['hyps'].startswith('region(') and not s.get('t_hyp') and vok(c1) and vok(c2)): continue      # pairs with a hypothesis on t = agr(u,v) do not close an orbit by themselves (section 13)
            th = None
            if s.get('extra'):
                th = m_upper(n, s)
                if th is None: continue
            d, e = int(s['hyps'][7]), int(s['hyps'][9])
            if (d, e) in orb and (hit is None or (th is None and hit[4] is not None)): hit = (s, c1, c2, mode, th)
            if hit and hit[4] is None: break
        st.append((orb[0], bool(hit)))
        if hit: rows.append(dict(orbit=[list(p) for p in orb], region=hit[0]['hyps'], mode=hit[3], m_le=(str(hit[4]) if hit[4] is not None else None), order=hit[0]['order'], Z=hit[0]['Z'], r=hit[0]['r'], a=hit[0]['a'], T=hit[0]['T'], c=hit[0]['c'], sides=hit[0]['sides'], tree=('T^ac' if hit[0]['cond_nodes'] else 'none'),
                                 C1=hit[1], C1_md5=V[hit[1]]['cert_md5'], C1_cuts=V[hit[1]]['cuts'], C1_tq=V[hit[1]]['tq_header'], C1_tq_check=V[hit[1]]['tq_check'], C1_r31=V[hit[1]]['r31_header'], C2=hit[2], C2_md5=V[hit[2]]['cert_md5'], C2_cuts=V[hit[2]]['cuts'], C2_tq=V[hit[2]]['tq_header'], C2_tq_check=V[hit[2]]['tq_check'], C2_r31=V[hit[2]]['r31_header']))
    status[n] = dict(orbits=len(orbs), closed=['{%d,%d}' % p for p, h in st if h], open=['{%d,%d}' % p for p, h in st if not h]); orbit_rows[n] = rows      # orbit_rows: the pair of every closed orbit, also for classes that are not closed
    if all(h for p, h in st):
        closed[n] = rows
        for d in rows:
            sd = dict(d['sides']); pr = lambda p: ('{%d,%d}' % tuple(p)) if p else '–'; hy = sorted(set(map(tuple, d['order'])))
            lines.append('| %s | %s | %s | (%d,%d) | %d | %d | (%d,%d) | %d | %s / %s | %s | %s (%d) | %s (%d) |' % (n[1:], ' '.join('{%d,%d}' % tuple(p) for p in d['orbit']), (' '.join('%d≥%d' % o for o in hy) or '–') + (('; m ≤ %s λ' % d['m_le']) if d['m_le'] else ''), d['Z'][0], d['Z'][1], d['r'], d['a'], d['T'][0], d['T'][1], d['c'],
                         pr(sd.get('U')), pr(sd.get('V')), d['tree'], d['C1_md5'], d['C1_cuts'], d['C2_md5'], d['C2_cuts']))
MI = json.load(open('ns_m_closed.json'))['intervals'] if os.path.exists('ns_m_closed.json') else []; needs = {}
for n, rows in closed.items():                              # a row with m <= theta*lam is complete only together with the Proposition 12.4 files that exclude m >= theta*lam: name them
    th = [Fr(d['m_le']) for d in rows if d.get('m_le')]
    if th: needs[n] = dict(note='the rows with m_le cover only m <= theta*lam; the cover of the class is completed by these certificate pairs of Proposition 12.4 (m-intervals up to lam)', theta=str(min(th)),
                           files=[[d['lo'], d['hi'], d['C1'], d['C2']] for d in MI if d['cls'] == int(n[1:]) and Fr(d['lo']) >= min(th)])
json.dump(dict(closed=closed, status=status, completed_by_m_intervals=needs, orbit_rows=orbit_rows), open('ns_reg_closed.json', 'w'), indent=0); open(sys.argv[1], 'w').write('\n'.join(lines) + '\n')
if __name__ == '__main__': print('closed by the region cover:', [n[1:] for n in closed], '| completed by m-intervals:', {n: [f[:2] for f in v['files']] for n, v in needs.items()})
