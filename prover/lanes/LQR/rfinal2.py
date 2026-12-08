# rfinal2.py (L-QR round 2): assemble RPROOF2.md.  NEVER writes RPROOF.md (the refereed round-1 text).
#   RPROOF2.md = RPROOF2_head.md + generated sections 3-5 (tables from the certificate files, the verification records and the scan logs)
#                + RPROOF2_open.md (hand-written: what is open and why) + generated section 7 (validation) + RPROOF2_tail.md + Appendix A.
#   python3 rfinal2.py
import json, os, re, sys, hashlib
import rreport, rstatus, rcert, rlist, rtree, dq
SCR = rstatus.SCR; L = rreport.L; SUP = [19, 10, 4, 8]
REF1 = {'r10_diag_grow_50_out_34le33.json.gz', 'r10_diag_grow_50_out_33le34.json.gz'}                   # re-certified by REF_32 (RPROOF.md section 6b)
def round2(name): return '_reg' in name or name.startswith('r19_diag_grow_53_out_') or name.startswith('r4_diag_grow') or name.startswith('r8_diag_grow')
def jl(f):
    try: return [json.loads(l) for l in open(SCR + f).read().split('\n') if l.strip()]
    except FileNotFoundError: return []
def Dstr(D):
    return ' / '.join(' '.join(('%.3f' % D['%d%d' % (a, b)]) if '%d%d' % (a, b) in D else '.' for b in range(6)) for a in range(6))
def defect(D):
    """6 - (largest mass of D inside one sc mask), in units of lambda; 0 iff D is sc."""
    return 6 - max(sum(v for k, v in D.items() if (int(k[0]), int(k[1])) in M) for M in dq.MASKS)
def reg_label(i, P):
    e = L[i]; m = e['miss'][0] if len(e['miss']) == 1 else None
    import rsum
    orb = next(o for p, o in rsum.pair_orbits(e['S'], m, 'diag') if tuple(sorted(P)) in o); return ' '.join('{%d,%d}' % p for p in orb)
out = [open('RPROOF2_head.md').read().rstrip() + '\n']
# ---- section 3/4: tables
secs = {}; oks = {}
for i in SUP: oks[i], secs[i] = rreport.section(i, 'diag')
out.append('## 3. Summary\n')
out.append('| support | pattern | K(S) | regions (orbits of pairs of diagonal colours) | certificates in the cover | of these new in round 2 |')
out.append('|---|---|---|---|---|---|')
for i in SUP:
    names = sorted(set(re.findall(r'`(r\d+_[A-Za-z0-9_]+\.json(?:\.gz)?)`', secs[i]))); allk, rows = rstatus.status(i, 'diag')
    nopen = sum(1 for P, n, st, runs in rows if st != 'ok')
    out.append('| #%d%s | `%s` | %s | %d, %s | %d | %d |' % (i, ' (N2 group)' if L[i]['group'] == 'n2' else '', L[i]['s'], '**Certified**' if oks[i] else '**Open**', len(rows),
               'all settled' if not nopen else '%d open' % nopen, len(names), sum(1 for n in names if round2(n))))
out.append('\n"Certified" = every region of the cover has a certificate (or two halves of a split) that `rverify.py` accepted: all cuts re-derived from integer multipliers, '
           '`s UNSATISFIABLE`, `s VERIFIED`, header = clause count of the file. The statement certified is K(S) of §0, for every N.\n')
out.append('## 4. Tables (generated from the certificate files and the verification log)\n')
out.append('Columns as in `RPROOF.md` §4. "T(a,b)" in the instance column is the tree; the hypotheses are those of the region in the first column '
           '(read from the certificate), so the tree of a row need not be the tree of the pair that names the region (§1, "any tree in any region").\n')
for i in SUP:
    out.append(secs[i].rstrip())
    names = sorted(set(re.findall(r'`(r\d+_[A-Za-z0-9_]+\.json(?:\.gz)?)`', secs[i])))
    a = [n for n in names if round2(n)]; b = [n for n in names if n in REF1]; c = [n for n in names if not round2(n) and n not in REF1]
    o = []
    if a: o.append('produced in round 2: ' + ', '.join('`%s`' % n for n in a))
    if b: o.append('produced in round 1 and re-certified by REF_32 (`RPROOF.md` §6b): ' + ', '.join('`%s`' % n for n in b))
    if c: o.append('produced in round 1, not in the tables of `RPROOF.md` (the support was open), verified by `rverify.py` in round 2 and not refereed: ' + ', '.join('`%s`' % n for n in c))
    out.append('\nOrigin of the certificates: ' + '; '.join(o) + '.\n')
    out.append('Result: K(#%d) is **%s**.\n' % (i, 'Certified' if oks[i] else 'Open (see §6)'))
# ---- section 4c: the cover, re-derived from the certificates alone for every pair
import rcover2
out.append('## 4c. The cover re-derived from the certificates alone, for every pair of diagonal colours (`rcover2.py`)\n')
out.append('`rcover2.py` does not read the run logs or the orbit computation of §4. Input: the certificates `certs/r<IDX>_*` whose content (md5) the verification log records as '
           'certified. For every unordered pair {x,y} of diagonal colours it computes H_diag(x,y) and searches all (π, swap) with image of S equal to S for (a) one certificate whose '
           'hypotheses, mapped by (π, swap), all belong to H_diag(x,y), or (b) two certificates whose mapped hypotheses are subsets of H_diag(x,y) plus h ≥ 0, respectively plus −h ≥ 0. '
           'π is written as the string π(0)…π(5); the map sends cell (a,b) to (πa,πb), or to (πb,πa) with swap.\n')
COVER = {}
for i in SUP:
    ok, rows, ng, names = rcover2.cover(i); COVER[i] = ok
    out.append('**#%d**: %d certified certificates on file, |Stab(S)| = %d, pairs covered: %d of %d.\n' % (i, len(names), ng, sum(1 for P, f in rows if f), len(rows)))
    out.append('| pair | covered by | π | swap | split form h |'); out.append('|---|---|---|---|---|')
    for P, f in rows:
        out.append('| {%d,%d} | %s | %s | %s | %s |' % (P[0], P[1], ' and '.join('`%s`' % n for n in f['certs']), f['pi'], 'yes' if f['sw'] else 'no', f.get('h', '')) if f else '| {%d,%d} | **not covered** | | | |' % P)
    out.append('')
    assert ok == oks[i], (i, ok, oks[i])        # the two derivations of the cover must agree
# ---- section 5: how the instances were found; engine answers of the scans
out.append('## 5. How the instances were chosen, and the engine answers that were not INFEASIBLE (Evidence; not part of any proof)\n')
out.append('**Device of round 2.** A tree is a legal configuration for every D (Theorem 3.2 of `DPROOF.md` needs only that the family is covering and RF and that (u,v) is '
           'of minimum agreement); the hypotheses of a region restrict D and nothing else. So inside the region H_diag(d,c2) one may use ANY tree T(a,b), not only T(d,c2) and '
           'T(c2,d) as in round 1. `rscanreg.py` runs the hand trees T(a,b), a ≠ b diagonal colours, under H_diag(d,c2) with a cap per tree and stops at the first INFEASIBLE one. '
           'The certified object is the instance in the certificate; the scan only chose it.\n')
out.append('FEASIBLE and UNKNOWN are answers of the engine about the relaxation of ONE tree inside ONE region (UNKNOWN = cap reached); they say nothing about families. '
           'D is the LP solution in units of λ (rows = colour of u). "defect" = 6 − (largest mass of D inside one of the 20 sc masks), in units of λ: 0 iff D is sc; '
           '"active" = number of conditional nodes whose trigger type is present in the solution.\n')
out.append('| support | region | extra hypothesis | tree | engine | seconds | cuts | active | defect | D (FEASIBLE only) |')
out.append('|---|---|---|---|---|---|---|---|---|---|')
seen1 = set()
for f in ('diag.jsonl', 'diagA.jsonl', 'diagN2.jsonl'):                      # round 1: the trees T(d,c2), T(c2,d) in the region of {d,c2}
    for r in jl(f):
        if r.get('idx') not in SUP or r.get('result') != 'FEASIBLE' or r.get('scheme', 'diag') != 'diag' or not r.get('D') or (r['idx'], r['d'], r['c2']) in seen1: continue
        seen1.add((r['idx'], r['d'], r['c2'])); D = r['D']
        out.append('| #%d | %s | (round 1) | T(%d,%d) | FEASIBLE | %.1f | %s | %d | %.2f | %s |' % (r['idx'], reg_label(r['idx'], [r['d'], r['c2']]), r['d'], r['c2'], r['sec'], r.get('cuts', ''), len(r.get('active') or []), defect(D), Dstr(D)))
for r in jl('scanreg.jsonl'):
    if r['idx'] not in SUP: continue
    D = r.get('D')
    out.append('| #%d | %s | %s | T(%d,%d) | %s | %.1f | %d | %s | %s | %s |' % (r['idx'], reg_label(r['idx'], r['region']), r['xh'].replace('<=', ' ≤ ') if r['xh'] != '-' else '', r['tree'][0], r['tree'][1], r['result'],
               r['sec'], r['cuts'], r['active'] if r['active'] is not None else '', ('%.2f' % defect(D)) if D else '', Dstr(D) if D else ''))
out.append('\nRows marked (round 1) are the FEASIBLE answers of round 1 for T(d,c2), T(c2,d) in the region of {d,c2} (also in `RPROOF.md` §6). UNKNOWN rows of trees that are images of one another under the stabiliser of the region are repetitions of one experiment.\n')
if os.path.exists('RPROOF2_open.md'): out.append(open('RPROOF2_open.md').read().rstrip() + '\n')
# ---- section 7: validation
out.append('## 7. Validation (Evidence; small or moderate N only, nothing here is a statement for all N)\n')
out.append('### 7a. Word level at hypothesis-satisfying D (`rwl.py`, `rval.py`)\n')
out.append('Own encoder with actual words (u, v fixed from D; RF and the rule of record inside nodes; conditional coverage); CaDiCaL; every SAT model would be brute-force checked. '
           'For each certificate: the smallest k ≥ 5 admitting an integer D with support S and the hypotheses, then k, k+1, k+2 and k = 12, 16; up to two random D per size. Expected: UNSAT.\n')
out.append('| certificate | instances | N range | UNSAT | SAT | other |'); out.append('|---|---|---|---|---|---|')
allnames = sorted(set(n for i in SUP for n in re.findall(r'`(r\d+_[A-Za-z0-9_]+\.json(?:\.gz)?)`', secs[i])))
RV = {}
for r in jl('rval.jsonl'): RV.setdefault(r['cert'].replace('.gz', ''), []).append(r)
GV = {r['cert'].replace('.json', '').replace('.gz', '') for r in jl('rgrowval.jsonl')}
for n in allnames:
    rs = RV.get(n.replace('.gz', ''), [])
    if not rs:
        v = rreport.RV.get((n.replace('.gz', ''), rcert.md5('certs/' + n)), {})
        why = 'no D to test: the region is empty (note below)' if v.get('result', '').startswith(('INFEASIBLE BY ONE CUT', 'REGION EMPTY')) else 'see 7b' if n.replace('.json', '').replace('.gz', '') in GV else 'not run'
        out.append('| `%s` | %s | | | | |' % (n, why)); continue
    Ns = [r['N'] for r in rs]; u = sum(1 for r in rs if r['result'] == 'UNSAT'); s = sum(1 for r in rs if r['result'] == 'SAT')
    out.append('| `%s` | %d | %d–%d | %d | %d | %d |' % (n, len(rs), min(Ns), max(Ns), u, s, len(rs) - u - s))
out.append('\nNote on the five empty-clause certificates of #8: their regions contain no D at all, so there is nothing to test at word level. In #8 row 5 of S has the single cell (5,5), '
           'so D(5,5) = λ; a hypothesis D(x,x) ≥ D(5,5) with x ∈ {0,2,3,4} contradicts D ≥ 1 on the other cell(s) of row x (regions {0,2}, {0,4}, {2,3}, {2,4}); and in region {0,5} the '
           'hypothesis D(0,0) ≥ D(4,4) contradicts D(4,4) = λ − D(4,0) = D(0,0) + D(1,0) (row 4 and column 0). The certificates prove the same by one verified cut.\n')
g = [r for r in jl('rgrowval.jsonl') if r['cert'].replace('.json', '').replace('.gz', '') in [n.replace('.json', '').replace('.gz', '') for n in allnames]]
if g:
    out.append('\n### 7b. Grown certificates at word level (`rgrowval.py`)\n')
    out.append('D = a feasible point of the base tree (p and the hand nodes) inside the region and half, made integral at line sum k. At that D: the base tree (SAT expected if D is '
               'realisable at this size) and the full grown tree of the certificate (UNSAT expected).\n')
    out.append('| certificate | nodes | N | D exact LP solution | base tree | grown tree |'); out.append('|---|---|---|---|---|---|')
    for r in g:
        bt = r.get('base_tree', {}); gt = r.get('grown_tree', {})
        out.append('| `%s` | %d | %s | %s | %s%s | %s (%s s) |' % (r['cert'], r['nodes'], r.get('N', ''), r.get('D_exact_LP_solution', ''), bt.get('result', r.get('base')),
                   (', brute force ' + str(bt['bruteforce'])) if 'bruteforce' in bt else '', gt.get('result', ''), gt.get('sec', '')))
k2 = jl('rkill2.jsonl')
if k2:
    import collections
    c = collections.Counter(r['result'] for r in k2); pairs = len({(r['k'], r['pair'], r['u']) for r in k2})
    out.append('\n### 7c. Kill test of the round-2 device on a real covering RF family (`rkill2.py`)\n')
    out.append('Split family F_B, B = {0,1,2} (covering, RF, all pairs sc, so every configuration of every instance exists in it). For random pairs (u,v) with 2 to 5 diagonal cells: '
               'region = the two largest diagonal cells of D_uv, and EVERY hand tree T(a,b) under H_diag of that region. An INFEASIBLE answer would be a soundness bug.\n')
    out.append('%d pairs (N = %s), %d (pair, tree) instances: %s. INFEASIBLE: %d.\n' % (pairs, ', '.join(sorted({str(6 * r['k']) for r in k2})), len(k2), ', '.join('%s %d' % kv for kv in sorted(c.items())), c.get('INFEASIBLE', 0)))
w = [r for r in jl('rgrowwl.jsonl') if r.get('idx') in SUP and r.get('base') == 'FEASIBLE']
if w:
    out.append('\n### 7d. Word level at the feasible D of trees that the engine did not refute (`rgrowwl.py`)\n')
    out.append('For a tree that stayed FEASIBLE in a region: D = its LP solution made integral (line sum k, N = 6k; "exact" = D is the LP solution scaled, otherwise the nearest integer '
               'matrix in the region). At this D: that tree at word level (SAT = words realising the whole tree exist at this D and N, brute-force checked), and a second tree: either '
               'the tree of the certificate of the same region (expected UNSAT) or the tree after one growth step.\n')
    out.append('| support | region | tree that stayed FEASIBLE | N | exact | D | that tree, word level | second tree | second tree, word level |'); out.append('|---|---|---|---|---|---|---|---|---|')
    for r in w:
        bt = r.get('base_tree') or {}; second = ('cert_tree', 'tree of `%s` (%d nodes)' % (r.get('cert'), r.get('cert_nodes', 0))) if 'cert' in r else ('grown_tree', 'one growth step (%d nodes)' % r.get('grown_nodes', 0))
        gt = r.get(second[0]) or {}; c = r['cells'][0]
        out.append('| #%s | %s | T(%d,%d) | %s | %s | %s | %s%s%s | %s | %s%s |' % (r['idx'], reg_label(r['idx'], list(map(int, r['pair'].split(',')))) if r.get('pair', '-') != '-' else 'none', c[0], c[2], r.get('N', ''), r.get('D_exact', ''),
                   ' / '.join(' '.join(map(str, row)) for row in r['D']) if r.get('D') else '', bt.get('result', ''), (' (%s s)' % bt['sec']) if 'sec' in bt else '', (', brute force ' + str(bt['bruteforce'])) if 'bruteforce' in bt else '',
                   second[1] if gt else '', gt.get('result', ''), (' (%s s)' % gt.get('sec')) if gt else ''))
    out.append('')
if os.path.exists(SCR + 'xv.log'):
    rows = {}
    for l in open(SCR + 'xv.log'):
        m = re.match(r'(\S+) (\{.*\})\s*$', l.strip())
        if m:
            try: rows[m.group(1)] = json.loads(m.group(2))
            except Exception: pass
    if rows:
        out.append("### 7e. Second verifier (L-QD's `dqverify.py`: a second program, same solvers)\n")
        out.append('`dqverify.py` (md5 %s) shares no code with `rverify.py` or with the engine: own instance check, own CNF (its clause set and header differ from mine), own re-derivation of every '
                   'cut and image from the integer multipliers, CaDiCaL + drat-trim.\n' % hashlib.md5(open('dqverify.py', 'rb').read()).hexdigest())
        out.append('| certificate | cuts | images re-derived (as dqverify counts them) | CNF header (dqverify) | clauses in file | CaDiCaL | drat-trim |'); out.append('|---|---|---|---|---|---|---|')
        for n, r in rows.items():
            out.append('| `%s` | %s | %s | `%s` | %s | %s | %s |' % (n, r.get('cuts'), r.get('images_rederived_from_multipliers'), r.get('header'), r.get('file_clauses'), r.get('result'), r.get('check')))
        out.append('')
if os.path.exists('RPROOF2_tail.md'): out.append(open('RPROOF2_tail.md').read().rstrip() + '\n')
out.append(rreport.appendix())
txt = '\n'.join(out).replace('(§2e)', '(split, §1)').replace('scheme **diag** (§2a)', 'scheme **diag** (§1)'); open('RPROOF2.md', 'w').write(txt)
print('RPROOF2.md', len(txt), 'bytes;', {i: oks[i] for i in SUP}, 'md5 RPROOF.md', hashlib.md5(open('RPROOF.md', 'rb').read()).hexdigest())
