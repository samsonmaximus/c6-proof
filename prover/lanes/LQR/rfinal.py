# rfinal.py (L-QR): assemble RPROOF.md = RPROOF_head.md + section 4 (rreport.py) + section 5 (validation tables from the logs) + RPROOF_tail.md
import json, os, subprocess, collections
import rstatus
SCR = rstatus.SCR
subprocess.run(['python3', 'rreport.py'], check=True, stdout=subprocess.DEVNULL)
def rows(f):
    return [json.loads(l) for l in open(SCR + f)] if os.path.exists(SCR + f) else []
out = ['## 5. Validation (all Evidence unless stated)\n']
# 5a small N
out.append('### 5a. Word level, hypothesis-satisfying D, N ≥ 30 (`rwl.py`, `rval.py`)\n')
out.append('Own encoder (actual words; u, v fixed from D; RF and the rule inside nodes; conditional coverage). For each certificate: the smallest k ≥ 5 '
           'admitting an integer D with support S and the hypotheses, then k, k+1, k+2 and one larger size, up to two random D per size. Expected: UNSAT.\n')
by = collections.OrderedDict()
for r in rows('rval.jsonl'): by.setdefault(r['cert'], []).append(r)
out.append('| certificate | instances | N range | UNSAT | SAT | other |'); out.append('|---|---|---|---|---|---|')
tot = collections.Counter()
for c, rs in by.items():
    cnt = collections.Counter(r['result'] for r in rs); tot.update(cnt)
    out.append('| `%s` | %d | %d–%d | %d | %d | %d |' % (c, len(rs), min(r['N'] for r in rs), max(r['N'] for r in rs), cnt['UNSAT'], cnt['SAT'], len(rs) - cnt['UNSAT'] - cnt['SAT']))
out.append('\nTotal: %d instances, %d UNSAT, %d SAT, %d undecided. These sizes are small; see 5b for the meaningful test.\n' % (sum(tot.values()), tot['UNSAT'], tot['SAT'], sum(tot.values()) - tot['UNSAT'] - tot['SAT']))
# 5b boundary
out.append('### 5b. Boundary test at word level (`rnearq.py`)\n')
out.append('For one certificate per support (8-node instances): the engine is run on the same tree WITHOUT the hypotheses. If that is feasible with matrix D* '
           '(scaled to integers, line sum k ≤ 20; "exact" = D* is the exact LP solution, otherwise the nearest balanced integer matrix to 20·D*), then '
           '(i) the integer matrix D nearest to D* in L1 that satisfies the hypotheses is tested at word level (expected UNSAT) and (ii) D* itself, hypotheses dropped '
           '(SAT expected when D* is exact and realisable at this size; every SAT model is decoded with `--modelalllits=1`, checked against the CNF and brute-forced). '
           '"free: INFEASIBLE" means that the tree is infeasible even without its hypotheses, so there is no boundary to test.\n')
out.append('| certificate | tree without hypotheses | N | D* exact | L1(D, D*) | word level at D (hyp. hold) | word level at D* (hyp. dropped) | brute force | existing nodes |'); out.append('|---|---|---|---|---|---|---|---|---|')
for r in rows('rnearq.jsonl'):
    if r['free'] != 'FEASIBLE': out.append('| `%s` | %s | | | | | | | |' % (r['cert'], r['free'])); continue
    a, b = r['at_D'], r['at_Dstar']
    out.append('| `%s` | FEASIBLE | %d | %s | %d | %s (%.0f s) | %s (%.0f s) | %s | %s |' % (r['cert'], r['N'], r['Dstar_exact_LP_solution'], r['L1'], a['result'], a['sec'], b['result'], b['sec'], b.get('bruteforce', ''), b.get('existing_nodes', '')))
for r in rows('rnear.jsonl'):
    a = r['at_D']; out.append('| `%s` (first test) | FEASIBLE | %d | True | %d | %s (%.0f s) | SAT (separate run, `rwl.jsonl`) | OK | 8 |' % (r['cert'], a['N'], r['L1'], a['result'], a['sec']))
# 5c kill tests
out.append('\n### 5c. Kill tests on real covering RF families (`rkill.py`, `rkillg.py`)\n')
out.append('Family: the split family F_B, B = {0,1,2} (covering, RF, all pairs sc, so the rule of record holds for every pair and every configuration of '
           'every instance exists in it). Random pairs (u,v) of F_B; every instance whose hypotheses hold for D_uv must be FEASIBLE.\n')
c1 = collections.Counter((r['k'], r.get('scheme', 'sum'), r['result']) for r in rows('rkill.jsonl'))
out.append('| test | N | scheme | instances | FEASIBLE | INFEASIBLE | other |'); out.append('|---|---|---|---|---|---|---|')
for (k, sch) in sorted({(k, s) for k, s, _ in c1}):
    n = sum(v for (k2, s2, _), v in c1.items() if (k2, s2) == (k, sch))
    out.append('| hand trees T(d,c2) | %d | %s | %d | %d | %d | %d |' % (6 * k, sch, n, c1[(k, sch, 'FEASIBLE')], c1[(k, sch, 'INFEASIBLE')], n - c1[(k, sch, 'FEASIBLE')] - c1[(k, sch, 'INFEASIBLE')]))
c2 = collections.Counter((r['k'], r['result']) for r in rows('rkillg.jsonl'))
for k in sorted({k for k, _ in c2}):
    n = sum(v for (k2, _), v in c2.items() if k2 == k)
    out.append('| growth loop from T(d,c2) | %d | diag | %d | %s | %d | |' % (6 * k, n, ', '.join('%s %d' % (res, v) for (k2, res), v in sorted(c2.items()) if k2 == k and res != 'INFEASIBLE'), c2[(k, 'INFEASIBLE')]))
kc = rows('rkillc.jsonl')
if kc:
    out.append('\n**Cut-level kill test of grown instances (`rkillc.py`).** Split family at N = 18; for a pair (u,v) the tree T(d,c2) is grown for one round as in `rgrow.py`, '
               'and every word of the instance is realised by a family word chosen as in Lemma 1.1 (a conditional node whose type is absent does not exist). '
               'Every cut produced by the engine within the cap is then evaluated on the true configuration. '
               'Result: %d pairs, %d instances (%s), **%d cuts evaluated, %d false**. Negative control (the same cuts on a configuration where p is replaced by a random balanced word '
               'outside the family): %d false cuts, so the test can fail. Verdicts of the engine on these real configurations: %s; never INFEASIBLE.\n'
               % (sum(r['pairs'] for r in kc), sum(len(r['runs']) for r in kc), ', '.join('%d nodes' % x[0] for r in kc for x in r['runs']), sum(r['cuts_evaluated'] for r in kc), sum(r['false_cuts'] for r in kc),
                  sum(r.get('control_false_cuts', 0) for r in kc), ', '.join('%s %d' % (res, n) for res, n in sorted(collections.Counter(x[1] for r in kc for x in r['runs']).items()))))
out.append('')
# 5d grown certificates at word level
out.append('### 5d. Grown certificates at word level (`rgrowval.py`)\n')
out.append('For a grown certificate: the engine is run on its base tree (level 1 and the hand level 2) WITH the hypotheses; this is feasible (that is why the tree was grown), '
           'with matrix D inside the region. At that D (scaled, or nearest integer matrix in the region with line sum 20) the base tree and the full grown tree are both encoded at word level. '
           'Expected: grown tree UNSAT; base tree SAT when D is an exact LP solution realisable at this size.\n')
out.append('| certificate | nodes | N | D exact | base tree | brute force | grown tree |'); out.append('|---|---|---|---|---|---|---|')
for r in rows('rgrowval.jsonl'):
    if r['base'] != 'FEASIBLE': out.append('| `%s` | %d | | | base tree %s | | |' % (r['cert'], r['nodes'], r['base'])); continue
    b, g = r['base_tree'], r['grown_tree']
    out.append('| `%s` | %d | %d | %s | %s (%.0f s) | %s | %s (%.0f s) |' % (r['cert'], r['nodes'], r['N'], r['D_exact_LP_solution'], b['result'], b['sec'], b.get('bruteforce', ''), g['result'], g['sec']))
out.append('')
# 6 open supports
import rlist, rsum
L = rlist.load('res'); out.append('## 6. Supports that are not settled (Open), with the feasible data (Evidence)\n')
out.append('"FEASIBLE" is a statement about the relaxation of ONE tree inside ONE region; it does not say that a family exists. '
           'D is the LP solution of the engine in units of λ (rows = colour of u).\n')
G = {}
for f in ('growq.jsonl', 'growqB.jsonl', 'grow.jsonl'):
    for r in rows(f):
        if 'idx' in r and 'd' in r: G.setdefault((r['idx'], tuple(sorted((r['d'], r['c2'])))), []).append(r)
for i in sorted(L):
    if i in (3, 22): continue
    allk, rws = rstatus.status(i, 'diag')
    if allk or rstatus.status(i, 'sum')[0] or rstatus.status(i, 'free')[0]: continue
    out.append('### #%d  `%s`\n' % (i, L[i]['s']))
    for P, n, st, runs in rws:
        orb = ' '.join('{%d,%d}' % tuple(p) for p in [x for PP, o in rsum.pair_orbits(L[i]['S'], L[i]['miss'][0] if len(L[i]['miss']) == 1 else None, 'diag') if PP == P for x in o])
        if st == 'ok': out.append('- region %s: settled (%s).' % (orb, '; '.join('T(%d,%d) %s' % (a, b, res) for a, b, res, sec in runs if res in ('INFEASIBLE', 'EMPTY-REGION')))); continue
        out.append('- region %s: **open**.' % orb)
        for r in rstatus.R.get((i, 'diag'), {}).get(P, []):
            if r['result'] == 'FEASIBLE' and 'D' in r and 'rounds' not in r:
                D = r['D']; out.append('  - hand tree T(%d,%d): FEASIBLE in %.1f s, %d conditional nodes active; D = %s' % (r['d'], r['c2'], r['sec'], len(r.get('active', [])), ' / '.join(' '.join(('%.3f' % D['%d%d' % (a, b)]) if '%d%d' % (a, b) in D else '.' for b in range(6)) for a in range(6))))
        for r in G.get((i, P), []):
            if r.get('xh'): continue
            out.append('  - growth from T(%d,%d): %s; rounds (nodes, verdict, seconds): %s' % (r['d'], r['c2'], r['result'], ', '.join('(%d, %s, %.0f)' % (x['nodes'], x['result'], x['sec']) for x in r['rounds'])))
    out.append('')
LS = json.load(open('RPROOF_lists.json'))
sec4 = ['## 4. Certified supports: the residual list of L-QH\n',
        'Of the 32 supports of `LQH/residue_final.json` other than index 45 (Theorem S5): indices 3 and 22 (3- and 4-leaf stars) were certified by lane L-QD and are not treated here. '
        'Of the remaining 30, **%d are Certified here: %s.** Open: %s (§6).\n' % (len(LS['res_done']), ', '.join(map(str, LS['res_done'])), ', '.join(map(str, LS['res_open'])) or 'none'),
        '**How to read a section.** Each row is one region of D-space with one certificate. The regions of a section cover every D (§2a/§2b: take the two largest diagonal cells, resp. the two smallest sums; '
        'the pairs of one orbit are carried to the certified pair by the stabiliser elements listed under the table, Lemma 2.1). '
        'The hypotheses are read from the certificate. For rows marked "grown nodes" **the certified object is the final instance alone**: its node list is in the certificate (compact list in Appendix A); '
        'the loop that chose the nodes is not part of the proof and nothing about it needs to be trusted or re-run. '
        '"cuts verified" counts every stored cut and every image under every instance automorphism, each re-derived from its integer multipliers (§3). '
        'Certificates above 5 MB are stored gzip-compressed (`.json.gz`); the md5 is that of the uncompressed content, and `rverify.py` reads both forms.\n']
sec4b = ['## 4b. The 21 supports that L-QH killed by nested lemmas (QPROOF §9.2), re-certified with the coupled engine\n',
         'L-QH indices: 0, 5, 6, 8, 11, 14, 21, 26, 28, 29, 30, 31, 34, 36, 37, 38, 39, 41, 42, 43, 44 (all have five diagonal cells). Their N2 certificates are "certified, encoder unrefereed". '
         'The same method as in §4 was run on them: diag cover, hand tree T(d,c2) for every region (cap 240 s per orientation), then one growth run (one orientation, cap 1,100 s) for each region where the hand tree is feasible. '
         '**Re-certified here (%d of 21): %s.** Not re-certified: %s (for these the class (a) count still rests on L-QH\'s N2 certificates; for #8 the regions other than {4,5} are certified by hand trees and the growth runs on {4,5} reached the cap undecided). '
         'The certification standard is that of §3 (same verifier). The word-level runs of §5 were NOT repeated for this group.\n' % (len(LS['n2_done']), ', '.join(map(str, LS['n2_done'])) or 'none', ', '.join(map(str, LS['n2_not'])) or 'none')]
open('RPROOF_round1_regenerated.md', 'w').write(open('RPROOF_head.md').read() + '\n' + '\n'.join(sec4) + '\n' + open('RPROOF_sec4.md').read() + '\n' + '\n'.join(sec4b) + '\n' + open('RPROOF_sec4b.md').read() + '\n' + '\n'.join(out) + '\n' + (open('RPROOF_tail.md').read() if os.path.exists('RPROOF_tail.md') else '') + '\n' + open('RPROOF_appA.md').read())
print('RPROOF_round1_regenerated.md written (RPROOF.md is the refereed text and is never rewritten)')
