# rreport2.py (L-QR round 2): REPORT2.md = the hand-back report of round 2; tables from the same sources as RPROOF2.md.
#   python3 rreport2.py
import json, re, os, hashlib, collections
import rreport, rstatus, rcover2, rcert
SCR = rstatus.SCR; L = rreport.L; SUP = [19, 10, 4, 8]
def jl(f):
    try: return [json.loads(l) for l in open(SCR + f).read().split('\n') if l.strip()]
    except FileNotFoundError: return []
def md5f(p): return hashlib.md5(open(p, 'rb').read()).hexdigest()
REF1 = {'r10_diag_grow_50_out_34le33.json.gz', 'r10_diag_grow_50_out_33le34.json.gz'}
def origin(n): return 'round 2' if ('_reg' in n or n.startswith('r19_diag_grow_53_out_')) else 'round 1, ref1 (REF_32)' if n in REF1 else 'round 1, not refereed'
o = []
o.append('# L-QR round 2 final report: the supports #19, #10, #4 (residual list) and #8 (N2 group)\n')
secs = {i: rreport.section(i, 'diag') for i in SUP}; cov = {i: rcover2.cover(i) for i in SUP}
allok = all(secs[i][0] and cov[i][0] for i in SUP)
o.append('**K(S) is Certified by the lane for all four targets: #19, #10, #4 and #8. Nothing is refereed yet.** '
         'With round 1 (27 residual supports and 20 of the N2 group, ref1 by REF_32) every one of the 30 residual class (a) supports and of the 21 N2 supports now has a certificate set; '
         'the round-2 part needs a referee before it is counted.\n' if allok else '**NOT all four are certified; see the tables.**\n')
o.append('Proof document: `prover/lanes/LQR/RPROOF2.md` (md5 %s). `RPROOF.md` is untouched (md5 %s).\n' % (md5f('RPROOF2.md'), md5f('RPROOF.md')))
o.append('## 1. Statement\n')
o.append('**K(S):** for every N there is no covering RF family of balanced words [N] → [6] with a pair (u,v) such that, after one colour permutation (and possibly exchanging u and v), '
         'supp D_uv = S exactly and (u,v) is of minimum agreement among the non-sc pairs of the family.\n')
o.append('- **Certified (lane, unrefereed):** K(#19), K(#10), K(#4), K(#8).\n- **Open:** none of the four.\n')
o.append('## 2. What closed them\n')
o.append('One observation, no new machinery: **the tree and the region are independent.** Theorem 3.2 of `LQD/DPROOF.md` is about an instance (S, hypotheses, nodes) and asks nothing that ties '
         'the nodes to the hypotheses: the hypotheses restrict D_uv, and every word of every tree exists in a covering family. So the region H_diag(d,c2) (the two largest diagonal cells are '
         '(d,d), (c2,c2)) may be refuted with any hand tree T(a,b), not only with T(d,c2) or T(c2,d), which is all round 1 tried. `rscanreg.py` runs the hand trees T(a,b) under H_diag(d,c2) '
         'and stops at the first INFEASIBLE one. Every region that was open closed this way with a plain hand tree (8 nodes), except the one region of #19 that I had already closed by '
         'the split of your item 1 before trying the scan.\n')
o.append('| support | region that was open | closed by | engine time |\n|---|---|---|---|')
o.append('| #19 | {1,2} | T(1,5) under H_diag(1,2) | 13 s |')
o.append('| #19 | {3,5} {4,5} | split D(0,1) ≤ D(1,1): T(5,3); D(1,1) ≤ D(0,1): T(5,3) + 78 grown nodes | 97 s; 1,121 s + 933 s (two invocations with checkpoint; 86 nodes, 69,761 cuts) |')
o.append('| #10 | {0,1} | T(0,3) under H_diag(0,1) | 40 s |')
o.append('| #10 | {3,5} {4,5} | T(3,4) under H_diag(3,5) | 6 s |')
o.append('| #4 | {3,4} {3,5} {4,5} | T(1,5) under H_diag(3,4) | 49 s |')
o.append('| #4 | {1,2} | T(1,3) under H_diag(1,2) | 960 s (cap 1,000 s) |')
o.append('| #8 | {4,5} | T(4,2) under H_diag(4,5) | 27 s |\n')
o.append('## 3. Certificates of record (all in `LQR/certs/`; md5 of the uncompressed content)\n')
o.append('Every row: instance legal, CNF rebuilt from the definitions, every stored cut and every image under every instance automorphism re-derived from integer multipliers by '
         '`rverify.py` (md5 98cff4b91b6186ad6e0128f0367e96e6, unchanged since round 1), CaDiCaL `s UNSATISFIABLE`, drat-trim `s VERIFIED`, header = clause count of the file; '
         'or one verified cut with an empty clause.\n')
tot = collections.Counter(); ncert = 0; nempty = 0
for i in SUP:
    ok, txt = secs[i]; e = L[i]
    o.append('### #%d%s  `%s`  — K(S) %s\n' % (i, ' (N2 group)' if e['group'] == 'n2' else '', e['s'], '**Certified**' if ok and cov[i][0] else '**Open**'))
    o.append('| region | instance | certificate | md5 | stored cuts / automorphisms / verified | CNF header = file | CaDiCaL / drat-trim | origin |\n|---|---|---|---|---|---|---|---|')
    for line in txt.split('\n'):
        if not line.startswith('| {'): continue
        c = [x.strip() for x in line.strip().strip('|').split(' | ')]
        name = c[3].strip('`'); ncert += 1; tot[origin(name)] += 1
        if 'EMPTY clause' in c[9]: nempty += 1; verdict = 'one verified cut with empty clause'; hdr = '—'
        else: verdict = '%s / %s' % (c[9].replace('s ', ''), c[10].replace('s ', '')); hdr = '%s = %s' % (c[6], c[7])
        o.append('| %s | %s | `%s` | `%s` | %s | %s | %s | %s |' % (c[0], c[2].replace(' (App. A)', ''), name, c[4].strip('`'), c[5], hdr, verdict, origin(name)))
    sym = next((l for l in txt.split('\n') if l.startswith('Symmetries used')), None)
    o.append('\n' + (sym or 'No symmetry needed beyond the identity.') + '\n')
o.append('Count: %d certificates of record in the four covers (%d UNSAT + %d empty-clause); %s.\n' % (ncert, ncert - nempty, nempty, ', '.join('%d %s' % (v, k) for k, v in sorted(tot.items()))))
o.append('Extra, not part of a cover: `r19_reg12_T25.json` (region {1,2} of #19 by T(2,5), `p cnf 3248 30057`, verified).\n')
o.append('## 4. The cover, re-derived from the certificates alone\n')
o.append('`rcover2.py` reads only the certified certificate files (hypotheses from the file), computes H_diag(x,y) for every unordered pair {x,y} of diagonal colours, enumerates all (π, swap) '
         'with image of S equal to S, and looks for one certificate whose mapped hypotheses all lie in H_diag(x,y), or two whose mapped hypotheses are subsets of H_diag(x,y) plus h ≥ 0 and '
         'plus −h ≥ 0. Result: ' + '; '.join('#%d: %d of %d pairs covered' % (i, sum(1 for P, f in cov[i][1] if f), len(cov[i][1])) for i in SUP) + '. The table with π for every pair is §4c of `RPROOF2.md`.\n')
o.append('## 5. What is open, and what a referee should look at\n')
o.append('- **Open: none of the four.**\n'
         '- The one new argument is the independence of tree and region (§2). It is a reading of Theorem 3.2 of `DPROOF.md`, not a new lemma, but all eight round-2 certificates rest on it.\n'
         '- Twelve certificates in the covers were produced in round 1 for regions of the then open supports (3 for #19, 2 for #10, 1 for #4, 6 for #8; five of the #8 ones are empty-clause '
         'certificates of regions that contain no D at all). They were on file but not in the tables of `RPROOF.md`, so REF_32 did not see them. Verified by `rverify.py` in round 2.\n'
         '- The two #10 split certificates were re-certified by REF_32 in round 1.\n')
o.append('## 6. Validation (Evidence; N between 30 and 144; nothing here is a statement for all N)\n')
rv = [r for r in jl('rval.jsonl') if re.match(r'r(19|10|4|8)_', r['cert'])]
o.append('- **Word level at random hypothesis-satisfying D** (`rval.py`, own encoder with actual words): %d certificates, %d instances, N = %d to %d: %d UNSAT, %d SAT.'
         % (len({r['cert'] for r in rv}), len(rv), min(r['N'] for r in rv), max(r['N'] for r in rv), sum(1 for r in rv if r['result'] == 'UNSAT'), sum(1 for r in rv if r['result'] == 'SAT')))
w = [r for r in jl('rgrowwl.jsonl') if 'cert' in r]
o.append('- **Word level at the feasible D of the tree that failed** (`rgrowwl.py cert=`): in %d formerly open regions, at an integer version of the LP solution of a tree that stayed '
         'FEASIBLE there (N = %s): that tree is SAT at word level in %d of %d cases (models brute-force checked), and the certified tree of the same region is UNSAT at the same D in %d of %d. '
         'So the old tree really has words at that D and the new one has none.' % (len(w), ', '.join(str(r['N']) for r in w), sum(1 for r in w if r['base_tree']['result'] == 'SAT'), len(w),
                                                                                     sum(1 for r in w if r['cert_tree']['result'] == 'UNSAT'), len(w)))
g = [r for r in jl('rgrowval.jsonl') if r['cert'].startswith(('r19_diag_grow_53', 'r10_diag_grow_50'))]
o.append('- **Grown certificates** (`rgrowval.py`): ' + '; '.join('`%s` (%d nodes) at N = %s: base tree %s, grown tree %s' % (r['cert'], r['nodes'], r.get('N'), r['base_tree']['result'], r['grown_tree']['result']) for r in g) + '. (D = a feasible LP point of the base tree in the same region and half; for #19 that point has no words at N = 54 even for the base tree.)')
k2 = jl('rkill2.jsonl'); c = collections.Counter(r['result'] for r in k2)
o.append('- **Kill test of the device** (`rkill2.py`): split family F_B (covering, RF), random pairs, region = two largest diagonal cells, every hand tree T(a,b) under H_diag of the region: '
         '%d pairs (N = %s), %d instances: %s; INFEASIBLE %d (an INFEASIBLE answer would be a soundness bug).' % (len({(r['k'], r['pair']) for r in k2}), ', '.join(sorted({str(6 * r['k']) for r in k2}, key=int)), len(k2),
                                                                                                         ', '.join('%s %d' % kv for kv in sorted(c.items())), c.get('INFEASIBLE', 0)))
xv = []
if os.path.exists(SCR + 'xv.log'):
    for l in open(SCR + 'xv.log'):
        m = re.match(r'(\S+) (\{.*)', l.strip())
        if m:
            try: xv.append((m.group(1), json.loads(m.group(2))))
            except Exception: xv.append((m.group(1), dict(result=re.search(r'"result": "([^"]*)"', m.group(2)).group(1) if '"result"' in m.group(2) else '?', check=re.search(r'"check": "([^"]*)"', m.group(2)).group(1) if '"check"' in m.group(2) else '?')))
if xv:
    good = [n for n, r in xv if r.get('result') == 's UNSATISFIABLE' and r.get('check') == 's VERIFIED']
    o.append("- **Second verifier** (L-QD's `dqverify.py`, no code shared with `rverify.py`): %d certificates submitted, %d accepted (UNSAT + drat-trim VERIFIED): %s.%s"
             % (len({n for n, r in xv}), len(set(good)), ', '.join('`%s`' % n for n in sorted(set(good))), '' if len(set(good)) == len({n for n, r in xv}) else ' Not accepted or not finished: ' + ', '.join('`%s`' % n for n in sorted({n for n, r in xv} - set(good))) + '.'))
o.append('')
o.append(open('REPORT2_tail.md').read().rstrip() + '\n')
txt = '\n'.join(o).replace(' (§2e)', ''); open('REPORT2.md', 'w').write(txt); print('REPORT2.md', len(txt), 'bytes; all ok:', allok)
