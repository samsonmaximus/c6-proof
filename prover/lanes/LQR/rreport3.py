# rreport3.py (L-QR round 3): REPORT3.md = the hand-back report of round 3, from r3summary.json (written by rfinal3.py), the logs and REPORT3_body.md.
#   python3 rreport3.py        (run rfinal3.py first)
import json, os, re, hashlib, collections
import rstat3, rlist, rcover3
SCR = rstat3.SCR; L = rstat3.L; R = rstat3.recs(); SM = json.load(open('r3summary.json')); MAIN = [1055, 2001, 2004]
def jl(f):
    try: return [json.loads(l) for l in open(SCR + f).read().split('\n') if l.strip()]
    except FileNotFoundError: return []
def md5f(p): return hashlib.md5(open(p, 'rb').read()).hexdigest()
o = []; main = {int(k): v for k, v in SM['main'].items()}; t4 = {int(k): v for k, v in SM['t4'].items()}
cert4 = [i for i in sorted(t4) if t4[i][0]]
o.append('# L-QR round 3 final report: the region scan on class (b)\n')
o.append(open('r3rep_head.md').read().rstrip() + '\n')
o.append('Proof document: `prover/lanes/LQR/RPROOF3.md` (md5 %s). `RPROOF.md` (md5 %s) and `RPROOF2.md` (md5 %s) are untouched.\n' % (md5f('RPROOF3.md'), md5f('RPROOF.md'), md5f('RPROOF2.md')))
o.append('## 3. Certificates of record for the named supports (all in `LQR/certs/`; md5 of the uncompressed content)\n')
o.append('Every row: instance legal, CNF rebuilt from the definitions, every stored cut and every image under every instance automorphism re-derived from integer multipliers by `rverify.py` '
         '(md5 98cff4b91b6186ad6e0128f0367e96e6, unchanged since round 1), CaDiCaL `s UNSATISFIABLE`, drat-trim `s VERIFIED`, header = clause count of the file; or one verified cut with an empty clause. '
         'The cuts column is stored cuts / automorphisms / cuts verified.\n')
for i in MAIN:
    rows = [r for r in SM['rows'] if r['idx'] == i]
    if not rows: continue
    o.append('**%d %s `%s`: K(S) %s**\n' % (i, L[i].get('name', ''), L[i]['s'], 'Certified' if main[i]['closed'] else 'Open (%d of %d regions open)' % (main[i]['nopen'], main[i]['nreg'])))
    o.append('| region | instance | nodes | certificate | md5 | cuts | CNF header = file | verdict | engine s |\n|---|---|---|---|---|---|---|---|---|')
    for r in rows:
        emp = (r['result'] or '').startswith(('REGION EMPTY', 'INFEASIBLE BY ONE CUT'))
        o.append('| %s | %s | %d | `%s` | %s | %s / %s / %s | %s | %s | %.0f |' % (r['region'], r['instance'], r['nodes'], r['cert'], r['md5'], r['stored_cuts'], r['auts'], r['verified_cuts'], '—' if emp else '%s = %s' % (r['header'], r['file_clauses']),
                 'not verified' if not r['result'] else ('empty clause (region has no D or dies by one cut)' if emp else '%s / %s' % (r['result'].replace('s ', ''), (r['check'] or '').replace('s ', ''))), r['engine_sec']))
    if main[i]['closed']:
        cov = rcover3.cover(i); o.append('\nCover from the certificate files alone (`rcover3.py`): %d of %d pairs of active colours covered; |Stab(S)| = %d.\n' % (sum(1 for P, f in cov[1] if f), len(cov[1]), cov[2]))
    else: o.append('')
o.append('## 4. Target 4: classes of L-QC\'s residue of shape {4,1,1}, {4,2} and the stars with centre (%d classes not killed by L-QC\'s sample)\n' % len(t4))
o.append('| class | shape | regions | empty | closed by L1 in the region | closed by another tree | open | open ones scanned with single-first-word trees | K(S) |\n|---|---|---|---|---|---|---|---|---|')
for i in sorted(t4):
    ok, n, ne, nl1, no, nopen, nscan = t4[i]; fr = [r for r in R if r['idx'] == i and r['region'] == 'free' and r['result'] == 'INFEASIBLE']
    o.append('| %d | %s | %d | %d | %d | %d | %d | %d | %s |' % (i - 100000, L[i].get('shape', ''), n, ne, nl1, no, nopen, nscan, ('**Certified**' + (' (one hypothesis-free certificate: %s)' % rstat3.fw(fr[0]['first']) if fr else '')) if ok else 'Open'))
o.append('\n**Fall to the scan: %d of %d classes** (%s).\n' % (len(cert4), len(t4), ', '.join(str(i - 100000) for i in cert4) or 'none'))
rows4 = [r for r in SM['rows'] if r['idx'] >= 100000 and r['nodes'] > 2]
if rows4:
    o.append('Non-trivial certificates of target 4 (all verified as above unless marked):\n')
    o.append('| class | region | instance | nodes | certificate | md5 | cuts | CNF header = file | verdict | engine s |\n|---|---|---|---|---|---|---|---|---|---|')
    seen = set()
    for r in rows4:
        if r['cert'] in seen: continue
        seen.add(r['cert']); emp = (r['result'] or '').startswith(('REGION EMPTY', 'INFEASIBLE BY ONE CUT'))
        o.append('| %d | %s | %s | %d | `%s` | %s | %s / %s / %s | %s | %s | %.0f |' % (r['idx'] - 100000, r['region'], r['instance'], r['nodes'], r['cert'], r['md5'], r['stored_cuts'], r['auts'], r['verified_cuts'], '—' if emp else '%s = %s' % (r['header'], r['file_clauses']),
                 'not verified' if not r['result'] else ('empty clause' if emp else '%s / %s' % (r['result'].replace('s ', ''), (r['check'] or '').replace('s ', ''))), r['engine_sec']))
    o.append('')
ne = sum(1 for r in R if r.get('cert') and '_l2none_' in r['tag']); RVn = {r['cert'] for r in jl('rv.jsonl')}
o.append('Empty regions: %d one-cut certificates (depth-1 instance, empty clause) were written for the regions of these classes and of the named supports; %d of them are verified by `rverify.py`.\n'
         % (ne, sum(1 for r in R if r.get('cert') and '_l2none_' in r['tag'] and os.path.basename(r['cert']) in RVn)))
o.append('## 5. Validation (Evidence; small N; nothing here is a statement for all N)\n')
names = {r['cert'].replace('.gz', '') for r in SM['rows'] if r['nodes'] > 2}
rv = [r for r in jl('rval.jsonl') if r['cert'].replace('.gz', '') in names]
if rv: o.append('- **Word level at random hypothesis-satisfying D** (`rval.py`): %d certificates, %d instances, N = %d to %d: %d UNSAT, %d SAT.' % (len({r['cert'] for r in rv}), len(rv), min(r['N'] for r in rv), max(r['N'] for r in rv),
               sum(1 for r in rv if r['result'] == 'UNSAT'), sum(1 for r in rv if r['result'] == 'SAT')))
w = jl('rwl3.jsonl'); wc = [r for r in w if 'cert_tree' in r]
if wc: o.append('- **Word level at the feasible D of a tree that stayed FEASIBLE in the region, against the certified tree** (`rwl3.py cert=`): %d regions, N = %s. The FEASIBLE tree: %s. The certified tree at the same D: %s.'
                % (len(wc), ', '.join(str(r['N']) for r in wc), ', '.join('%s %d' % kv for kv in sorted(collections.Counter(r['tree']['result'] for r in wc).items())), ', '.join('%s %d' % kv for kv in sorted(collections.Counter(r['cert_tree']['result'] for r in wc).items()))))
k3 = jl('rkill3.jsonl')
if k3:
    c = collections.Counter(r['result'] for r in k3)
    o.append('- **Kill test of the new tree families** (`rkill3.py`): split family F_B (covering, RF), random pairs, hypotheses = H_diag of the two largest diagonal cells; trees T^c(a,c), T*(a,c) for every (a,c), and L1: '
             '%d pairs (N = %s), %d instances: %s; INFEASIBLE %d (an INFEASIBLE answer would be a soundness bug).' % (len({(r['k'], r['pair']) for r in k3}), ', '.join(sorted({str(6 * r['k']) for r in k3}, key=int)), len(k3), ', '.join('%s %d' % kv for kv in sorted(c.items())), c.get('INFEASIBLE', 0)))
xv = {}
if os.path.exists(SCR + 'xv.log'):
    for l in open(SCR + 'xv.log'):
        m = re.match(r'(b\S+) (\{.*\})\s*$', l.strip())
        if m:
            try: xv[m.group(1)] = json.loads(m.group(2))
            except Exception: pass
if xv:
    good = sorted(n for n, r in xv.items() if r.get('result') == 's UNSATISFIABLE' and r.get('check') == 's VERIFIED')
    o.append("- **Second verifier** (L-QD's `dqverify.py`, no code shared with `rverify.py`): %d round-3 certificates submitted, %d accepted (UNSAT + drat-trim VERIFIED): %s." % (len(xv), len(good), ', '.join('`%s`' % n for n in good)))
o.append('')
o.append(open('r3rep_tail.md').read().rstrip() + '\n')
txt = '\n'.join(o); open('REPORT3.md', 'w').write(txt); print('REPORT3.md', len(txt), 'bytes')
