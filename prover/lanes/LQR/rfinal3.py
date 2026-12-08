# rfinal3.py (L-QR round 3): assemble RPROOF3.md.  Never writes RPROOF.md or RPROOF2.md.
#   RPROOF3.md = RPROOF3_head.md + generated sections (tables from the certificate files, the verification log and the scan log) + RPROOF3_tail.md.
#   python3 rfinal3.py
import json, os, re, sys, hashlib, collections
import rstat3, rlist, rsum, rtree, rcert, rcover3, dq
SCR = rstat3.SCR; L = rstat3.L; R = rstat3.recs(); MAIN = [1055, 2001, 2004]; T4 = sorted(i for i in L if i >= 100000 and not L[i]['lqc_killed'])
def jl(f):
    try: return [json.loads(l) for l in open(SCR + f).read().split('\n') if l.strip()]
    except FileNotFoundError: return []
RV = {}
for r in jl('rv.jsonl'): RV[(r['cert'], r['cert_md5'])] = r
def Dstr(D): return ' / '.join(' '.join(('%.3f' % D['%d%d' % (a, b)]) if '%d%d' % (a, b) in D else '.' for b in range(6)) for a in range(6))
def defect(D): return 6 - max(sum(v for k, v in D.items() if (int(k[0]), int(k[1])) in M) for M in dq.MASKS)
def hyp_str(co):
    return '%s ≥ %s' % (' + '.join('D(%d,%d)' % tuple(s) for s, x in co if x > 0), ' + '.join('D(%d,%d)' % tuple(s) for s, x in co if x < 0))
def good(v):
    if not v: return False
    if v['result'].startswith(('REGION EMPTY', 'INFEASIBLE BY ONE CUT')): return v['cuts_verified_from_multipliers'] >= 1
    return v['result'] == 's UNSATISFIABLE' and v['check'] == 's VERIFIED' and v['header_ok'] and v['header'].split()[-1] == str(v['file_clauses'])
def stored(c): return os.path.basename(c) if os.path.exists(c) else os.path.basename(c) + '.gz'
def design(r):
    s = rstat3.fw(r['first'])
    if r.get('grown'): s += '; grown to %d nodes' % r['nodes']
    return s
def family(r):
    f = r['first']
    if len(f) > 3: return re.sub(r' \(all \d+ first words[^)]*\)', '', rstat3.fw(f))
    a, b, c, X = f[0]
    if X is None or '_l2none_' in r['tag']: return 'single first word, no conditional words'
    if a != b: return 'off-diagonal first word'
    if X and X[0] == -1: return 'T^pin' if sorted(X[1:]) == sorted(rlist.pinned(L[r['idx']]['S'])) else 'T^c' if X[1:] == [c] else 'T^{ac}' if sorted(X[1:]) == sorted([a, c]) else 'T^pin'
    return 'T*' if X == [] else 'T' if sorted(X) == sorted([a, c]) else 'T°'
GROWN = []; SUMROWS = []
def certrow(r, label):
    c = r['cert']; md5 = rcert.md5(c); v = RV.get((rcert.name(c), md5)); J = rcert.load(c); hy = '; '.join(hyp_str(co) for co, ka in J['hyps']) or 'none'
    if r.get('grown'): GROWN.append((stored(c), J, r))
    SUMROWS.append(dict(idx=r['idx'], region=label, instance=design(r), nodes=len(J['nodes']), cert=stored(c), md5=md5, engine_sec=r.get('total_sec') or r['sec'], stored_cuts=v['stored_cuts'] if v else None, auts=v['automorphisms'] if v else None,
                        verified_cuts=v['cuts_verified_from_multipliers'] if v else None, header=v['header'] if v else None, file_clauses=v['file_clauses'] if v else None, result=v['result'] if v else None, check=v['check'] if v else None, good=good(v), xh=r['xh']))
    if not v: return '| %s | %s | %s (%d nodes) | `%s` | `%s` | | | | **not verified** | |' % (label, hy, design(r), len(J['nodes']), stored(c), md5), False
    cuts = '%d / %d / %d' % (v['stored_cuts'], v['automorphisms'], v['cuts_verified_from_multipliers'])
    if v['result'].startswith(('REGION EMPTY', 'INFEASIBLE BY ONE CUT')):
        return '| %s | %s | %s (%d nodes) | `%s` | `%s` | %s | — | — | one verified cut with EMPTY clause | not needed |' % (label, hy, design(r), len(J['nodes']), stored(c), md5, cuts), good(v)
    return '| %s | %s | %s (%d nodes) | `%s` | `%s` | %s | `%s` = %d | `%s` | %s | %s |' % (label, hy, design(r), len(J['nodes']), stored(c), md5, cuts, v['header'], v['file_clauses'], v['cnf_md5'], v['result'], v['check']), good(v)
HDR = '| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header = clauses in file | CNF md5 | CaDiCaL | drat-trim |\n|---|---|---|---|---|---|---|---|---|---|'
def lab(orb): return ' '.join('{%d,%d}' % tuple(p) for p in orb)
def support_section(i, full=True):
    e = L[i]; S = e['S']; ok, rows, free = rstat3.status(i, 'act', R); out = []; allcert = True; nopen = 0
    out.append('### %d  %s  `%s`  (%d cells; pinned colours: %s; |Stab(S)| = %d)\n' % (i, e.get('name', ''), e['s'], e['cells'], ', '.join(map(str, rlist.pinned(S))) or 'none', len(rtree.stab(S))))
    out.append(HDR)
    for r in free:
        line, g = certrow(r, 'all D (no hypothesis)'); out.append(line); allcert &= g
    openrows = []
    for P, orb, okr, other in rows:
        if okr:
            line, g = certrow(okr[0], lab(orb)); out.append(line); allcert &= g
            for x in okr[1:]: out.append(certrow(x, lab(orb) + ' (second certificate)')[0])
        elif not free: out.append('| %s | | | | | | | | **open** | |' % lab(orb)); nopen += 1; openrows.append((P, orb, other))
    closed = (ok and allcert); cov = None
    if closed and not free:
        cov = rcover3.cover(i)
        out.append('\nCover re-derived from the certificate files alone (`rcover3.py`): %d of %d pairs of active colours covered.' % (sum(1 for P, f in cov[1] if f), len(cov[1])))
        out.append('\n| pair | covered by | π | swap | split form h (first certificate for h ≥ 0, second for −h ≥ 0) |\n|---|---|---|---|---|')
        for P, f in cov[1]: out.append('| {%d,%d} | %s | %s | %s | %s |' % (P[0], P[1], ' and '.join('`%s`' % n for n in f['certs']), f['pi'], f['sw'] if isinstance(f['sw'], str) else ('yes' if f['sw'] else 'no'), f.get('h', '')) if f else '| {%d,%d} | **not covered** | | | |' % P)
        closed = closed and cov[0]
    out.append('\nResult: %s\n' % ('**K(S) Certified.**' if closed else '**K(S) Open**: %d of %d regions open; K(S | region) is Certified for the regions with a verified certificate above.' % (nopen, len(rows))))
    if full and openrows:
        out.append('Engine answers in the open regions (Evidence; FEASIBLE and UNKNOWN are answers about one instance, not about families). "active" = conditional nodes whose trigger type is present; '
                   '"defect" = 6 − largest mass of D inside one sc mask (units of λ); D in units of λ, rows = colour of u.\n')
        out.append('| region | instance | nodes | engine | seconds | cuts | active | defect | D (FEASIBLE: the solution; growth: the last feasible round) |\n|---|---|---|---|---|---|---|---|---|')
        for P, orb, other in openrows:
            d1 = [r for r in other if '_l2none_' in r['tag']]; c = collections.Counter(r['result'] for r in d1)
            if d1: out.append('| %s | each single first word (a,b)→c without conditional words, one per orbit: %d instances | 2 | %s | | | | | |' % (lab(orb), len(d1), ', '.join('%s %d' % kv for kv in sorted(c.items()))))
            for r in other:
                if '_l2none_' in r['tag']: continue
                D = r.get('D') or r.get('lastD')
                out.append('| %s | %s | %s | %s | %.0f | %s | %s | %s | %s |' % (lab(orb), design(r) + (' + ' + r['xh'].replace('<=', ' ≤ ') if r['xh'] != '-' else ''), r.get('nodes') or '', r['result'], r.get('total_sec') or r['sec'], r.get('cuts') or '',
                           len(r['active']) if 'active' in r else '', ('%.2f' % defect(D)) if D else '', Dstr(D) if D else ''))
        out.append('')
    oth = [r for r in R if r['idx'] == i and not r['region'].startswith('act:') and not (r['region'] == 'free' and r['xh'] == '-')]
    if full and oth:
        out.append('Runs in other regions (Evidence unless a certificate is named). ord:wxyz = D(w,w) ≥ D(x,x) ≥ D(y,y) ≥ D(z,z); "free + h" = the single hypothesis h.\n')
        out.append('| region | extra hypothesis | tree family | instances by answer | seconds (largest) | certificate |\n|---|---|---|---|---|---|'); g = collections.OrderedDict()
        for r in oth: g.setdefault((r['region'], r['xh'], family(r)), {})[r['tag']] = r
        for (reg, xh, fam), d in g.items():
            rs = list(d.values()); c = collections.Counter(r['result'] for r in rs)
            out.append('| %s | %s | %s | %s | %.0f | %s |' % (reg, xh.replace('<=', ' ≤ ') if xh != '-' else '', fam, ', '.join('%s %d' % kv for kv in sorted(c.items())), max(r.get('total_sec') or r['sec'] for r in rs), ', '.join('`%s`' % stored(r['cert']) for r in rs if r.get('cert'))))
        out.append('')
    return closed, nopen, len(rows), '\n'.join(out)
out = [open('RPROOF3_head.md').read().rstrip() + '\n']
secs = {i: support_section(i) for i in MAIN}
out.append('## 3. Results for the three named supports\n')
out.append('| support | pattern | K(S) | regions (orbits of pairs of active colours) | open regions |\n|---|---|---|---|---|')
for i in MAIN: out.append('| %d %s | `%s` | %s | %d | %d |' % (i, L[i].get('name', ''), L[i]['s'], '**Certified**' if secs[i][0] else '**Open**', secs[i][2], secs[i][1]))
out.append('')
for i in MAIN: out.append(secs[i][3])
# ---- target 4
out.append('## 4. The classes of L-QC\'s depth-1 residue of shape {4,1,1}, {4,2} and the stars with centre\n')
out.append('Source: `LQC/residue_depth1_feasible.json` (keys 100000 + class number); the %d classes of these shapes that L-QC\'s depth-2 sample had not killed.\n' % len(T4))
out.append('| class | shape | pattern | regions | empty (one-cut certificate) | closed by L1 inside the region | closed by another design | open | of the open ones, scanned with single-first-word trees | K(S) |\n|---|---|---|---|---|---|---|---|---|---|')
t4 = {}
for i in T4:
    ok, rows, free = rstat3.status(i, 'act', R); ne = nl1 = no = nopen = nscan = 0; allcert = True
    for P, orb, okr, other in rows:
        if not okr:
            nopen += 1; nscan += any(len(r['first']) == 1 and r['first'][0][3] and '_l2none_' not in r['tag'] for r in other); continue
        r = okr[0]; v = RV.get((rcert.name(r['cert']), rcert.md5(r['cert']))); allcert &= good(v)
        if '_l2none_' in r['tag']: ne += 1
        elif r['tag'].endswith('_L1'): nl1 += 1
        else: no += 1
    t4[i] = (ok and allcert, len(rows), ne, nl1, no, nopen, nscan)
    out.append('| %d | %s | `%s` | %d | %d | %d | %d | %d | %d | %s |' % (i - 100000, L[i].get('shape', ''), L[i]['s'], len(rows), ne, nl1, no, nopen, nscan, '**Certified**' if ok and allcert else ('closed by the engine, not all verified' if ok else 'Open')))
out.append('\nCertified: %d of %d classes (%s).\n' % (sum(1 for v in t4.values() if v[0]), len(T4), ', '.join(str(i - 100000) for i in T4 if t4[i][0]) or 'none'))
for i in T4:
    if t4[i][0] or any(r['idx'] == i and r.get('cert') and '_l2none_' not in r['tag'] for r in R): out.append(support_section(i, full=False)[3])
out.append('### Engine answers in the open regions of these classes (Evidence)\n')
out.append('One row per region and tree family: number of instances (one per orbit of first words under the stabiliser of the region) by answer. For the all-first-words designs the row gives the '
           'answer, the seconds and, if FEASIBLE, D (units of λ) and its defect. Regions of the {4,2} classes other than those listed were not run beyond the emptiness check.\n')
out.append('| class | region | tree family | instances by answer | seconds (largest) | defect | D |\n|---|---|---|---|---|---|---|')
for i in T4:
    ok, rows, free = rstat3.status(i, 'act', R)
    if free: continue
    for P, orb, okr, other in rows:
        if okr: continue
        fams = collections.OrderedDict()
        for r in other:
            if '_l2none_' in r['tag']: continue                                    # the emptiness check
            fams.setdefault(family(r), {})[r['tag']] = r                           # last record per tag
        for f, d in fams.items():
            rs = list(d.values()); c = collections.Counter(r['result'] for r in rs); D = rs[-1].get('D') if len(rs) == 1 else None
            out.append('| %d | %s | %s | %s | %.0f | %s | %s |' % (i - 100000, lab(orb), f, ', '.join('%s %d' % kv for kv in sorted(c.items())), max(r.get('total_sec') or r['sec'] for r in rs), ('%.2f' % defect(D)) if D else '', Dstr(D) if D else ''))
fr = [r for r in R if r['region'] == 'free']
if fr:
    c = collections.Counter((r['idx'], r['result']) for r in fr)
    out.append('\nHypothesis-free 4-node trees T°(a,c) on the {4,1,1} classes (one per orbit of first words): ' + '; '.join('class %d: %s' % (i - 100000, ', '.join('%s %d' % (res, n) for (j, res), n in sorted(c.items()) if j == i)) for i in sorted({r['idx'] for r in fr})) + '.\n')
# ---- word level
w = jl('rwl3.jsonl')
if w:
    out.append('## 5. Word level at the feasible D of instances that stayed FEASIBLE (`rwl3.py`; Evidence, small N)\n')
    out.append('D = the LP solution made integral (line sum k, N = 6k; "exact" = the LP solution scaled, otherwise the nearest integer matrix in the region). SAT = actual words realising the whole '
               'instance exist at this D and N (model brute-force checked: balance, D, requirements, RF and the rule of record inside every node).\n')
    out.append('| support | region | instance that stayed FEASIBLE | nodes | N | exact | D | word level | seconds | brute force | certified tree of the region at the same D |\n|---|---|---|---|---|---|---|---|---|---|---|')
    for r in w:
        t = r['tree']; c = r.get('cert_tree'); out.append('| %d | %s | %s | %d | %d | %s | %s | %s | %s | %s | %s |' % (r['idx'], r['region'], rstat3.fw(r['first']), r['nodes'], r['N'], r['D_exact'], ' / '.join(' '.join(map(str, row)) for row in r['D']), t['result'], t.get('sec', ''), t.get('bruteforce', ''), ('`%s`: %s (%s s)' % (r['cert'], c['result'], c.get('sec'))) if c else ''))
    out.append('')
if os.path.exists('RPROOF3_open.md'): out.append(open('RPROOF3_open.md').read().rstrip() + '\n')
if os.path.exists('RPROOF3_tail.md'): out.append(open('RPROOF3_tail.md').read().rstrip() + '\n')
if GROWN:
    out.append('## Appendix A. Node lists of the grown instances\n'); seen = set()
    for name, J, r in GROWN:
        if name in seen: continue
        seen.add(name); out.append('- `%s` (%d nodes). Nodes as `parent:type>colour` (type = colours of the words of the parent node on the row; node 0 = (u,v)): %s' % (name, len(J['nodes']),
                   ' '.join('%d:%s>%d' % (n['parents'][0], ''.join(map(str, n['req'][:-1])), n['req'][-1]) for n in J['nodes'][1:])))
txt = '\n'.join(out); open('RPROOF3.md', 'w').write(txt)
json.dump(dict(rows=SUMROWS, main={i: dict(closed=secs[i][0], nopen=secs[i][1], nreg=secs[i][2]) for i in MAIN}, t4={i: t4[i] for i in T4}), open('r3summary.json', 'w'))
print('RPROOF3.md', len(txt), 'bytes;', {i: secs[i][0] for i in MAIN}, 'T4 certified', sum(1 for v in t4.values() if v[0]), 'of', len(T4))
