# rreport.py (L-QR): section 4 of RPROOF.md from the certificate files and the verification records.
#   One table row per region: region (orbit of colour pairs), symmetry, hypotheses (read from the certificate), instance, certificate file,
#   md5 of the uncompressed certificate, cuts, CNF header / clause count of the file / md5, CaDiCaL and drat-trim verdicts.
import json, os, sys, hashlib
import rlist, rsum, rstatus, rcert, rtree
SCR = rstatus.SCR; L = rlist.load('all'); RV = {}
for f in ('rv.jsonl', 'rv_gz.jsonl'):
    if os.path.exists(SCR + f):
        for l in open(SCR + f):
            r = json.loads(l); RV[(r['cert'], r['cert_md5'])] = r
def hyp_str(co):
    neg = ' + '.join('D(%d,%d)' % tuple(s) for s, x in co if x < 0); pos = ' + '.join('D(%d,%d)' % tuple(s) for s, x in co if x > 0); return '%s ≥ %s' % (pos, neg)
def stored(c): return os.path.basename(c) if os.path.exists(c) else os.path.basename(c) + '.gz'
def symline(S, rep, orb):
    """for every pair of the orbit other than rep: one stabiliser element (pi, swap) carrying rep to it."""
    G = rtree.stab(S); out = []
    for p in orb:
        p = tuple(p)
        if p == tuple(sorted(rep)): continue
        pi, sw = next((pi, sw) for pi, sw in G if tuple(sorted((pi[rep[0]], pi[rep[1]]))) == p)
        out.append('{%d,%d} = π{%d,%d}, π = %s%s' % (p[0], p[1], rep[0], rep[1], ''.join(map(str, pi)), ' with u ↔ v' if sw else ''))
    return out
GROWN = []
def row(e, r, scheme, label, cert_ok):
    c = r['cert']; md5 = rcert.md5(c); v = RV.get((os.path.basename(c), md5)); J = rcert.load(c)
    hy = '; '.join(hyp_str(co) for co, ka in J['hyps']) or 'none'
    nhand = len(rtree.l2_default(e['S'], (r['d'], r['d']), r['c2'], 'hand')) if scheme != 'free' else 0
    ngrown = len(J['nodes']) - 2 - nhand
    inst = 'T(%d,%d)' % (r['d'], r['c2']) if scheme != 'free' else 'p covers a (%d,%d)-row in colour %d' % (r['d'], r['d'], r['c2'])
    if ngrown > 0: inst += ' + %d grown nodes (App. A)' % ngrown; GROWN.append((stored(c), J, 2 + nhand))
    if not v: return '| %s | %s | %s | `%s` | `%s` | | | | | **not verified** | |' % (label, hy, inst, stored(c), md5), False
    cuts = '%d / %d / %d' % (v['stored_cuts'], v['automorphisms'], v['cuts_verified_from_multipliers'])
    if v['result'].startswith('REGION EMPTY') or v['result'].startswith('INFEASIBLE BY ONE CUT'):
        return '| %s | %s | %s | `%s` | `%s` | %s | — | — | — | one verified cut with EMPTY clause (%s) | not needed |' % (label, hy, inst, stored(c), md5, cuts, v.get('empty_clause_from', 'root and node 1')), cert_ok
    good = v['result'] == 's UNSATISFIABLE' and v['check'] == 's VERIFIED' and v['header_ok'] and v['header'].split()[-1] == str(v['file_clauses'])
    return '| %s | %s | %s | `%s` | `%s` | %s | `%s` | %d | `%s` | %s | %s |' % (label, hy, inst, stored(c), md5, cuts, v['header'], v['file_clauses'], v['cnf_md5'], v['result'], v['check']), cert_ok and good
def section(i, scheme):
    e = L[i]; allk, rows = rstatus.status(i, scheme); out = []; cert_ok = True; syms = []
    out.append('### #%d  `%s`  (%d cells, |Stab(S)| = %d)\n' % (i, e['s'], e['cells'], len(rtree.stab(e['S']))))
    out.append({'diag': 'Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).',
                'sum': 'Cover: scheme **sum** (§2b), regions = orbits of unordered pairs of colours ≠ %s under Stab(S).' % (e['miss'][0] if e['miss'] else ''),
                'free': 'One instance without hypotheses (§2d); no cover and no symmetry is used.'}[scheme] + '\n')
    out.append('| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |')
    out.append('|---|---|---|---|---|---|---|---|---|---|---|')
    for P, n, st, runs in rows:
        rs = [r for r in rstatus.R.get((i, scheme), {}).get(P, []) if r['result'] in ('INFEASIBLE', 'EMPTY-REGION')]
        halves = rstatus.split_halves(i, scheme, P) if not rs else None
        if halves:
            orb = [tuple(p) for p in halves[0]['orbit']]
            for hr in halves:
                line, cert_ok = row(e, hr, scheme, ' '.join('{%d,%d}' % p for p in orb) + ', half %s (§2e)' % hr['xh'].replace('<=', ' ≤ '), cert_ok); out.append(line)
            syms += symline(e['S'], tuple(halves[0].get('region', (halves[0]['d'], halves[0]['c2']))), orb); continue
        if scheme == 'free': label = 'all D'; orb = []
        else:
            orb = [tuple(p) for p in rs[0]['orbit']] if rs else [P]; label = ' '.join('{%d,%d}' % p for p in orb)
        if not rs: out.append('| %s | | | | | | | | | **open** | |' % label); cert_ok = False; continue
        r = rs[0]
        if r['result'] == 'EMPTY-REGION': out.append('| %s | %s | none needed: the region is empty because D ≥ 1 on S | | | | | | | | |' % (label, r.get('why', ''))); continue
        line, cert_ok = row(e, r, scheme, label, cert_ok); out.append(line)
        if scheme != 'free': syms += symline(e['S'], tuple(r.get('region', (r['d'], r['c2']))), orb)
    if syms: out.append('\nSymmetries used (π written as the string π(0)…π(5)): ' + '; '.join(syms) + '.')
    out.append('')
    return allk and cert_ok, '\n'.join(out)
def appendix():
    out = ['## Appendix A. Node lists of the grown instances\n',
           'Notation `abc>x`: the node "IF a row of (u,v,p)-type (a,b,c) exists, a word q covers one such row in colour x" (unconditional when (a,b,c) is the requirement type of p). '
           'The first nodes of each instance are p and the hand level 2; the grown nodes follow. The authoritative list is the `nodes` field of the certificate.\n']
    seen = set()
    for name, J, nb in GROWN:
        if name in seen: continue
        seen.add(name); p = J['nodes'][1]
        out.append('- `%s`: p covers a (%d,%d)-row in colour %d; hand nodes: %s; grown nodes (%d): %s' % (name, p['req'][0], p['req'][1], p['req'][2],
                   ' '.join('%d%d%d>%d' % tuple(n['req']) for n in J['nodes'][2:nb]) or 'none', len(J['nodes']) - nb, ' '.join('%d%d%d>%d' % tuple(n['req']) for n in J['nodes'][nb:])))
    return '\n'.join(out) + '\n'
def run(group):
    done = []; txt = []; notdone = []
    for i in sorted(L):
        if L[i]['group'] != group or i in (3, 22): continue
        ok = False
        for scheme in ('diag', 'sum', 'free'):
            if not any(k[0] == i and k[1] == scheme for k in rstatus.R): continue
            ok, s = section(i, scheme)
            if ok: done.append(i); txt.append(s); break
        if not ok: notdone.append(i)
    return done, notdone, '\n'.join(txt)
if __name__ == '__main__':
    done, notdone, txt = run('res'); print('Certified supports:', done, 'open:', notdone); open('RPROOF_sec4.md', 'w').write(txt)
    done2, notdone2, txt2 = run('n2'); print('N2 group certified:', done2, 'not:', notdone2); open('RPROOF_sec4b.md', 'w').write(txt2)
    json.dump(dict(res_done=done, res_open=notdone, n2_done=done2, n2_not=notdone2), open('RPROOF_lists.json', 'w'))
    open('RPROOF_appA.md', 'w').write(appendix())
