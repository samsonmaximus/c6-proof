#!/usr/bin/env python3
"""tqverify.py (L-QT): copy of L-QD's dqverify.py (md5 9aeef528eb8b1854402a98e4fd914064) extended to MIXED ROWS (TPROOF.md section 2):
  J['mrows'][r] = {node n, tco [[tau, coef]..], dco [[cell, coef]..]}   meaning   sum tco*mu_n - sum dco*D >= 0   (a hypothesis of the instance),
  cut multiplier theta_r >= 0:  adds theta_r*tco(tau) to g_n(tau) and subtracts theta_r*dco(s) from g_0(s); node n counts as used.
INDEPENDENT verifier for the certificates of dq.py.  Shares no code with the engine (pure Python,
own variable numbering, own clause generators, exact integer arithmetic only).

  python3 dqverify.py cert.json [outdir] [--nodrat] [--timeout=SEC]

Input (cert.json):  S, minagr, hyps, nodes, cuts   (written by dq.Inst.export; only DATA is read).
What it does
  1. checks that the node list is a legal instance (DPROOF.md section 1): word sets, parents, requirements, triggers;
  2. rebuilds the CNF from the instance description alone:  RF clauses (from the definition of a hexagon), the
     min-agreement clauses, presence variables, requirement clauses;
  3. re-derives EVERY cut clause from its integer multipliers (DPROOF.md section 2), asserting the side conditions;
     for cuts flagged `sym` every listed automorphism is first checked to be an automorphism of the instance, then applied
     to the multipliers, and every image is verified as an ordinary cut (no symmetry argument is relied on);
  4. writes DIMACS, runs CaDiCaL with a DRAT proof and drat-trim, and prints one JSON record
     (md5 of the CNF, header, number of clauses in the file, solver result, drat-trim result).
"""
import sys, json, itertools, hashlib, subprocess, os, time

CADICAL = os.environ.get('CADICAL', '/home/user/erdos811-workspace/solvers/cadical/build/cadical')
DRATTRIM = os.environ.get('DRATTRIM', '/home/user/erdos811-workspace/solvers/drat-trim/drat-trim')
COL = range(6)


def sc_masks():
    out = []
    for B in itertools.combinations(COL, 3):
        if 0 not in B: continue
        out.append({(a, b) for a in COL for b in COL if (a in B) == (b in B)})
        out.append({(a, b) for a in COL for b in COL if (a in B) != (b in B)})
    assert len(out) == 20
    return out


class V:
    def __init__(self, J):
        self.S = [tuple(s) for s in J['S']]; self.Sset = set(self.S); assert len(self.Sset) == len(self.S)
        assert all(0 <= a < 6 and 0 <= b < 6 for a, b in self.S)
        self.minagr = bool(J['minagr']); self.hyps = [({tuple(k): int(v) for k, v in co}, int(ka)) for co, ka in J.get('hyps', [])]
        # guarded candidate facts on D: indices nU.. in the common numbering; gcl = pairs of mutually negative facts
        self.nU = len(self.hyps); self.ng = len(J.get('ghyps', [])); self.hyps += [({tuple(k): int(v) for k, v in co}, int(ka)) for co, ka in J.get('ghyps', [])]
        self.gcl = [tuple(p) for p in J.get('gcl', [])]
        self.nodes = J['nodes']; self.nv = 0; self.cl = []; self.Q = {}; self.A = {}; self.G = {}
        self.check_nodes(); self.base_cnf()
        self.mrows = []
        for r in J.get('mrows', []):
            n = int(r['node']); assert 0 < n < len(self.nodes); m = len(self.nodes[n]['words']); tco = {}; dco = {}
            for tau, x in r['tco']:
                tau = tuple(int(c) for c in tau); assert len(tau) == m and all(0 <= c < 6 for c in tau) and (tau[0], tau[1]) in self.Sset and tau not in tco; tco[tau] = int(x)
            for cell, x in r['dco']:
                cell = tuple(int(c) for c in cell); assert cell in self.Sset and cell not in dco; dco[cell] = int(x)
            self.mrows.append((n, tco, dco))

    # ---------------------------------------------------------------- 1. instance legality
    def check_nodes(self):
        N = self.nodes; assert N[0]['id'] == 0 and N[0]['words'] == [0, 1] and not N[0]['parents'] and not N[0]['req'] and not N[0]['trig']
        intro = {}; self.anc = {0: {0}}
        for i, nd in enumerate(N):
            assert nd['id'] == i
            if i == 0: continue
            w = nd['words']; assert w == sorted(set(w)) and w[0] == 0 and w[1] == 1 and len(w) >= 3
            assert nd['parents'] and all(0 <= P < i for P in nd['parents'])
            inh = set()
            for P in nd['parents']:
                assert set(N[P]['words']) < set(w) or (set(N[P]['words']) <= set(w) and len(nd['parents']) > 1); inh |= set(N[P]['words'])
            new = [x for x in w if x not in inh]; assert new == nd['new']
            self.anc[i] = {i}.union(*[self.anc[P] for P in nd['parents']])
            if new:
                # coverage node: one parent P, one new word; requirement = (sigma, c), sigma a type of P over an S-cell
                assert len(new) == 1 and len(nd['parents']) == 1 and new[0] == w[-1] and new[0] not in intro; intro[new[0]] = i
                P = nd['parents'][0]; req = nd['req']; assert req and len(req) == len(w) and all(0 <= c < 6 for c in req) and (req[0], req[1]) in self.Sset
                assert N[P]['words'] == w[:-1]; sigma = req[:-1]
                if nd['trig'] is None:
                    # unconditional only if sigma is known to be present whenever P exists
                    assert P == 0 or N[P]['req'] == sigma, 'cov node %d must be conditional' % i
                else: assert nd['trig'][0] == P and nd['trig'][1] == sigma
            else:
                # join node: no new word, no trigger; a requirement is allowed only for words covering ONE row together
                assert nd['trig'] is None and len(nd['parents']) >= 2 and set(w) == inh
                if nd['req']:
                    req = nd['req']; assert len(req) == len(w)
                    covs = [x for x in w if x >= 2 and x in intro]
                    base = None
                    for x in covs:
                        m = N[intro[x]]; b = (m['parents'][0], tuple(m['req'][:-1]))
                        base = base or b
                    P0, sig = base; pw = N[P0]['words']
                    rest = [x for x in w if x not in pw]
                    assert all(x in intro and (N[intro[x]]['parents'][0], tuple(N[intro[x]]['req'][:-1])) == base for x in rest)
                    assert tuple(req[w.index(x)] for x in pw) == sig and all(req[w.index(x)] == N[intro[x]]['req'][-1] for x in rest)
                    assert all(set(N[P]['words']) >= set(pw) for P in nd['parents'])
        for x in range(2, max(max(nd['words']) for nd in N) + 1): assert x in intro

    def trig_lits(self, ns):
        cl = set()
        for n in ns: cl |= self.anc[n]
        return sorted({self.Avar(self.nodes[n]['trig'][0], tuple(self.nodes[n]['trig'][1])) for n in cl if self.nodes[n]['trig']})

    # ---------------------------------------------------------------- 2. CNF
    def var(self):
        self.nv += 1; return self.nv

    def q(self, i, j, a, b):
        assert i < j and (i, j) != (0, 1)
        return self.Q[(i, j)] + 6 * a + b

    def Avar(self, n, tau):
        tau = tuple(tau); key = (n, tau)
        if key in self.A: return self.A[key]
        nd = self.nodes[n]; w = nd['words']; assert len(tau) == len(w) and (tau[0], tau[1]) in self.Sset and n != 0
        v = self.var(); self.A[key] = v
        for x in range(len(w)):
            for y in range(x + 1, len(w)):
                if (w[x], w[y]) != (0, 1): self.cl.append([-v, self.q(w[x], w[y], tau[x], tau[y])])
        for P in nd['parents']:
            if P != 0:
                pw = self.nodes[P]['words']; self.cl.append([-v, self.Avar(P, tuple(tau[w.index(x)] for x in pw))])
        return v

    def base_cnf(self):
        N = self.nodes; pairs = {}; triples = set()
        for nd in N:
            w = nd['words']
            for i, j in itertools.combinations(w, 2):
                if (i, j) != (0, 1) and (i, j) not in pairs: pairs[(i, j)] = nd['id']
            for t in itertools.combinations(w, 3): triples.add(t)
        self.home = pairs
        self.H = {self.nU + i: self.var() for i in range(self.ng)}
        for i, j in self.gcl:        # D satisfies f >= 0 or -f >= 0
            (ci, ki), (cj, kj) = self.hyps[self.nU + i], self.hyps[self.nU + j]; assert ki == 0 == kj and ci == {k: -x for k, x in cj.items()}
            self.cl.append([self.H[self.nU + i], self.H[self.nU + j]])
        for p in sorted(pairs): self.Q[p] = self.nv + 1; self.nv += 36
        # rainbow hexagon on words i < j < l: rows x (i,l), y (i,j), z (j,l); colours i:a@x, i:b@y, j:c@y, j:d@z, l:e@z, l:f@x
        for (i, j, l) in sorted(triples):
            for (a, b, c, d, e, f) in itertools.permutations(COL):
                lits = []; skip = False
                for (x, y, cx, cy) in ((i, l, a, f), (i, j, b, c), (j, l, d, e)):
                    if (x, y) == (0, 1):
                        if (cx, cy) not in self.Sset: skip = True
                    else: lits.append(-self.q(x, y, cx, cy))
                if not skip: self.cl.append(lits)
        if self.minagr:
            masks = sc_masks()
            for p in sorted(pairs):
                g = self.var(); self.G[p] = g; sel = [self.var() for _ in masks]
                self.cl.append([g] + sel + [-t for t in self.trig_lits([pairs[p]])])
                for s, M in zip(sel, masks):
                    for a in COL:
                        for b in COL:
                            if (a, b) not in M: self.cl.append([-s, -self.q(p[0], p[1], a, b)])
        for nd in N[1:]:
            if nd['req']: self.cl.append([self.Avar(nd['id'], nd['req'])] + [-t for t in self.trig_lits([nd['id']])])
        self.nbase = len(self.cl)

    # ---------------------------------------------------------------- 3. cuts
    def types(self, n):
        m = len(self.nodes[n]['words'])
        for s in self.S:
            for rest in itertools.product(COL, repeat=m - 2): yield s + rest

    def cut(self, c):
        N = self.nodes; beta, gamma = c['beta'], c['gamma']; assert len(beta) == 6 and len(gamma) == 6
        zeta = {tuple(s): int(v) for s, v in c['zeta']}; eta = {int(h): int(v) for h, v in c['eta']}
        assert all(s in self.Sset and v >= 0 for s, v in zeta.items()) and all(v >= 0 and 0 <= h < len(self.hyps) for h, v in eta.items())
        clam = sum(beta) + sum(gamma) + sum(v * self.hyps[h][1] for h, v in eta.items()); ztot = sum(zeta.values())
        used = [e['id'] for e in c['nodes']]; assert len(set(used)) == len(used) and 0 not in used
        theta = {}
        for r, x in c.get('theta', []):
            r = int(r); x = int(x); assert 0 <= r < len(self.mrows) and x >= 0 and r not in theta
            if x > 0: theta[r] = x
        mused = sorted({self.mrows[r][0] for r in theta})           # nodes whose mixed rows are used: they must exist
        # g on the root
        sub = {}                                   # sub[P][sigma] = sum over children of alpha_{child,P}(sigma)
        E = {}
        for e in c['nodes']:
            n = e['id']; nd = N[n]; al = {}
            for P, lst in e['alpha']:
                assert P in nd['parents'] and P not in al; d = {}
                for sig, v in lst:
                    sig = tuple(sig); assert len(sig) == len(N[P]['words']) and (sig[0], sig[1]) in self.Sset and sig not in d; d[sig] = int(v)
                    sub.setdefault(P, {}); sub[P][sig] = sub[P].get(sig, 0) + int(v)
                al[P] = d
            y = {}
            for w, vec in e['y']:
                assert w in nd['new'] and len(vec) == 6 and w not in y; y[w] = [int(v) for v in vec]; clam += sum(y[w])
            z = int(e['z']); assert z >= 0 and (z == 0 or nd['req']); ztot += z
            wl = {}
            for p, v in e['w']:
                p = tuple(p); v = int(v); assert v >= 0 and p[0] < p[1] and p != (0, 1) and p[0] in nd['words'] and p[1] in nd['words'] and p not in wl
                assert self.minagr or v == 0
                wl[p] = v
            E[n] = (al, y, z, wl)
        assert clam >= 0 and (ztot > 0 or clam > 0), 'side condition'
        for (a, b) in self.S:
            g = beta[a] + gamma[b] + zeta.get((a, b), 0) + sum(v * self.hyps[h][0].get((a, b), 0) for h, v in eta.items()) - sub.get(0, {}).get((a, b), 0)
            g -= sum(x * self.mrows[r][2].get((a, b), 0) for r, x in theta.items())
            assert g <= 0, 'g_root > 0'
        clause = []; posl = []
        used = sorted(set(used) | set(mused))
        for n in sorted(set(used) | {P for P in sub if P != 0}):
            nd = N[n]; w = nd['words']; al, y, z, wl = E.get(n, ({}, {}, 0, {})); req = tuple(nd['req']) if nd['req'] else None
            pos = {P: [w.index(x) for x in N[P]['words']] for P in al}; ypos = {x: w.index(x) for x in y}; wpos = {p: (w.index(p[0]), w.index(p[1])) for p in wl}
            sb = sub.get(n, {}); mr = [(x, self.mrows[r][1]) for r, x in theta.items() if self.mrows[r][0] == n]
            for tau in self.types(n):
                g = -sb.get(tau, 0)
                for x, tco in mr: g += x * tco.get(tau, 0)
                for P, d in al.items(): g += d.get(tuple(tau[x] for x in pos[P]), 0)
                for x, vec in y.items(): g += vec[tau[ypos[x]]]
                if z and tau == req: g += z
                for p, v in wl.items(): g += v * ((tau[wpos[p][0]] == tau[wpos[p][1]]) - (tau[0] == tau[1]))
                if g > 0: clause.append(self.Avar(n, tau)); posl.append((n, tau))
        for e in c['nodes']:
            for p, v in e['w']:
                if int(v) > 0: clause.append(-self.G[tuple(p)])
        clause += [-t for t in self.trig_lits(used)]
        hg = sorted(h for h, x in eta.items() if x > 0 and h >= self.nU); clause += [-self.H[h] for h in hg]
        self.cl.append(sorted(set(clause)))
        return posl, [tuple(p) for e in c['nodes'] for p, v in e['w'] if int(v) > 0], used, hg

    # ---------------------------------------------------------------- 3b. images of cuts under instance automorphisms
    def check_aut(self, h):
        """h = (pi, sw, wm, nm) must be an automorphism of the instance: S, word sets, parents, requirements, triggers."""
        pi, sw, wm, nm = h['pi'], h['sw'], h['wm'], h['nm']; N = self.nodes
        assert sorted(pi) == list(COL) and sorted(wm) == list(range(len(wm))) and sorted(nm) == list(range(len(N)))
        hm = h.get('hm', []); assert sorted(hm) == list(range(len(self.hyps))) and all((i < self.nU) == (hm[i] < self.nU) for i in range(len(hm)))
        for i, (co, ka) in enumerate(self.hyps):       # hypotheses are permuted among themselves
            assert ({((pi[b], pi[a]) if sw else (pi[a], pi[b])): x for (a, b), x in co.items()}, ka) == self.hyps[hm[i]]
        assert (wm[0], wm[1]) == ((1, 0) if sw else (0, 1)) and nm[0] == 0
        rm = h.get('rm', []); assert sorted(rm) == list(range(len(self.mrows)))          # mixed rows are permuted among themselves
        for r, (n, tco, dco) in enumerate(self.mrows):
            n2, tco2, dco2 = self.mrows[rm[r]]
            assert n2 == nm[n] and {self.timg(h, n, tau): x for tau, x in tco.items()} == tco2 and {self.timg(h, 0, cell): x for cell, x in dco.items()} == dco2
        assert {((pi[b], pi[a]) if sw else (pi[a], pi[b])) for a, b in self.S} == self.Sset
        for nd in N:
            n2 = N[nm[nd['id']]]
            assert sorted(wm[x] for x in nd['words']) == n2['words'] and sorted(nm[P] for P in nd['parents']) == sorted(n2['parents'])
            assert sorted(wm[x] for x in nd['new']) == n2['new']
            assert (nd['req'] is None) == (n2['req'] is None) and (nd['trig'] is None) == (n2['trig'] is None)
            if nd['req']: assert self.timg(h, nd['id'], tuple(nd['req'])) == tuple(n2['req'])
            if nd['trig']: assert nm[nd['trig'][0]] == n2['trig'][0] and self.timg(h, nd['trig'][0], tuple(nd['trig'][1])) == tuple(n2['trig'][1])

    def timg(self, h, n, tau):
        w = self.nodes[n]['words']; w2 = self.nodes[h['nm'][n]]['words']; d = {h['wm'][x]: h['pi'][c] for x, c in zip(w, tau)}
        return tuple(d[x] for x in w2)

    def image_clause(self, h, pos, guards, used, hg=()):
        """literal-wise image of a cut clause (DPROOF.md section 2b)."""
        cl = [self.Avar(h['nm'][n], self.timg(h, n, tau)) for n, tau in pos]
        cl += [-self.G[tuple(sorted((h['wm'][p[0]], h['wm'][p[1]])))] for p in guards]
        cl += [-t for t in self.trig_lits([h['nm'][n] for n in used])] + [-self.H[h['hm'][x]] for x in hg]
        return sorted(set(cl))

    def image_cut(self, h, c):
        """the image of the multipliers themselves; the result is verified as an ordinary cut by cut()."""
        pi, sw, wm, nm = h['pi'], h['sw'], h['wm'], h['nm']; b, g = (c['gamma'], c['beta']) if sw else (c['beta'], c['gamma'])
        b2 = [0] * 6; g2 = [0] * 6
        for a in COL: b2[pi[a]] = b[a]; g2[pi[a]] = g[a]
        out = dict(beta=b2, gamma=g2, zeta=[[list(self.timg(h, 0, tuple(s))), v] for s, v in c['zeta']], eta=[[h['hm'][int(i)], v] for i, v in c['eta']], theta=[[h['rm'][int(r)], v] for r, v in c.get('theta', [])], nodes=[])
        for e in c['nodes']:
            y2 = []
            for w, vec in e['y']:
                v2 = [0] * 6
                for x in COL: v2[pi[x]] = vec[x]
                y2.append([wm[w], v2])
            out['nodes'].append(dict(id=nm[e['id']], alpha=[[nm[P], [[list(self.timg(h, P, tuple(sig))), v] for sig, v in lst]] for P, lst in e['alpha']],
                                     y=y2, z=e['z'], w=[[sorted((wm[p[0]], wm[p[1]])), v] for p, v in e['w']]))
        return out

    def write(self, path):
        with open(path, 'w') as f:
            f.write('p cnf %d %d\n' % (self.nv, len(self.cl)))
            for c in self.cl: f.write(' '.join(map(str, c)) + ' 0\n')


def verify(path, out=None, tmo=1100, nodrat=False, log=True):
    """verify one certificate file; returns the record (also appended to results_qt.jsonl if log)."""
    import gzip
    raw = gzip.open(path, 'rb').read() if path.endswith('.gz') else open(path, 'rb').read()      # certificates above 20 MB are stored gzip-compressed; the md5 is that of the uncompressed JSON
    J = json.loads(raw); out = out or os.path.dirname(os.path.abspath(path))
    t0 = time.time(); v = V(J); auts = J.get('auts', [])
    for h in auts: v.check_aut(h)
    # Every cut is verified from its integer multipliers.  For a cut flagged `sym`, EVERY automorphism is applied to the
    # MULTIPLIERS (image_cut) and the image is verified as an ordinary cut (all side conditions, g recomputed on all types).
    # The literal-wise image of the clause is computed as well and must coincide (consistency check only).
    seen = set(); nimg = 0; nrederived = 0
    cuts = J['cuts']
    for c in cuts:
        pos, guards, used, hg = v.cut(c); seen.add(tuple(v.cl[-1]))
        if c.get('sym'):
            for h in auts:
                v.cut(v.image_cut(h, c)); cl = v.cl.pop(); nrederived += 1
                assert cl == v.image_clause(h, pos, guards, used, hg), 'image clause mismatch'
                if tuple(cl) not in seen: seen.add(tuple(cl)); v.cl.append(cl); nimg += 1
    base = os.path.join(out, os.path.basename(path).replace('.gz', '').replace('.json', '')); cnf = base + '.cnf'; v.write(cnf)
    lines = open(cnf).read().split('\n'); nfile = sum(1 for l in lines[1:] if l.strip())
    rec = dict(cert=os.path.basename(path), cert_md5=hashlib.md5(raw).hexdigest(), name=J.get('name', ''), nodes=len(v.nodes), mrows=len(v.mrows), cuts=len(J['cuts']),
               cuts_using_mrows=sum(1 for c in J['cuts'] if any(int(x) > 0 for _, x in c.get('theta', []))), auts=len(auts), image_clauses=nimg, images_rederived_from_multipliers=nrederived, base_clauses=v.nbase,
               header=lines[0], file_clauses=nfile, header_ok=(lines[0] == 'p cnf %d %d' % (v.nv, nfile)), md5=hashlib.md5(open(cnf, 'rb').read()).hexdigest(),
               build_sec=round(time.time() - t0, 1))
    if any(len(c) == 0 for c in v.cl):
        # a verified cut with an EMPTY clause: the hypotheses contradict balance/positivity (the region is empty) or the instance is refuted by
        # the LP part alone.  The CNF contains the empty clause, so it is unsatisfiable without any search; no SAT call is made.
        rec['empty_clause'] = True; rec['result'] = 's UNSATISFIABLE'; rec['check'] = 'not needed: empty clause from a verified cut'
        if log:
            with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results_qt.jsonl'), 'a') as f: f.write(json.dumps(rec) + '\n')
        return rec
    if nodrat:
        r = subprocess.run([CADICAL, '-q', cnf], capture_output=True, text=True, timeout=tmo)
        rec['result'] = [l for l in r.stdout.split('\n') if l.startswith('s ')][0]; rec['check'] = 'not run'
    else:
        proof = base + '.drat'; t1 = time.time()
        try:
            r = subprocess.run([CADICAL, '-q', '--no-binary', cnf, proof], capture_output=True, text=True, timeout=tmo)
            rec['result'] = ([l for l in r.stdout.split('\n') if l.startswith('s ')] or ['?'])[0]
        except subprocess.TimeoutExpired: rec['result'] = 'timeout'
        rec['solve_sec'] = round(time.time() - t1, 1)
        if rec['result'] == 's UNSATISFIABLE':
            t1 = time.time()
            try:
                r = subprocess.run([DRATTRIM, cnf, proof, '-t', str(tmo)], capture_output=True, timeout=tmo + 30)
                txt = r.stdout.decode('latin1').replace('\r', '\n'); ver = [l for l in txt.split('\n') if l.startswith('s ')]
                rec['check'] = ver[0] if ver else 'no verdict'
            except subprocess.TimeoutExpired: rec['check'] = 'timeout'
            rec['check_sec'] = round(time.time() - t1, 1)
        else: rec['check'] = 'n/a'
        if os.path.exists(proof): rec['proof_bytes'] = os.path.getsize(proof); os.remove(proof)
    if log:
        with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results_qt.jsonl'), 'a') as f: f.write(json.dumps(rec) + '\n')
    return rec


def main():
    args = [a for a in sys.argv[1:] if not a.startswith('--')]; opts = [a for a in sys.argv[1:] if a.startswith('--')]
    tmo = 1100
    for o in opts:
        if o.startswith('--timeout='): tmo = int(o.split('=')[1])
    rec = verify(args[0], args[1] if len(args) > 1 else None, tmo, '--nodrat' in opts)
    print(json.dumps(rec), flush=True)


if __name__ == '__main__':
    main()
