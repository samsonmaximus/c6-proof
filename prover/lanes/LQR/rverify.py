#!/usr/bin/env python3
"""rverify.py (L-QR): verifier for certificates of tree instances (coverage nodes only), written for the standard of REF_28.

  python3 rverify.py cert.json[.gz] outdir [--nodrat] [--timeout=SEC] [--keep] [--log=FILE.jsonl]

No import of dq.py, dqverify.py or r28_verify.py.  Pure Python, exact integers only.

What is read from the certificate:  S, minagr, hyps, nodes (words / parents / req / trig), cuts (integer multipliers).
What is NOT read: the automorphism list (the group is generated here), clause lists, any verdict.

Steps
 1. Legality of the instance (DPROOF.md section 1, coverage nodes only; a join node is rejected).
 2. The CNF is rebuilt from the definitions: RF, min-agreement, presence, requirement.
 3. Every stored cut is verified from its integers (sign conditions, c_lam >= 0, Z > 0 or c_lam > 0, g_0 <= 0 on S,
    g_n recomputed on ALL types of every node touched) and its clause is written.
 4. For EVERY stored cut and EVERY automorphism h of the instance generated here, the MULTIPLIERS are relabelled by h and
    the relabelled cut is verified again as an ordinary cut (step 3).  No clause enters the CNF without step 3.
    (So the automorphisms are not part of the trust base: a wrong relabelling could only fail step 3 or give another
    valid clause.)
 5. DIMACS is written; CaDiCaL (DRAT, text) and drat-trim are run; md5, header, file clause count, verdicts are recorded.
"""
import sys, json, itertools, hashlib, subprocess, os, time

CADICAL = '/home/user/erdos811-workspace/solvers/cadical/build/cadical'
DRATTRIM = '/home/user/erdos811-workspace/solvers/drat-trim/drat-trim'
K = range(6)


def integer(x):
    assert isinstance(x, int) and not isinstance(x, bool), x
    return x


def masks20():
    out = []
    for B in itertools.combinations(K, 3):
        if 0 in B:
            out.append(frozenset((a, b) for a in K for b in K if (a in B) == (b in B)))
            out.append(frozenset((a, b) for a in K for b in K if (a in B) != (b in B)))
    assert len(out) == 20
    return out


class Instance:
    def __init__(self, J):
        self.S = [tuple(integer(x) for x in s) for s in J['S']]
        self.inS = set(self.S)
        assert len(self.inS) == len(self.S) and all(len(s) == 2 and s[0] in K and s[1] in K for s in self.S)
        self.minagr = J['minagr']; assert self.minagr in (True, False)
        assert not J.get('ghyps') and not J.get('gcl'), 'guarded facts are not supported by this verifier'
        self.hyps = []
        for co, ka in J.get('hyps', []):
            d = {}
            for cell, v in co:
                cell = tuple(cell); assert cell in self.inS and cell not in d; d[cell] = integer(v)
            self.hyps.append((d, integer(ka)))
        # ---- nodes: root + coverage nodes
        self.words = {}; self.parent = {}; self.req = {}; self.trig = {}; self.new = {}
        N = J['nodes']; assert N[0]['id'] == 0 and N[0]['words'] == [0, 1] and not N[0]['parents'] and N[0]['req'] is None and N[0]['trig'] is None
        self.words[0] = (0, 1); self.parent[0] = None; self.req[0] = None; self.trig[0] = None; self.new[0] = None
        nextword = 2
        for i, nd in enumerate(N):
            if i == 0: continue
            assert nd['id'] == i and len(nd['parents']) == 1, 'coverage nodes only'
            P = integer(nd['parents'][0]); assert 0 <= P < i
            w = tuple(integer(x) for x in nd['words']); assert w == self.words[P] + (nextword,) and nd['new'] == [nextword]
            req = tuple(integer(x) for x in nd['req']); assert len(req) == len(w) and all(c in K for c in req) and (req[0], req[1]) in self.inS
            sigma = req[:-1]
            if nd['trig'] is None:
                # unconditional: sigma is present whenever P exists (P = root and sigma in S, or sigma = requirement type of P)
                assert P == 0 or self.req[P] == sigma, 'node %d must be conditional' % i
                trig = None
            else:
                assert integer(nd['trig'][0]) == P and tuple(nd['trig'][1]) == sigma
                trig = (P, sigma)
            self.words[i] = w; self.parent[i] = P; self.req[i] = req; self.trig[i] = trig; self.new[i] = nextword; nextword += 1
        self.n = len(N); self.nw = nextword
        self.anc = {0: [0]}
        for i in range(1, self.n): self.anc[i] = self.anc[self.parent[i]] + [i]
        self.children = {i: [m for m in range(1, self.n) if self.parent[m] == i] for i in range(self.n)}
        self.var = {}; self.cl = []; self.clset = set(); self.empty = False; self.build_base()

    # ------------------------------------------------------------------ variables / clauses
    def v(self, name):
        if name not in self.var: self.var[name] = len(self.var) + 1
        return self.var[name]

    def add(self, lits):
        c = tuple(sorted(set(lits))); assert c and all(-l not in c for l in c) or self._taut(c)
        if self._taut(c): return False
        if c in self.clset: return False
        self.clset.add(c); self.cl.append(c); return True

    @staticmethod
    def _taut(c):
        s = set(c); return any(-l in s for l in s)

    def Q(self, i, j, a, b):
        assert i < j and (i, j) != (0, 1) and (i, j) in self.home
        return self.v(('Q', i, j, a, b))

    def A(self, n, tau):
        """presence variable of type tau in node n (n != root, (tau_u,tau_v) in S); its defining implications are added once."""
        tau = tuple(tau); assert n != 0 and len(tau) == len(self.words[n]) and (tau[0], tau[1]) in self.inS
        key = ('A', n, tau)
        if key in self.var: return self.var[key]
        x = self.v(key); w = self.words[n]
        for p in range(len(w)):
            for q in range(p + 1, len(w)):
                if (w[p], w[q]) != (0, 1): self.add([-x, self.Q(w[p], w[q], tau[p], tau[q])])
        P = self.parent[n]
        if P != 0: self.add([-x, self.A(P, tau[:-1])])
        return x

    def triglits(self, nodes):
        """negated trigger literals of all conditional nodes among the ancestors (inclusive) of the given nodes."""
        out = set()
        for n in nodes:
            for m in self.anc[n]:
                if self.trig[m] is not None: out.add(-self.A(*self.trig[m]))
        return sorted(out)

    def build_base(self):
        self.home = {}; triples = set()
        for n in range(self.n):
            w = self.words[n]
            for p in itertools.combinations(w, 2):
                if p != (0, 1) and p not in self.home: self.home[p] = n
            triples |= set(itertools.combinations(w, 3))
        # RF: words i < j < l; rows x (words i,l), y (words i,j), z (words j,l); colours i(x)=a, i(y)=b, j(y)=c, j(z)=d, l(z)=e, l(x)=f
        for (i, j, l) in sorted(triples):
            for (a, b, c, d, e, f) in itertools.permutations(K):
                lits = []; sat = False
                for (x, y, cx, cy) in ((i, j, b, c), (j, l, d, e), (i, l, a, f)):
                    if (x, y) == (0, 1):
                        if (cx, cy) not in self.inS: sat = True
                    else: lits.append(-self.Q(x, y, cx, cy))
                if not sat: self.add(lits)
        if self.minagr:
            M = masks20()
            for p in sorted(self.home):
                g = self.v(('G',) + p); sel = [self.v(('sel',) + p + (m,)) for m in range(20)]
                self.add([g] + sel + self.triglits([self.home[p]]))
                for m in range(20):
                    for a in K:
                        for b in K:
                            if (a, b) not in M[m]: self.add([-sel[m], -self.Q(p[0], p[1], a, b)])
        for n in range(1, self.n): self.add([self.A(n, self.req[n])] + self.triglits([n]))
        self.nbase = len(self.cl)

    # ------------------------------------------------------------------ cuts
    def types(self, n):
        m = len(self.words[n])
        for s in self.S:
            for rest in itertools.product(K, repeat=m - 2): yield s + rest

    def cut(self, c):
        """verify one cut from its integers and add its clause.  c = dict(beta, gamma, zeta{cell:v}, eta{h:v}, nodes{n: dict(alpha{sigma:v}, y[6], z, w{pair:v})})."""
        beta, gamma, zeta, eta, nodes = c['beta'], c['gamma'], c['zeta'], c['eta'], c['nodes']
        assert len(beta) == 6 and len(gamma) == 6
        for x in beta + gamma: integer(x)
        for s, x in zeta.items(): assert s in self.inS and integer(x) >= 0
        for h, x in eta.items(): assert 0 <= h < len(self.hyps) and integer(x) >= 0
        clam = sum(beta) + sum(gamma) + sum(x * self.hyps[h][1] for h, x in eta.items()); Z = sum(zeta.values())
        sub = {}                                           # sub[P][sigma] = sum of alpha_{m,P}(sigma) over children m in X
        for n, e in nodes.items():
            assert 1 <= n < self.n; P = self.parent[n]
            for sig, x in e['alpha'].items():
                assert len(sig) == len(self.words[P]) and (sig[0], sig[1]) in self.inS and all(t in K for t in sig); integer(x)
                sub.setdefault(P, {}); sub[P][sig] = sub[P].get(sig, 0) + x
            assert len(e['y']) == 6
            for x in e['y']: integer(x)
            clam += sum(e['y']); assert integer(e['z']) >= 0; Z += e['z']
            for p, x in e['w'].items():
                assert integer(x) >= 0 and len(p) == 2 and p[0] < p[1] and p != (0, 1) and p[0] in self.words[n] and p[1] in self.words[n]
                assert self.minagr or x == 0
        assert clam >= 0 and (Z > 0 or clam > 0), 'side condition on c_lam / Z'
        for (a, b) in self.S:
            g0 = beta[a] + gamma[b] + zeta.get((a, b), 0) + sum(x * self.hyps[h][0].get((a, b), 0) for h, x in eta.items()) - sub.get(0, {}).get((a, b), 0)
            assert g0 <= 0, 'g_0 > 0 at %s' % ((a, b),)
        lits = []
        for n in sorted(set(nodes) | {P for P in sub if P != 0}):
            e = nodes.get(n); w = self.words[n]; sb = sub.get(n, {}); req = self.req[n]
            wp = [(w.index(p[0]), w.index(p[1]), x) for p, x in e['w'].items() if x] if e else []
            for tau in self.types(n):
                g = -sb.get(tau, 0)
                if e:
                    g += e['alpha'].get(tau[:-1], 0) + e['y'][tau[-1]]
                    if tau == req: g += e['z']
                    for (p, q, x) in wp: g += x * ((tau[p] == tau[q]) - (tau[0] == tau[1]))
                if g > 0: lits.append(self.A(n, tau))
        for n, e in nodes.items():
            for p, x in e['w'].items():
                if x > 0: lits.append(-self.v(('G',) + p))
        lits += self.triglits(list(nodes))
        if not lits:                 # a valid cut whose clause is empty: the hypotheses contradict balance and the support (root-only cut)
            self.empty = 'root-only cut' if not nodes else 'cut on nodes %s' % sorted(nodes); return False
        return self.add(lits)

    # ------------------------------------------------------------------ automorphisms (generated here)
    def automorphisms(self):
        out = []
        for pi in itertools.permutations(K):
            for sw in (0, 1):
                cell = (lambda s, pi=pi: (pi[s[1]], pi[s[0]])) if sw else (lambda s, pi=pi: (pi[s[0]], pi[s[1]]))
                if {cell(s) for s in self.S} != self.inS: continue
                hm = []; ok = True
                for co, ka in self.hyps:
                    im = ({cell(s): x for s, x in co.items()}, ka)
                    if im not in self.hyps: ok = False; break
                    hm.append(self.hyps.index(im))
                if not ok or sorted(hm) != list(range(len(self.hyps))): continue
                wm = {0: 1, 1: 0} if sw else {0: 0, 1: 1}; nm = {0: 0}
                def timg(n, tau, wm=wm, nm=nm, pi=pi):
                    d = {wm[x]: pi[t] for x, t in zip(self.words[n], tau)}
                    return tuple(d[x] for x in self.words[nm[n]])
                for n in range(1, self.n):
                    P = self.parent[n]; sig2 = timg(P, self.req[n][:-1]); c2 = pi[self.req[n][-1]]
                    cand = [m for m in self.children[nm[P]] if self.req[m] == sig2 + (c2,)]
                    if len(cand) != 1: ok = False; break
                    nm[n] = cand[0]; wm[self.new[n]] = self.new[cand[0]]
                if not ok or sorted(nm.values()) != list(range(self.n)): continue
                for n in range(1, self.n):       # sanity (not needed for soundness): triggers go to triggers
                    assert (self.trig[n] is None) == (self.trig[nm[n]] is None)
                if pi == tuple(K) and not sw: continue
                out.append(dict(pi=pi, sw=sw, wm=dict(wm), nm=dict(nm), hm=hm, timg=timg, cell=cell))
        return out

    def image(self, h, c):
        pi, sw, wm, nm, timg = h['pi'], h['sw'], h['wm'], h['nm'], h['timg']
        b, g = (c['gamma'], c['beta']) if sw else (c['beta'], c['gamma'])
        b2 = [0] * 6; g2 = [0] * 6
        for a in K: b2[pi[a]] = b[a]; g2[pi[a]] = g[a]
        out = dict(beta=b2, gamma=g2, zeta={h['cell'](s): x for s, x in c['zeta'].items()}, eta={h['hm'][i]: x for i, x in c['eta'].items()}, nodes={})
        for n, e in c['nodes'].items():
            P = self.parent[n]; y2 = [0] * 6
            for a in K: y2[pi[a]] = e['y'][a]
            out['nodes'][nm[n]] = dict(alpha={timg(P, sig): x for sig, x in e['alpha'].items()}, y=y2, z=e['z'],
                                       w={tuple(sorted((wm[p[0]], wm[p[1]]))): x for p, x in e['w'].items()})
        return out


def parse_cut(I, c):
    """certificate cut (JSON) -> internal form with strict format checks."""
    out = dict(beta=list(c['beta']), gamma=list(c['gamma']), zeta={}, eta={}, nodes={})
    for s, x in c['zeta']:
        s = tuple(s); assert s not in out['zeta']; out['zeta'][s] = x
    for h, x in c['eta']:
        assert h not in out['eta']; out['eta'][h] = x
    for e in c['nodes']:
        n = e['id']; assert n not in out['nodes'] and 1 <= n < I.n
        al = {}
        for P, lst in e['alpha']:
            assert P == I.parent[n]
            for sig, x in lst:
                sig = tuple(sig); assert sig not in al; al[sig] = x
        y = [0] * 6
        assert len(e['y']) <= 1
        for w, vec in e['y']:
            assert w == I.new[n] and len(vec) == 6; y = list(vec)
        wl = {}
        for p, x in e['w']:
            p = tuple(p); assert p not in wl; wl[p] = x
        out['nodes'][n] = dict(alpha=al, y=y, z=e['z'], w=wl)
    return out


def describe(I):
    L = ['S = ' + ' '.join('%d%d' % s for s in I.S), 'minagr = %s' % I.minagr]
    for co, ka in I.hyps:
        L.append('hyp: ' + ' + '.join('%d*D(%d,%d)' % (x, s[0], s[1]) for s, x in sorted(co.items())) + ' >= %d*lam' % ka)
    for n in range(1, I.n):
        L.append('node %d: words %s = cov(node %d, sigma=%s, colour %d)%s' % (n, I.words[n], I.parent[n], I.req[n][:-1], I.req[n][-1], '' if I.trig[n] is None else '  [conditional on the presence of sigma]'))
    return L


def main():
    args = [a for a in sys.argv[1:] if not a.startswith('--')]; opts = [a for a in sys.argv[1:] if a.startswith('--')]
    tmo = 1100; log = None
    for o in opts:
        if o.startswith('--timeout='): tmo = int(o.split('=')[1])
        if o.startswith('--log='): log = o.split('=')[1]
    # a certificate may be stored gzip-compressed (NAME.json.gz); the certificate of record is the UNCOMPRESSED content
    if args[0].endswith('.gz'):
        import gzip
        rawcert = gzip.open(args[0], 'rb').read(); certname = os.path.basename(args[0])[:-3]
    else: rawcert = open(args[0], 'rb').read(); certname = os.path.basename(args[0])
    J = json.loads(rawcert); outdir = args[1]; t0 = time.time()
    I = Instance(J); auts = I.automorphisms(); nst = 0; nimg = 0; nver = 0
    for c in J['cuts']:
        pc = parse_cut(I, c); nver += 1
        if I.cut(pc): nst += 1
        for h in auts:
            nver += 1
            if I.cut(I.image(h, pc)): nimg += 1
    base = os.path.join(outdir, os.path.splitext(certname)[0] + '.rv'); cnf = base + '.cnf'
    with open(cnf, 'w') as f:
        f.write('p cnf %d %d\n' % (len(I.var), len(I.cl)))
        for c in I.cl: f.write(' '.join(map(str, c)) + ' 0\n')
    lines = open(cnf).read().split('\n'); nfile = sum(1 for l in lines[1:] if l.strip())
    rec = dict(cert=certname, cert_md5=hashlib.md5(rawcert).hexdigest(), stored_as=os.path.basename(args[0]), name=J.get('name', ''), nodes=I.n, words=I.nw, hyps=len(I.hyps),
               stored_cuts=len(J['cuts']), automorphisms=len(auts) + 1, cuts_verified_from_multipliers=nver, clauses_from_stored_cuts=nst, clauses_from_images=nimg,
               base_clauses=I.nbase, header=lines[0], file_clauses=nfile, header_ok=(lines[0] == 'p cnf %d %d' % (len(I.var), nfile)),
               cnf_md5=hashlib.md5(open(cnf, 'rb').read()).hexdigest(), build_sec=round(time.time() - t0, 1))
    if I.empty:
        rec['result'] = ('REGION EMPTY: a verified cut has an empty clause (hypotheses contradict balance and the support)' if I.empty == 'root-only cut'
                         else 'INFEASIBLE BY ONE CUT: a verified cut has an empty clause'); rec['empty_clause_from'] = I.empty; rec['check'] = 'not needed'
    elif '--nodrat' in opts:
        r = subprocess.run([CADICAL, '-q', cnf], capture_output=True, text=True, timeout=tmo)
        rec['result'] = ([l for l in r.stdout.split('\n') if l.startswith('s ')] or ['?'])[0]; rec['check'] = 'not run'
    else:
        proof = base + '.drat'; t1 = time.time()
        try:
            r = subprocess.run(['nice', '-n', '10', CADICAL, '-q', '--no-binary', cnf, proof], capture_output=True, text=True, timeout=tmo)
            rec['result'] = ([l for l in r.stdout.split('\n') if l.startswith('s ')] or ['?'])[0]
        except subprocess.TimeoutExpired: rec['result'] = 'timeout'
        rec['solve_sec'] = round(time.time() - t1, 1)
        if rec['result'] == 's UNSATISFIABLE':
            t1 = time.time()
            try:
                r = subprocess.run(['nice', '-n', '10', DRATTRIM, cnf, proof, '-t', str(tmo)], capture_output=True, timeout=tmo + 30)
                txt = r.stdout.decode('latin1').replace('\r', '\n'); ver = [l for l in txt.split('\n') if l.startswith('s ')]
                rec['check'] = ver[0] if ver else 'no verdict'
            except subprocess.TimeoutExpired: rec['check'] = 'timeout'
            rec['check_sec'] = round(time.time() - t1, 1)
        else: rec['check'] = 'n/a'
        if os.path.exists(proof):
            rec['proof_bytes'] = os.path.getsize(proof)
            if '--keep' not in opts: os.remove(proof)
    rec['instance'] = describe(I)
    print(json.dumps(rec), flush=True)
    if log:
        with open(log, 'a') as f: f.write(json.dumps(rec) + '\n')


if __name__ == '__main__':
    main()
