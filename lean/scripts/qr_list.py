#!/usr/bin/env python3
"""qr_list.py — the 51 named supports of lane L-QR (`namedQR`), lane L-LEAN-QR.

For every support (residue index of `prover/lanes/REF_45/residue54_identity.json`, lane LQR):
  * the certificate files of record; md5 cross-checked against `REF_32/rproof_rows.json` where it lists them;
  * one region per file (hypotheses exactly as written in the file);
  * the *quantity-order cover* that the Lean checker `Erdos811.Cover.qcoverOk` re-checks
    (`Erdos811/Cover/QCheck.lean`):
      - quantities Q: linear forms on the cells of S (the six diagonal cells first, then cells or sums of
        cells read off the hypotheses), closed under Stab(S);
      - per hypothesis a certificate (a, b, c, d, mu, nu): on the cells s of S,
            d * h(s) - c * (Q[a](s) - Q[b](s)) - mu[s.1] - nu[s.2] >= 0,  d * kappa <= sum mu + sum nu,
        so h holds for every table of D(S) (line sums lambda) with Q[a] >= Q[b]  (c = 0: always);
      - strict relations (a, b, d, mu, nu): Q[a] > Q[b] on all of D(S) (same certificate, with a positive
        constant or a positive residual on a cell of S);
      - for every order of Q (permutation of the indices) respecting the strict relations, some element of
        Stab(S) and some region whose hypotheses all hold.
    The certificates are found here by LP (scipy) and rationalised; they are verified exactly here and
    again in Lean.  A minimal sub-cover is chosen greedily (regions not needed are left out).
Output: `prover/lanes/LLEANQR/covers.json`.

  qr_list.py           compute and write covers.json
  qr_list.py --neg     negative controls (drop each region of the minimal cover in turn)
"""
import json, os, sys, gzip, hashlib, itertools, math
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog

L = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
W = os.path.join(L, '..')
LANES = os.path.join(W, 'prover', 'lanes')
OUT = os.path.join(LANES, 'LLEANQR', 'covers.json')
CELLS = [(a, b) for a in range(6) for b in range(6)]
PERMS = list(itertools.permutations(range(6)))


def load(p):
    p = os.path.join(LANES, p)
    return json.load(gzip.open(p, 'rt') if p.endswith('.gz') else open(p))


def md5(p):
    return hashlib.md5(open(os.path.join(LANES, p), 'rb').read()).hexdigest()


def md5_content(p):
    """md5 of the JSON text (decompressed for .gz files; REF_32 records the md5 of the text)."""
    q = os.path.join(LANES, p)
    return hashlib.md5((gzip.open(q, 'rb') if p.endswith('.gz') else open(q, 'rb')).read()).hexdigest()


def act(g, s):
    rho, e = g
    return (rho[s[1]], rho[s[0]]) if e else (rho[s[0]], rho[s[1]])


def stab(S):
    Sf = frozenset(S)
    return [(rho, e) for rho in PERMS for e in (False, True) if frozenset(act((rho, e), s) for s in S) == Sf]


def fdict(co):
    d = {}
    for c, k in co:
        c = tuple(c)
        d[c] = d.get(c, 0) + k
    return d


def restrict(d, S):
    return {c: k for c, k in d.items() if c in S and k != 0}


def fkey(d):
    return tuple(sorted(d.items()))


def img(d, g):
    o = {}
    for c, k in d.items():
        t = act(g, c)
        o[t] = o.get(t, 0) + k
    return {c: k for c, k in o.items() if k != 0}


# ------------------------------------------------------------------ LP certificates
def ratvec(x, den=720):
    return [Fr(v).limit_denominator(den) for v in x]


def lin_cert(S, h, qa, qb, want_c):
    """Certificate for: h holds on D(S) whenever qa >= qb (want_c) / always (not want_c).
    Returns (c, d, mu, nu) in integers, exactly verified, or None.  LP: maximise c (if want_c), then
    minimise |mu| + |nu| (for readable certificates)."""
    co, kap = fdict(h[0]), h[1]
    Sl = sorted(S)
    # variables: mu0..5, nu0..5, c, t0..t11 (|mu|, |nu|) ; d = 1
    nv = 25
    A, bvec = [], []
    for s in Sl:   # mu[s0] + nu[s1] + c*(qa-qb)(s) <= h(s)
        row = [0.0] * nv
        row[s[0]] += 1; row[6 + s[1]] += 1
        if want_c:
            row[12] = qa.get(s, 0) - qb.get(s, 0)
        A.append(row); bvec.append(co.get(s, 0))
    row = [0.0] * nv
    for i in range(12):
        row[i] = -1.0
    A.append(row); bvec.append(-kap)      # sum mu + nu >= kap
    for i in range(12):                    # t_i >= |x_i|
        r1 = [0.0] * nv; r1[i] = 1; r1[13 + i] = -1; A.append(r1); bvec.append(0)
        r2 = [0.0] * nv; r2[i] = -1; r2[13 + i] = -1; A.append(r2); bvec.append(0)
    bounds = [(-20, 20)] * 12 + [((0, 1) if want_c else (0, 0))] + [(0, 20)] * 12
    if want_c:
        obj = [0.0] * nv; obj[12] = -1.0
        r = linprog(obj, A_ub=A, b_ub=bvec, bounds=bounds, method='highs')
        if r.status != 0 or r.x[12] < 1e-7:
            return None
        cstar = float(Fr(r.x[12]).limit_denominator(60))
        bounds[12] = (cstar, cstar)
    obj = [0.0] * 13 + [1.0] * 12
    r = linprog(obj, A_ub=A, b_ub=bvec, bounds=bounds, method='highs')
    if r.status != 0:
        return None
    for den in (1, 2, 6, 12, 60, 720, 5040):
        x = ratvec(r.x[:13], den)
        c = x[12] if want_c else Fr(0)
        if want_c and c <= 0:
            continue
        D = 1
        for v in x:
            D = D * v.denominator // math.gcd(D, v.denominator)
        mu = [int(v * D) for v in x[:6]]
        nu = [int(v * D) for v in x[6:12]]
        ci = int(c * D)
        cert = (ci, D, mu, nu)
        if cert_ok(S, h, qa, qb, cert):
            return cert
    return None


def resid(S, hco, qa, qb, cert):
    c, d, mu, nu = cert
    return {s: d * hco.get(s, 0) - c * (qa.get(s, 0) - qb.get(s, 0)) - mu[s[0]] - nu[s[1]] for s in S}


def cert_ok(S, h, qa, qb, cert):
    c, d, mu, nu = cert
    if d <= 0 or c < 0:
        return False
    if any(v < 0 for v in resid(S, fdict(h[0]), qa, qb, cert).values()):
        return False
    return d * h[1] <= sum(mu) + sum(nu)


def strict_cert(S, qa, qb):
    """Q[a] > Q[b] on all of D(S): d (qa - qb)(s) - mu - nu >= 0 on S, sum mu+nu >= 0, and (sum > 0 or a
    positive residual)."""
    Sl = sorted(S)
    # variables mu, nu, p_s (residuals) ; maximise sum(mu+nu) + sum p, with box bounds
    ns = len(Sl)
    nv = 12 + ns
    Aeq, beq = [], []
    for i, s in enumerate(Sl):
        row = [0.0] * nv
        row[s[0]] += 1; row[6 + s[1]] += 1; row[12 + i] = 1
        Aeq.append(row); beq.append(qa.get(s, 0) - qb.get(s, 0))
    A = [[-1.0] * 12 + [0.0] * ns]; b = [0.0]
    bounds = [(-4, 4)] * 12 + [(0, 1)] * ns
    obj = [-1.0] * 12 + [-1.0] * ns
    r = linprog(obj, A_ub=A, b_ub=b, A_eq=Aeq, b_eq=beq, bounds=bounds, method='highs')
    if r.status != 0 or -r.fun < 1e-7:
        return None
    for den in (1, 2, 6, 12, 60, 720):
        x = ratvec(r.x[:12], den)
        D = 1
        for v in x:
            D = D * v.denominator // math.gcd(D, v.denominator)
        mu = [int(v * D) for v in x[:6]]
        nu = [int(v * D) for v in x[6:12]]
        cert = (D, mu, nu)
        if strict_ok(S, qa, qb, cert):
            return cert
    return None


def strict_ok(S, qa, qb, cert):
    d, mu, nu = cert
    if d <= 0:
        return False
    rs = {s: d * (qa.get(s, 0) - qb.get(s, 0)) - mu[s[0]] - nu[s[1]] for s in S}
    if any(v < 0 for v in rs.values()):
        return False
    k = sum(mu) + sum(nu)
    return k > 0 or (k >= 0 and any(v > 0 for v in rs.values()))


# ------------------------------------------------------------------ the cover
def close(Q, G):
    keys = [fkey(q) for q in Q]
    i = 0
    while i < len(Q):
        for g in G:
            k = fkey(img(Q[i], g))
            if k not in keys:
                keys.append(k); Q.append(dict(k))
        i += 1
    return Q


def pn(S, h):
    hd = restrict(fdict(h[0]), S)
    return {s: k for s, k in hd.items() if k > 0}, {s: -k for s, k in hd.items() if k < 0}


def build(S, regs, G, mode):
    """Quantities and hypothesis certificates for the regions `regs` (lists of hypotheses).
    mode 'exact': every hypothesis that does not hold on all of D(S) is read as Q[P] >= Q[N], P and N its
    positive and negative parts (exactly, mu = nu = 0); mode 'diag': the six diagonal cells first, and a
    hypothesis is certified modulo the line sums by any pair of quantities (LP), new quantities P, N only
    when none works.  Returns (Q, certs)."""
    if mode == 'exact':
        Q = []
        for H in regs:
            for h in H:
                if lin_cert(S, h, {}, {}, False) is None:
                    for q in pn(S, h):
                        if fkey(q) not in [fkey(x) for x in Q]:
                            Q.append(q)
        Q = close(Q, G)
        keys = [fkey(q) for q in Q]
        certs = []
        for H in regs:
            cs = []
            for h in H:
                c = lin_cert(S, h, {}, {}, False)
                if c is not None:
                    cs.append((0, 0) + c)
                    continue
                P, N = pn(S, h)
                a, b = keys.index(fkey(P)), keys.index(fkey(N))
                cert = (1, 1, [0] * 6, [0] * 6)
                assert cert_ok(S, h, Q[a], Q[b], cert)
                cs.append((a, b) + cert)
            certs.append(cs)
        return Q, certs
    Q = [restrict({(a, a): 1}, S) for a in range(6)]
    while True:
        Q = close(Q, G)
        certs, need = [], None
        for H in regs:
            cs = []
            for h in H:
                c = lin_cert(S, h, {}, {}, False)
                if c is not None:
                    cs.append((0, 0) + c)
                    continue
                best = None
                P, N = pn(S, h)
                cand = []
                for a in range(len(Q)):
                    for b in range(len(Q)):
                        if a != b:
                            cand.append((0 if (fkey(Q[a]) == fkey(P) and fkey(Q[b]) == fkey(N)) else 1, a, b))
                cand.sort()
                for _, a, b in cand:
                    c = lin_cert(S, h, Q[a], Q[b], True)
                    if c is not None:
                        best = (a, b) + c
                        break
                if best is None:
                    need = (P, N)
                    break
                cs.append(best)
            if need:
                break
            certs.append(cs)
        if need is None:
            return Q, certs
        keys = [fkey(q) for q in Q]
        added = False
        for q in need:
            if fkey(q) not in keys:
                Q.append(q); keys.append(fkey(q)); added = True
        if not added:
            raise RuntimeError('no certificate for %r' % (need,))


def qmaps(Q, G):
    keys = [fkey(q) for q in Q]
    out = []
    for g in G:
        mp = []
        for q in Q:
            k = fkey(img(q, g))
            if k not in keys:
                mp = None
                break
            mp.append(keys.index(k))
        if mp is not None:
            out.append((g, mp))
    return out


def stricts(S, Q):
    out = []
    for a in range(len(Q)):
        for b in range(len(Q)):
            if a != b:
                c = strict_cert(S, Q[a], Q[b])
                if c is not None:
                    out.append((a, b) + c)
    return out


def orders(n, strict):
    """The permutations of range(n) with a before b for every strict (a, b)."""
    before = {}
    for a, b, *_ in strict:
        before.setdefault(b, set()).add(a)
    res = []

    def rec(pref, rest):
        if not rest:
            res.append(tuple(pref)); return
        for x in rest:
            if before.get(x, set()) <= set(pref):
                rec(pref + [x], [y for y in rest if y != x])
    rec([], list(range(n)))
    return res


def cover_ok(n, maps, strict, regcerts, ords=None):
    ords = ords if ords is not None else orders(n, strict)
    reqs = []
    for g, mp in maps:
        for k, cs in regcerts:
            rq = tuple(sorted({(mp[c[0]], mp[c[1]]) for c in cs if c[2] != 0}))
            reqs.append((rq, k))
    reqs = list({r: None for r in reqs})
    bad = []
    used = set()
    for Lo in ords:
        pos = {x: i for i, x in enumerate(Lo)}
        hit = None
        for rq, k in reqs:
            if all(pos[a] <= pos[b] for a, b in rq):
                hit = k
                break
        if hit is None:
            bad.append(Lo)
        else:
            used.add(hit)
    return not bad, bad, used


def main():
    ident = json.load(open(os.path.join(LANES, 'REF_45', 'residue54_identity.json')))
    rows = json.load(open(os.path.join(LANES, 'REF_32', 'rproof_rows.json')))
    known = {}

    def walk(x):
        if isinstance(x, dict):
            if 'cert' in x and 'md5' in x and isinstance(x['cert'], str):
                known.setdefault(x['cert'], set()).add(x['md5'])
            for v in x.values():
                walk(v)
        elif isinstance(x, list):
            for v in x:
                walk(v)
    walk(rows)
    out = []
    nfiles = 0
    nchk = [0]
    for e in ident:
        if e['lane'] != 'LQR':
            continue
        files = e['cert_files']
        S = None
        regs = []
        md5s = {}
        for f in files:
            J = load(f)
            Sf = [tuple(s) for s in J['S']]
            assert S is None or Sf == S, f
            S = Sf
            assert not J.get('ghyps') and not J.get('gcl') and not J.get('mrows'), f
            regs.append(J['hyps'])
            md5s[f] = md5(f)
            b = os.path.basename(f)
            if b in known:
                assert md5_content(f) in known[b], (f, md5_content(f), known[b])
                nchk[0] += 1
        nfiles += len(files)
        M = sum(1 << (6 * a + b) for a, b in S)
        assert M == e['mask'], e['residue_index']
        Sset = set(S)
        G = stab(S)
        # the cover: modes 'diag' and 'exact' on all regions, and 'exact' on the families of regions whose
        # quantities lie in those of two regions; then a minimal sub-cover, greedily
        idx = list(range(len(files)))
        NMAX = 9

        def try_cover(sub, mode):
            Q, certs = build(Sset, [regs[i] for i in sub], G, mode)
            if len(Q) > NMAX:
                return False, None
            maps = qmaps(Q, G)
            st = stricts(Sset, Q)
            ok, bad, used = cover_ok(len(Q), maps, st, list(zip(sub, certs)))
            return ok, (Q, certs, maps, st, bad)
        cands = [(idx, 'diag'), (idx, 'exact')]
        QR = [frozenset(fkey(q) for q in build(Sset, [regs[i]], G, 'exact')[0]) for i in idx]
        fams = set()
        for i in idx:
            for j in idx:
                X = QR[i] | QR[j]
                fams.add(tuple(k for k in idx if QR[k] <= X))
        cands += [(list(f), 'exact') for f in sorted(fams, key=len)]
        best = None
        for sub, mode in cands:
            ok, info = try_cover(sub, mode)
            if not ok:
                continue
            for i in sorted(sub, key=lambda i: (-len(regs[i]), -i)):
                s2 = [j for j in sub if j != i]
                if s2 and try_cover(s2, mode)[0]:
                    sub = s2
            ok, info = try_cover(sub, mode)
            assert ok
            key = (len(info[0]), len(orders(len(info[0]), info[3])), len(sub))
            if best is None or key < best[0]:
                best = (key, sub, mode, info)
        if best is None:
            print('residue', e['residue_index'], 'NOT covered', flush=True)
            out.append(dict(res=e['residue_index'], ok=False))
            continue
        _, sub, mode, (Q, certs, maps, st, bad) = best
        rec = dict(res=e['residue_index'], mask=M, S=S, stab=len(G), files=files, md5=md5s,
                   used=[files[i] for i in sub], Q=[sorted([list(c), k] for c, k in q.items()) for q in Q],
                   regions=[dict(file=files[i], H=regs[i], certs=[list(c) for c in cs]) for i, cs in zip(sub, certs)],
                   strict=[list(s) for s in st], mode=mode, nmaps=len(maps), norders=len(orders(len(Q), st)), ok=True)
        print('residue', e['residue_index'], mode, 'files', len(files), 'used', len(sub), 'nq', len(Q), '|G|', len(G),
              'maps', len(maps), 'strict', len(st), 'orders', rec['norders'], flush=True)
        if '--neg' in sys.argv:
            for i in sub:
                s2 = [j for j in sub if j != i]
                if s2:
                    ok2, _ = try_cover(s2, mode)
                    assert not ok2, (e['residue_index'], i)
            rec['neg'] = 'each region of the minimal cover is needed'
        out.append(rec)
    print('files of record', nfiles, '; covered', sum(1 for o in out if o['ok']), 'of', len(out),
          '; files used', sum(len(o.get('used', [])) for o in out), '; md5 cross-checked with REF_32', nchk[0])
    if os.path.exists(OUT):
        old = {o['res']: o.get('used') for o in json.load(open(OUT))}
        for o in out:
            if old.get(o['res']) is not None and old[o['res']] != o.get('used'):
                print('NOTE: residue', o['res'], 'uses other files than the previous covers.json')
    json.dump(out, open(OUT, 'w'), indent=1)


if __name__ == '__main__':
    main()
