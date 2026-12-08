#!/usr/bin/env python3
"""qr_make.py [--lrat [FILE...]] [--lean]   (lane L-LEAN-QR)

The covers of the 51 named L-QR supports, `prover/lanes/LLEANQR/covers.json` (written by `qr_list.py`).

  --lrat  for every certificate file used by a cover: the file (decompressed), the clause set of the Lean
          engine (`engine emit`), CaDiCaL, drat-trim; the cuts whose clauses (or images) the LRAT refutation
          does not use are dropped from the file (a *pruned* file: same S, minagr, hyps, nodes, mrows, auts,
          and a subset of the cuts, written minified), and the pruned file is solved again.  Into
          lean/.lake/qr/: NAME.json (pruned) and NAME.lratz (compact LRAT, `lratz.c`); the pruned file and
          proof are checked with `engine check` (compiled `Engine.check`).  Records in
          prover/lanes/LLEANQR/lrat.jsonl.  Nothing here is trusted: Lean re-reads the pruned file and the
          proof (`checkCertH`, which also checks S and the hypotheses against the cover).
  --lean  Erdos811/Cert/ClassAQR/R<res>.lean (no Mathlib: one `native_decide` per region certificate and one
          per cover) and Erdos811/Cert/ClassAQR/All.lean (the theorems).
"""
import sys, os, json, subprocess, time, gzip, hashlib
from concurrent.futures import ThreadPoolExecutor
L = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
W = os.path.join(L, '..')
LANES = os.path.join(W, 'prover', 'lanes')
QR = os.path.join(L, '.lake', 'qr')
REC = os.path.join(LANES, 'LLEANQR')
# records of a run: the lane's lrat.jsonl, or E811_LOGDIR/qr_lrat.jsonl (rebuild from a fresh clone)
LRATLOG = os.path.join(os.environ['E811_LOGDIR'], 'qr_lrat.jsonl') if os.environ.get('E811_LOGDIR') else os.path.join(REC, 'lrat.jsonl')
SOLV = os.path.join(W, 'solvers')
ENGINE = os.path.join(L, '.lake', 'build', 'bin', 'engine')
LRATZ = os.path.join(QR, 'lratz')


def base(f):
    b = os.path.basename(f)
    return b[:-8] if b.endswith('.json.gz') else b[:-5]


def run(cmd, **kw):
    return subprocess.run(['nice', '-n', '10'] + cmd, capture_output=True, text=True, **kw)


def solve(js, name, solver='cadical'):
    """emit, cadical (or kissat --no-binary), drat-trim on the JSON file js; returns (cnf, m, nv, raw)."""
    cnf = os.path.join(QR, name + '.cnf')
    r = run([ENGINE, 'emit', js, cnf])
    if r.returncode != 0:
        raise RuntimeError('emit failed %s %s' % (name, r.stderr[-300:]))
    assert 'cuts failing = 0' in r.stdout, r.stdout
    hdr = open(cnf).readline().split()
    m = int(hdr[3])
    drat = os.path.join(QR, name + '.drat')
    raw = os.path.join(QR, name + '.raw.lrat')
    if solver == 'kissat':
        run([os.path.join(SOLV, 'kissat', 'build', 'kissat'), '-q', '--no-binary', cnf, drat])
    else:
        run([os.path.join(SOLV, 'cadical', 'build', 'cadical'), '-q', cnf, drat])
    r = run([os.path.join(SOLV, 'drat-trim', 'drat-trim'), cnf, drat, '-L', raw])
    if 's VERIFIED' not in r.stdout:
        raise RuntimeError('drat-trim %s: %s' % (name, r.stdout[-300:]))
    os.remove(drat)
    return cnf, m, int(hdr[2]), raw


def used_ids(raw, m):
    u = set()
    for line in open(raw):
        t = line.split()
        if len(t) < 2 or t[1] == 'd':
            continue
        z = t.index('0', 1)
        for h in t[z + 1:-1]:
            h = abs(int(h))
            if h <= m:
                u.add(h)
    return u


def finish(cnf, m, raw, name):
    lrat = os.path.join(QR, name + '.lrat')
    if os.path.exists(raw) and os.path.getsize(raw) > 0:
        subprocess.run(['python3', os.path.join(L, 'scripts', 'lrat_renumber.py'), str(m), raw, lrat], check=True)
    else:   # unit propagation alone refutes the formula
        subprocess.run(['python3', os.path.join(L, 'scripts', 'lrat_trivial.py'), cnf, lrat], check=True)
    if os.path.exists(raw):
        os.remove(raw)
    os.remove(cnf)
    return lrat


def make(f):
    name = base(f)
    t0 = time.time()
    p = os.path.join(LANES, f)
    J = json.load(gzip.open(p, 'rt') if p.endswith('.gz') else open(p))
    full = os.path.join(QR, name + '.full.json')
    json.dump(J, open(full, 'w'), separators=(',', ':'))
    cnf, m, nv, raw = solve(full, name)
    nauts = len(J.get('auts', []))
    sizes = [1 + (nauts if c.get('sym') else 0) for c in J['cuts']]
    ncut = sum(sizes)
    if os.path.exists(raw) and os.path.getsize(raw) > 0:
        u = used_ids(raw, m)
    else:
        u = None
    keep = []
    if u is None:
        keep = list(range(len(J['cuts'])))
    else:
        cid = m - ncut + 1
        for j, s in enumerate(sizes):
            if any(i in u for i in range(cid, cid + s)):
                keep.append(j)
            cid += s
    t1 = time.time()
    info = dict(file=f, cuts=len(J['cuts']), cnf1=[nv, m], kept=len(keep))
    js = os.path.join(QR, name + '.json')
    ok_pruned = False
    if len(keep) < len(J['cuts']):
        J2 = dict(J)
        J2['cuts'] = [J['cuts'][j] for j in keep]
        json.dump(J2, open(js, 'w'), separators=(',', ':'))
        os.remove(cnf)
        if os.path.exists(raw):
            os.remove(raw)
        try:
            cnf, m, nv, raw = solve(js, name)
            ok_pruned = True
            info['cnf2'] = [nv, m]
        except RuntimeError as ex:
            info['prune_failed'] = str(ex)[:200]
    if not ok_pruned:
        if os.path.exists(js):
            os.remove(js)
        os.rename(full, js)
        if not os.path.exists(cnf):
            cnf, m, nv, raw = solve(js, name)
        info['pruned'] = False
    else:
        os.remove(full)
        info['pruned'] = True
    lrat = finish(cnf, m, raw, name)
    r = run([ENGINE, 'check', js, lrat, '6'])
    info['engine_check'] = r.stdout.strip()
    lz = os.path.join(QR, name + '.lratz')
    subprocess.run([LRATZ, lrat, lz], check=True)
    info['lrat_bytes'] = os.path.getsize(lrat)
    os.remove(lrat)
    info['lratz_bytes'] = os.path.getsize(lz)
    info['json_bytes'] = os.path.getsize(js)
    info['json_md5'] = hashlib.md5(open(js, 'rb').read()).hexdigest()
    info['sec'] = round(time.time() - t0, 1)
    info['sec_first'] = round(t1 - t0, 1)
    info['ok'] = 'check = true' in info['engine_check']
    return info


def resolve_kissat(f):
    """Solve the pruned file of f again with kissat; keep the proof if it is smaller."""
    name = base(f)
    js = os.path.join(QR, name + '.json')
    t0 = time.time()
    cnf, m, nv, raw = solve(js, name + '.k', 'kissat')
    lrat = finish(cnf, m, raw, name + '.k')
    r = run([ENGINE, 'check', js, lrat, '6'])
    lz = os.path.join(QR, name + '.k.lratz')
    subprocess.run([LRATZ, lrat, lz], check=True)
    info = dict(file=f, solver='kissat', engine_check=r.stdout.strip(), lrat_bytes=os.path.getsize(lrat),
                lratz_bytes=os.path.getsize(lz), sec=round(time.time() - t0, 1))
    os.remove(lrat)
    old = os.path.join(QR, name + '.lratz')
    info['ok'] = 'check = true' in info['engine_check']
    info['old_lratz_bytes'] = os.path.getsize(old)
    if info['ok'] and info['lratz_bytes'] < info['old_lratz_bytes']:
        os.replace(lz, old)
        info['kept'] = 'kissat'
    else:
        os.remove(lz)
        info['kept'] = 'cadical'
    return info


if __name__ == '__main__' and '--kissat' in sys.argv:
    covers = json.load(open(os.path.join(REC, 'covers.json')))
    log = open(LRATLOG, 'a')
    files = [a for a in sys.argv[sys.argv.index('--kissat') + 1:] if not a.startswith('--')]

    def job(f):
        try:
            rec = resolve_kissat(f)
        except Exception as ex:   # noqa
            rec = dict(file=f, solver='kissat', ok=False, error=repr(ex)[:500])
        log.write(json.dumps(rec) + '\n'); log.flush()
        print(json.dumps(rec), flush=True)
        return rec
    with ThreadPoolExecutor(int(os.environ.get('QR_JOBS', '2'))) as ex:
        list(ex.map(job, files))

if __name__ == '__main__' and '--lrat' in sys.argv:
    os.makedirs(QR, exist_ok=True)
    if not os.path.exists(LRATZ):
        subprocess.run(['gcc', '-O2', '-o', LRATZ, os.path.join(L, 'scripts', 'lratz.c')], check=True)
    covers = json.load(open(os.path.join(REC, 'covers.json')))
    if '--lrat' in sys.argv:
        args = [a for a in sys.argv[sys.argv.index('--lrat') + 1:] if not a.startswith('--')]
        files = args or sorted({f for c in covers for f in c['used']})
        jobs = [f for f in files if not os.path.exists(os.path.join(QR, base(f) + '.lratz'))]
        log = open(LRATLOG, 'a')
        njobs = int(os.environ.get('QR_JOBS', '2'))

        def job(f):
            try:
                rec = make(f)
            except Exception as ex:   # noqa
                rec = dict(file=f, ok=False, error=repr(ex)[:500])
            log.write(json.dumps(rec) + '\n'); log.flush()
            print(json.dumps(rec), flush=True)
            return rec
        with ThreadPoolExecutor(njobs) as ex:
            res = list(ex.map(job, jobs))
        print('LRAT:', len(res), 'new,', sum(1 for r in res if not r['ok']), 'failed')


# ------------------------------------------------------------------ Lean
def lst(xs, f):
    return '[' + ', '.join(f(x) for x in xs) + ']'


def hyp(h):
    return '(%s, %d)' % (lst(h[0], lambda e: '((%d, %d), %d)' % (e[0][0], e[0][1], e[1])), h[1])


def quant(q):
    return lst(q, lambda e: '((%d, %d), %d)' % (e[0][0], e[0][1], e[1]))


def ints(xs):
    return lst(xs, str)


def hcert(z):
    a, b, c, d, mu, nu = z
    return '⟨%d, %d, %d, %d, %s, %s⟩' % (a, b, c, d, ints(mu), ints(nu))


def scert(z):
    a, b, d, mu, nu = z
    return '⟨%d, %d, %d, %s, %s⟩' % (a, b, d, ints(mu), ints(nu))


def lean_modules(covers):
    d = os.path.join(L, 'Erdos811', 'Cert', 'ClassAQR')
    os.makedirs(d, exist_ok=True)
    recs = {}
    for line in open(LRATLOG):
        r = json.loads(line)
        if r.get('ok') and 'solver' not in r:
            recs[r['file']] = dict(r, solver='cadical')
    for line in open(LRATLOG):
        r = json.loads(line)
        if r.get('ok') and r.get('solver') == 'kissat' and r.get('kept') == 'kissat' and r['file'] in recs:
            recs[r['file']]['solver'] = 'kissat'
    for c in covers:
        res, M = c['res'], c['mask']
        if any(r['file'] not in recs for r in c['regions']):
            print('residue', res, ': LRAT missing, module not written')
            continue
        out = ['''/-
GENERATED by `lean/scripts/qr_make.py --lean` (lane L-LEAN-QR) — do not edit.  The named support of
residue index %d (lane L-QR; `prover/lanes/REF_45/residue54_identity.json`), mask %d, |Stab| = %d:
one `native_decide` per region certificate (`checkCertH`, an instance without mixed rows with the
hypotheses of the file) and one for the cover (`qcoverOk`, orders of %d quantities).  The files of
record (md5 in `prover/lanes/LLEANQR/covers.json`) are read through their pruned copies in
`lean/.lake/qr/` (`qr_make.py --lrat`: the cuts that the refutation does not use are dropped; S,
minagr, hyps, nodes, auts unchanged), with compact LRAT proofs.  No Mathlib.
-/
import Erdos811.Cover.QCheck
import Erdos811.LratZ

open Erdos811.Engine Erdos811.Census Erdos811.Cover

namespace Erdos811.Cert.ClassAQR
''' % (res, M, c['stab'], len(c['Q']))]
        for k, r in enumerate(c['regions']):
            n = 'r%d_%d' % (res, k)
            b = base(r['file'])
            rr = recs[r['file']]
            out.append(f'''
/-- `{os.path.basename(r['file'])}` (pruned: {rr['kept']} of {rr['cuts']} cuts, md5 {rr['json_md5']}; proof by {rr['solver']}). -/
def H_{n} : List TableHyp :=
  {lst(r['H'], hyp)}

def js_{n} : String := include_str "../../../.lake/qr/{b}.json"
def lz_{n} : String := include_str "../../../.lake/qr/{b}.lratz"

theorem check_{n} : checkCertH js_{n} (LratZ.decodeLratZ lz_{n}) (cellsOfMask {M}) H_{n} 6 = true := by
  native_decide

def C_{n} : List HCert :=
  {lst(r['certs'], hcert)}
''')
        regs = lst(range(len(c['regions'])), lambda k: '(H_r%d_%d, C_r%d_%d)' % (res, k, res, k))
        out.append(f'''
def Q_r{res} : List Quant :=
  {lst(c['Q'], quant)}

def St_r{res} : List SCert :=
  {lst(c['strict'], scert)}

/-- **The cover of residue {res}**: {len(c['regions'])} regions, {len(c['Q'])} quantities, {len(c['strict'])} strict relations. -/
theorem cover_r{res} : qcoverOk {M} Q_r{res} St_r{res}
    {regs} = true := by
  native_decide

end Erdos811.Cert.ClassAQR
''')
        open(os.path.join(d, 'R%d.lean' % res), 'w').write(''.join(out))

    def chain(items):
        s = 'fun _ h => absurd h List.not_mem_nil'
        for x in reversed(items):
            s = 'List.forall_mem_cons.2 ⟨%s,\n    %s⟩' % (x, s)
        return s
    masks = [c['mask'] for c in covers]
    thm = ['''/-
GENERATED by `lean/scripts/qr_make.py --lean` (lane L-LEAN-QR) — do not edit.

The 51 named supports of lane L-QR (`namedQR`): each excluded by a cover by regions with quantities
(`Cover.Excluded.of_qcoverOk`, `Erdos811/Cover/QSound.lean`) whose regions are excluded by single
instances (`Cover.excludedReg_of_checkCertH`, paper Theorem 5.3(ii)); checker runs in `R<res>.lean`.
-/
import Erdos811.Cover.QSound
import Erdos811.QA.Defs
%s

open Erdos811.Engine Erdos811.Census Erdos811.Cover Erdos811.QA

namespace Erdos811.Cert.ClassAQR
''' % '\n'.join('import Erdos811.Cert.ClassAQR.R%d' % c['res'] for c in covers)]
    for c in covers:
        res, M = c['res'], c['mask']
        for k in range(len(c['regions'])):
            thm.append(f'''
theorem reg_r{res}_{k} : Excluded (hReg (maskSet {M}) H_r{res}_{k}) :=
  excludedReg_of_checkCertH check_r{res}_{k} (by norm_num)
''')
        thm.append(f'''
/-- Residue {res}: `𝒟(S)` is excluded. -/
theorem qr_r{res} : Excluded (suppTables (maskSet {M})) :=
  Excluded.of_qcoverOk cover_r{res}
    ({chain(['reg_r%d_%d' % (res, k) for k in range(len(c['regions']))])})
''')
    thm.append(f'''
/-- The masks of the 51 named supports of lane L-QR. -/
def masksQR : List Nat := {ints(masks)}

set_option maxRecDepth 10000 in
theorem masksQR_excluded : ∀ m ∈ masksQR, Excluded (suppTables (maskSet m)) :=
  {chain(['qr_r%d' % c['res'] for c in covers])}

/-- The records of tag 6 (`namedQR`) have the 51 masks (`native_decide`). -/
theorem namedQR_masks :
    ((allRecs recData).filter fun r => r.tag == 6).all (fun r => masksQR.contains r.img) = true := by
  native_decide

/-- **The 51 named supports of lane L-QR are excluded.** -/
theorem namedQR_excluded : ∀ S ∈ namedQR, Excluded (suppTables S) := by
  intro S hS
  simp only [namedQR, List.mem_map] at hS
  obtain ⟨r, hr, rfl⟩ := hS
  have h := List.all_eq_true.mp namedQR_masks r hr
  exact masksQR_excluded _ (List.contains_iff_mem.mp h)

end Erdos811.Cert.ClassAQR
''')
    open(os.path.join(d, 'All.lean'), 'w').write(''.join(thm))
    # ---- Drops.lean: negative tests, every region of every cover is needed
    dr = ['''/-
GENERATED by `lean/scripts/qr_make.py --lean` (lane L-LEAN-QR) — do not edit.  Negative tests: for
each of the 51 covers, the cover with any one region dropped is rejected by `qcoverOk` (`#guard`,
evaluated; no axioms).  (The minimal covers of `qr_list.py` use only needed regions.)
-/
import Erdos811.Cover.QCheck
%s

open Erdos811.Engine Erdos811.Cover Erdos811.Cert.ClassAQR

namespace Erdos811.Cert.ClassAQR.Drops
''' % '\n'.join('import Erdos811.Cert.ClassAQR.R%d' % c['res'] for c in covers)]
    for c in covers:
        res, M = c['res'], c['mask']
        regs = lst(range(len(c['regions'])), lambda k: '(H_r%d_%d, C_r%d_%d)' % (res, k, res, k))
        dr.append(f'''
#guard (List.range {len(c['regions'])}).all fun i => !qcoverOk {M} Q_r{res} St_r{res}
  ({regs}.eraseIdx i)
''')
    dr.append('\nend Erdos811.Cert.ClassAQR.Drops\n')
    open(os.path.join(d, 'Drops.lean'), 'w').write(''.join(dr))
    print('written', sum(1 for c in covers if all(r['file'] in recs for r in c['regions'])), 'modules, All.lean, Drops.lean')


if __name__ == '__main__' and '--lean' in sys.argv:
    lean_modules(json.load(open(os.path.join(REC, 'covers.json'))))
