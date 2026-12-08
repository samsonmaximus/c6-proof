# r45_master.py (REF_45, part B): the 355 cubes and the master formula of forcing class (a), own code.
#   python3 r45_master.py cubes     : the three cube batches (F_std from the cube engine's cut pool, my encoder r45lib.Std3)
#                                     md5 against LQH/results_uni.jsonl lines 1-3, CaDiCaL + DRAT + drat-trim
#   python3 r45_master.py master    : master CNF in the lane's layout (md5 against line 4), plus my two reduced masters
#                                     (unit clauses for the cells of P33 = (012)(345), resp. P6 = (012345)):
#                                     CaDiCaL + DRAT + drat-trim
#   python3 r45_master.py export    : cubes and listed supports as text for r45_enum.c
# Input data: LQH/qa_state/state_af.pkl (cubes, R, cut pool).  No lane code imported.
import sys, os, json, pickle, itertools, hashlib, subprocess, time
import r45lib as L
ROOT = '/home/user/erdos811-workspace'; LQH = ROOT + '/prover/lanes/LQH'; HERE = ROOT + '/prover/lanes/REF_45'
SP = '/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/ref45'
CAD = ROOT + '/solvers/cadical/build/cadical'; DT = ROOT + '/solvers/drat-trim/drat-trim'
st = pickle.load(open(LQH + '/qa_state/state_af.pkl', 'rb')); cubes = st['cubes']; R = st['R']
recs = {ln: json.loads(l) for ln, l in enumerate(open(LQH + '/results_uni.jsonl'), 1) if ln <= 4}
COL = range(6)
def sline(o):
    for x in o.replace('\r', '\n').split('\n'):
        if x.startswith('s '): return x.strip()
    return 'none'
def certify(name, fn, tmo=2400):
    t0 = time.time()
    o = subprocess.run(['nice', '-n', '10', 'timeout', str(tmo), CAD, '--no-binary', '-q', fn, fn + '.drat'], capture_output=True, text=True).stdout
    res = sline(o); t1 = time.time(); chk = 'none'; pb = os.path.getsize(fn + '.drat') if os.path.exists(fn + '.drat') else 0
    if res == 's UNSATISFIABLE':
        chk = sline(subprocess.run(['nice', '-n', '10', 'timeout', str(tmo), DT, fn, fn + '.drat', '-t', str(tmo - 60)], capture_output=True, text=True, errors='replace').stdout)
    if os.path.exists(fn + '.drat'): os.remove(fn + '.drat')
    return dict(result=res, check=chk, solve_s=round(t1 - t0, 1), check_s=round(time.time() - t1, 1), proof_bytes=pb)
def checks_on_cubes():
    assert len(cubes) == 355 and len(R) == 179 and len(set(R)) == 179
    for (std, level, core) in cubes:
        assert std in ('off', 'diag') and level in (1, 2)
        assert all(1 <= abs(l) <= 36 for l in core) and len({abs(l) for l in core}) == len(core)
        assert (2 if std == 'off' else 1) in core, 'cube does not force the standard cell'     # S(0,1) = var 2, S(0,0) = var 1
if sys.argv[1] == 'cubes':
    checks_on_cubes(); out = []
    for k, (std, level) in enumerate((('off', 1), ('diag', 1), ('diag', 2)), 1):
        sel = [c for c in cubes if c[0] == std and c[1] == level]; r = recs[k]
        assert r['std'] == std and r['level'] == level and r['cubes'] == len(sel)
        F = L.Std3((0, 1, 2) if std == 'off' else (0, 0, 1), st['engine']['cuts_' + std])
        cl = list(F.clauses()); cl.append([109] if level == 2 else [-109]); top = F.NV; big = []
        for (_, _, core) in sel:
            top += 1; big.append(top)
            for l in core: cl.append([-top, int(l)])          # t_i -> every literal of cube_i
        cl.append(big)
        txt = 'p cnf %d %d\n' % (top, len(cl)) + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cl)
        fn = '%s/cubes_%s_L%d.cnf' % (SP, std, level); open(fn, 'w').write(txt)
        rec = dict(line=k, tag=r['tag'], std=std, level=level, m=('+m' if level == 2 else '-m'), cubes=len(sel), ncuts=F.ncuts, my_md5=L.md5(txt), lane_md5=r['md5'],
                   md5_equal=(L.md5(txt) == r['md5']), header='p cnf %d %d' % (top, len(cl)), lane_header=r['header'],
                   clauses_in_file=sum(1 for x in txt.split('\n')[1:] if x.endswith(' 0')), header_clauses=len(cl))
        rec.update(certify(r['tag'], fn)); os.remove(fn); out.append(rec); print(json.dumps(rec), flush=True)
    json.dump(out, open(HERE + '/cubes_batches.json', 'w'), indent=1)
def lit_image(l, g):
    """image of a signed S-literal under a cell map g (r45lib.cellmap)"""
    return (g[abs(l) - 1] + 1) * (1 if l > 0 else -1)
def ctype(p):
    seen = set(); out = []
    for i in COL:
        if i in seen: continue
        n = 0; j = i
        while j not in seen: seen.add(j); j = p[j]; n += 1
        out.append(n)
    return tuple(sorted(out))
def master_clauses():
    """ADM (class af) in the lane's variable layout, then the blocking clauses (as an insertion-ordered list of tuples)"""
    cl = []; nv = 36
    # TS: for every cell a witness permutation matrix X inside S through it (if the cell is in S)
    for cell in range(36):
        X = list(range(nv + 1, nv + 37)); nv += 36
        for a in COL: cl.append([-(cell + 1)] + [X[6 * a + b] for b in COL])                       # a witness cell in every row
        for b in COL:
            for a1, a2 in itertools.combinations(COL, 2): cl.append([-X[6 * a1 + b], -X[6 * a2 + b]])   # at most one per column
        for i in range(36): cl.append([-X[i], i + 1])                                              # witness inside S
        cl.append([-(cell + 1), X[cell]])                                                          # through the cell
    cl.append(list(range(1, 37)))                                                                  # S not empty
    for B in itertools.combinations(COL, 3):                                                       # NSC: 20 masks
        if 0 not in B: continue
        blk = [6 * a + b + 1 for a in COL for b in COL if (a in B) == (b in B)]; anti = [6 * a + b + 1 for a in COL for b in COL if (a in B) != (b in B)]
        cl.append(anti); cl.append(blk)
    cl.append([-(7 * a + 1) for a in COL])                                                         # A: a diagonal cell absent
    fv = []                                                                                        # F: a permutation of type (3,3) or (6)
    for p in L.ORD6:
        if ctype(p) in ((3, 3), (6,)):
            nv += 1; fv.append(nv)
            for a in COL: cl.append([-nv, 6 * a + p[a] + 1])
    assert len(fv) == 160; cl.append(fv)
    block = []
    for (_, _, core) in cubes:
        for g in L.GROUP: block.append(tuple(sorted(-lit_image(int(l), g) for l in core)))
    for mask in sorted(set(R)):
        full = [(i + 1) if (mask >> i) & 1 else -(i + 1) for i in range(36)]
        for g in L.GROUP: block.append(tuple(sorted(-lit_image(l, g) for l in full)))
    return cl, nv, block
if sys.argv[1] == 'master':
    checks_on_cubes(); out = {}
    cl, nv, block = master_clauses()
    bset = set()
    for c in block: bset.add(c)              # same insertion order as the lane's file; Python set iteration order of the lane
    ncube_img = len(set(block[:355 * 1440])); nlist_img = len(set(block[355 * 1440:]))
    full = cl + [list(c) for c in bset]
    fn = SP + '/master_lane_layout.cnf'
    with open(fn, 'w') as f:
        f.write('p cnf %d %d\n' % (nv, len(full)))
        for i in range(0, len(full), 100000): f.write(''.join(' '.join(map(str, c)) + ' 0\n' for c in full[i:i + 100000]))
    m = subprocess.run(['md5sum', fn], capture_output=True, text=True).stdout.split()[0]; os.remove(fn)
    out['lane_layout'] = dict(header='p cnf %d %d' % (nv, len(full)), my_md5=m, lane_md5=recs[4]['md5'], lane_header=recs[4]['header'], md5_equal=(m == recs[4]['md5']),
                              adm_clauses=len(cl), blocking_clauses=len(bset), distinct_cube_images=ncube_img, distinct_listed_images=nlist_img)
    print(json.dumps(out['lane_layout']), flush=True)
    for name, W in (('P33', (1, 2, 0, 4, 5, 3)), ('P6', (1, 2, 3, 4, 5, 0))):
        red = cl + [[6 * a + W[a] + 1] for a in COL] + [list(c) for c in sorted(bset)]
        fn = '%s/master_%s.cnf' % (SP, name)
        with open(fn, 'w') as f:
            f.write('p cnf %d %d\n' % (nv, len(red)))
            for i in range(0, len(red), 100000): f.write(''.join(' '.join(map(str, c)) + ' 0\n' for c in red[i:i + 100000]))
        rec = dict(name=name, header='p cnf %d %d' % (nv, len(red)), md5=subprocess.run(['md5sum', fn], capture_output=True, text=True).stdout.split()[0],
                   clauses_in_file=int(subprocess.run('grep -c " 0$" %s' % fn, shell=True, capture_output=True, text=True).stdout) , header_clauses=len(red))
        rec.update(certify(name, fn)); out[name] = rec; print(json.dumps(rec), flush=True)
        # vacuity controls: without the listed supports, and without the cubes -> SAT expected
        for ctl, keep in (('without_listed', [c for c in sorted(bset) if len(c) < 36]), ('without_cubes', [c for c in sorted(bset) if len(c) == 36])):
            red2 = cl + [[6 * a + W[a] + 1] for a in COL] + [list(c) for c in keep]
            with open(fn, 'w') as f:
                f.write('p cnf %d %d\n' % (nv, len(red2)))
                for i in range(0, len(red2), 100000): f.write(''.join(' '.join(map(str, c)) + ' 0\n' for c in red2[i:i + 100000]))
            o = subprocess.run(['nice', '-n', '10', 'timeout', '600', CAD, '-q', '-n', fn], capture_output=True, text=True).stdout
            out[name][ctl] = sline(o); print(name, ctl, out[name][ctl], flush=True)
        os.remove(fn)
    json.dump(out, open(HERE + '/master.json', 'w'), indent=1)
if sys.argv[1] == 'export':
    checks_on_cubes()
    with open(HERE + '/af_cubes.txt', 'w') as f:
        f.write('%d %d\n' % (len(cubes), len(R)))
        for (std, level, core) in cubes:
            pos = sum(1 << (l - 1) for l in core if l > 0); neg = sum(1 << (-l - 1) for l in core if l < 0)
            f.write('%d %d %d %d\n' % (pos, neg, 0 if std == 'off' else 1, level))
        for mask in R: f.write('%d\n' % mask)
    print('exported', len(cubes), len(R))
