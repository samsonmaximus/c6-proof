# killtest.py (L-QD): the engine must NOT refute configurations cut out of real families.
#   A. LQB/data/models (116 verified families, u = words[0], v = words[1]):  build an instance from REALISED nodes only
#      (level 1: a family word covering some (a,b)-row in colour c; level 2: a family word covering some row of a present
#      (u,v,p)-type in colour c'), min-agreement on iff every pair inside the chosen nodes satisfies sc-or-agr>=t.
#      Run the engine: must be FEASIBLE (or UNKNOWN).  Then every cut the engine produced is evaluated on the true
#      presence sets / guards of the family (direct test of the cut rule).
#   B. split families F_B at N = 12 (covering, RF, all pairs sc): random pairs (u,v); the COMPLETE designs of gen.py
#      (every coverage cell) must be FEASIBLE.
import sys, os, json, glob, random, itertools, time
import numpy as np
import dq, gen
def sc(sup):
    return any(all((a in B) == (b in B) for a, b in sup) or all((a in B) != (b in B) for a, b in sup) for B in itertools.combinations(range(6), 3))
def agr(p, q): return sum(a == b for a, b in zip(p, q))
def realised(words, rnd, minagr, max1=14, max2=3, depth2=True):
    u, v = words[0], words[1]; N = len(u); S = set(zip(u, v)); t = agr(u, v); I = dq.Inst(S, minagr=minagr); W = {0: u, 1: v}
    okpair = lambda p, q: (not minagr) or sc(set(zip(p, q))) or agr(p, q) >= t
    cells = [(a, b, c) for (a, b) in sorted(S) for c in range(6) if c not in (a, b)]; rnd.shuffle(cells); n1 = 0
    for (a, b, c) in cells:
        if n1 >= max1: break
        cand = [w for w in words if any(u[x] == a and v[x] == b and w[x] == c for x in range(N)) and okpair(u, w) and okpair(v, w)]
        if not cand: continue
        p = rnd.choice(cand); n = I.add_cov(0, (a, b), c); W[I.nodes[n]['new'][0]] = p; n1 += 1
        if not depth2: continue
        types = sorted(set(zip(u, v, p))); rnd.shuffle(types); types.sort(key=lambda s: not (s[0] == s[1] == s[2])); k2 = 0
        for sig in types:
            if k2 >= max2: break
            for c2 in rnd.sample(range(6), 6):
                if c2 in sig: continue
                cand = [w for w in words if any((u[x], v[x], p[x]) == sig and w[x] == c2 for x in range(N)) and okpair(u, w) and okpair(v, w) and okpair(p, w)]
                if cand:
                    m = I.add_cov(n, sig, c2); W[I.nodes[m]['new'][0]] = rnd.choice(cand); k2 += 1; break
    I.finalize(); return I, W, t
def eval_cuts(I, W, t):
    """every cut clause must be true on the real configuration."""
    pres = {n['id']: set(zip(*[W[x] for x in n['words']])) for n in I.nodes}; bad = 0; tot = 0
    for rec, sy in I.cuts:
        types, guards, trg = I.cut_clause(rec); tot += 1
        okc = any(tuple(int(x) for x in I.T[n][ti]) in pres[n] for n, ti in types) or any(agr(W[i], W[j]) < t for i, j in guards)
        if not okc: bad += 1
    return tot, bad
if __name__ == '__main__':
    mode = sys.argv[1]; rnd = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1); tl = float(sys.argv[3]) if len(sys.argv) > 3 else 40
    out = open('/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqd/killtest_%s.jsonl' % mode, 'a'); cnt = {}
    if mode == 'A':
        files = sorted(glob.glob('/home/user/erdos811-workspace/prover/lanes/LQB/data/models/*.json'))
        for f in files:
            J = json.load(open(f)); ws = J.get('words');
            if isinstance(ws, (list, tuple)) and len(ws) == 2 and isinstance(ws[1], list): ws = ws[1]
            if not ws or not isinstance(ws[0], str): cnt['skipped'] = cnt.get('skipped', 0) + 1; continue
            words = [tuple(int(c) for c in w) for w in ws]
            prof = {tuple(w.count(c) for c in range(6)) for w in words}
            if len(prof) != 1: cnt['skipped (no common colour profile)'] = cnt.get('skipped (no common colour profile)', 0) + 1; continue
            kap = prof.pop(); padded = len(set(kap)) > 1
            if padded:            # unbalanced kappa-world (L-QB): pad with pinned rows (padding lemma) to a balanced family
                K = max(kap); pad = tuple(c for c in range(6) for _ in range(K - kap[c])); words = [w + pad for w in words]
            if 'minpair' in sys.argv:      # (u,v) := a non-sc pair of minimum agreement of the family (then the rule of record holds)
                ns = [(agr(p, q), i, j) for (i, p), (j, q) in itertools.combinations(list(enumerate(words)), 2) if not sc(set(zip(p, q)))]
                if ns:
                    _, i, j = min(ns); words = [words[i], words[j]] + [w for x, w in enumerate(words) if x not in (i, j)]
            u, v = words[0], words[1]; t = agr(u, v)
            minagr = all(sc(set(zip(p, q))) or agr(p, q) >= t for p, q in itertools.combinations(words, 2))
            t0 = time.time(); I, W, t = realised(words, rnd, minagr); res, it = I.run(tlimit=tl); tot, bad = eval_cuts(I, W, t)
            rec = dict(file=os.path.basename(f), N=len(u), padded=padded, nwords=len(words), minagr=minagr, nodes=len(I.nodes), result=res, cuts=tot, cuts_violated=bad, unverified=I.unverified, sec=round(time.time() - t0, 1))
            print(json.dumps(rec), flush=True); out.write(json.dumps(rec) + '\n'); cnt[res] = cnt.get(res, 0) + 1; cnt['violated'] = cnt.get('violated', 0) + bad
    if mode == 'B':
        k = 2; R = list(range(6)); half = sorted(set(itertools.permutations([0, 0, 1, 1, 2, 2]))); half2 = [tuple(c + 3 for c in h) for h in half]
        fam = [h + g for h in half for g in half2] + [g + h for h in half for g in half2]
        for trial in range(int(sys.argv[4]) if len(sys.argv) > 4 else 12):
            u, v = rnd.sample(fam, 2); S = set(zip(u, v))
            for design in ('L1', 'L2g'):
                t0 = time.time(); rec, I = gen.run(S, design, tl, tag='split N=12 pair %d' % trial); rec['S'] = sorted(S)
                # realised sub-configuration + cut evaluation
                I2, W, t = realised([u, v] + rnd.sample(fam, 400), rnd, True); r2, _ = I2.run(tlimit=tl); tot, bad = eval_cuts(I2, W, t)
                rec.update(realised_result=r2, realised_cuts=tot, realised_cuts_violated=bad); rec.pop('D', None)
                print(json.dumps(rec), flush=True); out.write(json.dumps(rec) + '\n'); cnt[(design, rec['result'])] = cnt.get((design, rec['result']), 0) + 1; cnt['violated'] = cnt.get('violated', 0) + bad
    if mode == 'C':          # join designs (t3.py) on split-family pairs: must be FEASIBLE
        import t3
        half = sorted(set(itertools.permutations([0, 0, 1, 1, 2, 2]))); half2 = [tuple(c + 3 for c in h) for h in half]
        fam = [h + g for h in half for g in half2] + [g + h for h in half for g in half2]
        for trial in range(int(sys.argv[4]) if len(sys.argv) > 4 else 8):
            u, v = rnd.sample(fam, 2); S = set(zip(u, v)); rows = rnd.sample(sorted(S), 2); t0 = time.time()
            I = t3.build(S, rows); res, it = I.run(tlimit=tl)
            rec = dict(S=sorted(S), rows=rows, nodes=len(I.nodes), result=res, cuts=len(I.cuts), unverified=I.unverified, sec=round(time.time() - t0, 1))
            print(json.dumps(rec), flush=True); out.write(json.dumps(rec) + '\n'); cnt[res] = cnt.get(res, 0) + 1
    print('SUMMARY', {str(k): v for k, v in cnt.items()})
