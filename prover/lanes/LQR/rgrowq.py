# rgrowq.py (L-QR): queue of growth runs (rgrow.py) for the pair orbits of a scheme that are not settled yet.  Resumable.
#   python3 rgrowq.py idx,idx,... cap OUT.jsonl [scheme=diag] [mode=out] [budget=1150]
#   One (orbit, orientation) per run; round 0 of the growth is the hand design T(d,c2).
import sys, json, os, time
import rlist, rtree, rsum, rgrow
ids = [int(x) for x in sys.argv[1].split(',')]; cap = float(sys.argv[2]); out = sys.argv[3]; scheme = 'diag'; mode = 'out'; budget = 1150; maxatt = 1
for a in sys.argv[4:]:
    if a.startswith('scheme='): scheme = a[7:]
    if a.startswith('mode='): mode = a[5:]
    if a.startswith('budget='): budget = float(a[7:])
    if a.startswith('maxatt='): maxatt = int(a[7:])
L = rlist.load('all'); t00 = time.time(); done = {}; att = {}
SCR = rtree.SCR
for f in ('sum.jsonl', 'sumB.jsonl', 'diag.jsonl', 'diagA.jsonl', 'growq.jsonl', 'growqB.jsonl', 'diagN2.jsonl', 'growqN2.jsonl', 'growx.jsonl'):
    if os.path.exists(SCR + f):
        for r in map(json.loads, open(SCR + f)):
            if r.get('scheme', 'sum') != scheme: continue
            k = (r['idx'], r['d'], r['c2']); isg = 'rounds' in r
            if r['result'] in ('INFEASIBLE', 'EMPTY-REGION'): done[k] = 'ok'
            elif isg and r.get('mode') == mode and done.get(k) != 'ok':
                att[k] = att.get(k, 0) + 1
                if r['result'] != 'UNKNOWN' or att[k] >= maxatt: done[k] = 'grown'
for i in ids:
    S = L[i]['S']; m = L[i]['miss'][0] if len(L[i]['miss']) == 1 else None
    for P, orb in rsum.pair_orbits(S, m, scheme):
        if any(done.get((i, d, c2)) == 'ok' for d, c2 in (P, P[::-1])): continue
        for d, c2 in ((P[::-1],) if os.path.exists('ONE_ORIENTATION') else (P[::-1], P)):      # flag file: try only the first orientation (time budget)
            if done.get((i, d, c2)) == 'grown': continue
            if time.time() - t00 > 30: sys.exit(3)            # one long run per invocation (each invocation <= 20 min)
            tag = 'r%d_%s_grow_%d%d_%s' % (i, scheme, d, c2, mode); t0 = time.time()
            try: cell, c, L2, hyps = rsum.instance(S, m, d, c2, 'hand', scheme)
            except ValueError as ex: rec = dict(tag=tag, result='EMPTY-REGION', why=str(ex))
            else:
                res, rec = rgrow.grow(S, [(cell, c)], hyps, cap, tag, l2={0: L2}, mode=mode, export='certs/%s.json' % tag, verbose=False, state=(SCR + tag + '.state') if maxatt > 1 else None)
                rec['hyps'] = [[[[list(k), v] for k, v in co.items()], ka] for co, ka in hyps]
            rec.update(idx=i, d=d, c2=c2, scheme=scheme, mode=mode, orbit=orb, cap=cap, sec=round(time.time() - t0, 1))
            if 'rounds' not in rec: rec['rounds'] = []
            open(out, 'a').write(json.dumps(rec) + '\n'); print(json.dumps({k: v for k, v in rec.items() if k not in ('l2', 'types', 'hyps', 'rounds', 'l1')})[:300], [(r['nodes'], r['result']) for r in rec['rounds']], flush=True)
            done[(i, d, c2)] = 'ok' if rec['result'] in ('INFEASIBLE', 'EMPTY-REGION') else 'grown'
            if rec['result'] == 'UNKNOWN' and maxatt > 1: sys.exit(3)        # resume (or move on) in the next invocation
            if done[(i, d, c2)] == 'ok': break
sys.exit(0)
