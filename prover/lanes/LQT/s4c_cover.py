#!/usr/bin/env python3
"""s4c_cover.py (L-QT): triangle certificates for the 4-leaf star with centre on shells of D-space.
 D-space: n_l = D(0,l) = D(l,0) (l = 1..4), centre D(0,0) = lam - n > 0, n = n_1+..+n_4, D(l,l) = lam - n_l, D(5,5) = lam.
 Region  R(lo, hi) [percent of lam]:   n_1 <= n_2 <= n_3 <= n_4   and   lo*lam <= 100*n <= hi*lam.
 (The ordering is without loss of generality: every permutation of the leaves 1..4 is in Stab(S), TPROOF section 6.)
 Triangle (default): (g1,c1,g2,c2,g3,c3) = (1,0,5,4,2,3), classes A_1, A_5, A_2  (the two smallest leaves and the neutral colour).
   python3 s4c_cover.py weights DESIGN LO HI [q] [tl]        minimal infeasible weights per link by bisection (D free in the region)
   python3 s4c_cover.py make DESIGN LO HI a1 a2 a3 q [tl]    build the bundle
   python3 s4c_cover.py auto DESIGN LO STEP [q] [tl]         grow shells from LO upward in steps of STEP percent, as long as the three minimal weights sum to <= q
"""
import sys, json, os, time
import dq, tri, mkbundle
from s4c import S4C
HERE = os.path.dirname(os.path.abspath(__file__)); LOG = os.path.join(HERE, 's4c_cover.jsonl')
COL = (1, 0, 5, 4, 2, 3); CLS = [[(1, 1)], [(5, 5)], [(2, 2)]]

def region(lo, hi, order=True):
    hy = []
    if order:
        for a, b in ((1, 2), (2, 3), (3, 4)): hy += [({(0, b): 1, (0, a): -1}, 0), ({(b, 0): 1, (a, 0): -1}, 0)]
    if lo > 0: hy += [({(0, l): 100 for l in (1, 2, 3, 4)}, lo), ({(l, 0): 100 for l in (1, 2, 3, 4)}, lo)]
    if hi < 100: hy += [({(0, l): -100 for l in (1, 2, 3, 4)}, -hi), ({(l, 0): -100 for l in (1, 2, 3, 4)}, -hi)]
    return hy

def weights(design, lo, hi, q=64, tl=300, col=COL, cls=CLS):
    hy = region(lo, hi); g = {1: col[0], 2: col[2], 3: col[4]}; c = {1: col[1], 2: col[3], 3: col[5]}; out = {}
    for i in (1, 2, 3):
        j = tri.TGT[i]; t0 = time.time(); e, st, cache = tri.max_eps(S4C, hy, cls[i - 1][0], c[i], cls[j - 1], g[j], design, q, tl)
        out[i] = dict(emax=e, status=st, kill=(None if st in ('full', 'unknown') else int(round(e * q)) + 1), sec=round(time.time() - t0, 1))
    rec = dict(what='weights', design=design, lo=lo, hi=hi, q=q, colours=col, links=out, total=(None if any(o['kill'] is None for o in out.values()) else sum(o['kill'] for o in out.values())))
    open(LOG, 'a').write(json.dumps(rec) + '\n'); return rec

def make(design, lo, hi, a, q, tl=900, col=COL, cls=CLS, designs=None):
    name = 'S4c_%s_n%02d_%02d' % (design, lo, hi)
    cls = [[(col[0], col[0])], [(col[2], col[2])], [(col[4], col[4])]]
    st = ('4-leaf star with centre, hub 0, leaves 1..4, neutral 5; region n_1<=n_2<=n_3<=n_4, %d%% <= n/lam <= %d%%; triangle classes A_%d, A_%d, A_%d, colours %s, weights %s/%d, designs %s' % (lo, hi, col[0], col[2], col[4], list(col), list(a), q, designs or design))
    ok, info = mkbundle.make(name, S4C, region(lo, hi), cls, col, a, q, design, tl, statement=st, designs=designs)
    rec = dict(what='make', design=design, lo=lo, hi=hi, a=list(a), q=q, ok=ok, info={k: v for k, v in info.items() if k != 'records'}, recs=[{k: r[k] for k in ('name', 'result', 'cuts', 'sec', 'unverified')} | ({'D': r['D']} if 'D' in r else {}) for r in info['records']])
    open(LOG, 'a').write(json.dumps(rec) + '\n'); return rec

def spread(k, q):
    """weights >= minimal kill weights k with sum <= q: give the slack to the links in proportion."""
    a = list(k); slack = q - sum(a); i = 0
    while slack > 0: a[i % 3] += 1; slack -= 1; i += 1
    return a

if __name__ == '__main__':
    cmd, design = sys.argv[1], sys.argv[2]
    if cmd == 'weights':
        lo, hi = int(sys.argv[3]), int(sys.argv[4]); q = int(sys.argv[5]) if len(sys.argv) > 5 else 64; tl = float(sys.argv[6]) if len(sys.argv) > 6 else 300
        print(json.dumps(weights(design, lo, hi, q, tl)), flush=True)
    if cmd == 'make':
        lo, hi = int(sys.argv[3]), int(sys.argv[4]); a = tuple(map(int, sys.argv[5:8])); q = int(sys.argv[8]); tl = float(sys.argv[9]) if len(sys.argv) > 9 else 900
        print(json.dumps(make(design, lo, hi, a, q, tl, designs=({1: 'one', 2: 'sub', 3: 'sub'} if design == 'mix' else None))), flush=True)
    if cmd == 'auto':
        lo, step = int(sys.argv[3]), int(sys.argv[4]); q = int(sys.argv[5]) if len(sys.argv) > 5 else 64; tl = float(sys.argv[6]) if len(sys.argv) > 6 else 300
        while lo < 100:
            best = None; hi = min(100, lo + step); st = step
            while True:
                r = weights(design, lo, hi, q, tl); print(json.dumps(r), flush=True)
                if r['total'] is not None and r['total'] <= q: best = (hi, r); break
                st = st // 2
                if st < 1: break
                hi = lo + st
            if best is None: print('STOP at %d' % lo, flush=True); break
            hi, r = best; a = spread([r['links'][i]['kill'] for i in (1, 2, 3)], q); m = make(design, lo, hi, a, q, max(tl, 600)); print(json.dumps(m), flush=True)
            if not m['ok']: print('STOP (bundle failed) at %d' % lo, flush=True); break
            lo = hi
    if cmd == 'make2':        # make2 TAG LO HI a1 a2 a3 q tl g1 c1 g2 c2 g3 c3 d1 d2 d3
        lo, hi = int(sys.argv[3]), int(sys.argv[4]); a = tuple(map(int, sys.argv[5:8])); q = int(sys.argv[8]); tl = float(sys.argv[9]); col = tuple(map(int, sys.argv[10:16])); ds = sys.argv[16:19]
        print(json.dumps(make(design, lo, hi, a, q, tl, col=col, designs={1: ds[0], 2: ds[1], 3: ds[2]})), flush=True)
    if cmd == 'make3':        # make3 TAG LO HI a1 a2 a3 q tl g1 c1 g2 c2 g3 c3 d1 d2 d3 NAME EXTRA...   (EXTRA: 'a*X>=b*Y' meaning a*n_X >= b*n_Y)
        import linkx
        lo, hi = int(sys.argv[3]), int(sys.argv[4]); a = tuple(map(int, sys.argv[5:8])); q = int(sys.argv[8]); tl = float(sys.argv[9]); col = tuple(map(int, sys.argv[10:16])); ds = sys.argv[16:19]
        name = sys.argv[19]; ex = sys.argv[20:]; hy = region(lo, hi) + linkx.extra(ex); cls = [[(col[0], col[0])], [(col[2], col[2])], [(col[4], col[4])]]
        st = ('4-leaf star with centre, hub 0, leaves 1..4, neutral 5; region n_1<=n_2<=n_3<=n_4, %d%% <= n/lam <= %d%%, and %s (a*X>=b*Y means a*n_X >= b*n_Y); triangle classes A_%d, A_%d, A_%d, colours %s, weights %s/%d, designs %s' % (lo, hi, ex, col[0], col[2], col[4], list(col), list(a), q, ds))
        ok, info = mkbundle.make(name, S4C, hy, cls, col, a, q, 'one', tl, statement=st, designs={1: ds[0], 2: ds[1], 3: ds[2]})
        rec = dict(what='make', name=name, design=design, lo=lo, hi=hi, extra=ex, a=list(a), q=q, ok=ok, info={k: v for k, v in info.items() if k != 'records'}, recs=[{k: r[k] for k in ('name', 'result', 'cuts', 'sec', 'unverified')} | ({'D': r['D']} if 'D' in r else {}) for r in info['records']])
        open(LOG, 'a').write(json.dumps(rec) + '\n'); print(json.dumps(rec), flush=True)
