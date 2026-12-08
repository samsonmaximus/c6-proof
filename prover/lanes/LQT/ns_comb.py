#!/usr/bin/env python3
"""ns_comb.py: second pass on the regions (cover by the two largest active diagonal cells) left open for a class.
 If the class has a closed upper m-range [theta*lam, lam] (ns_m_closed.json), the region is rerun with the extra hypothesis m <= theta*lam (the rest of the region is covered by the m-interval certificates);
 first diagonal mode, then full mode.  Without a closed m-range: full mode on the region.     python3 ns_comb.py cls ...     Records: nscheme2.jsonl, ns_comb.jsonl"""
import sys, os, json, subprocess, time
from fractions import Fraction as Fr
import dq, ns_m
HERE = os.path.dirname(os.path.abspath(__file__)); T = {t['cls']: t for t in json.load(open('targets.json'))}; RC = json.load(open('ns_reg_closed.json'))['status']; MC = json.load(open('ns_m_closed.json'))['closed_ranges']
for c in sys.argv[1:]:
    c = int(c); n = 'c%d' % c; rows = T[c]['rows']; th = None
    for lo, hi in MC.get(n, []):
        if hi == '1': th = Fr(lo)
    extra = []; b = ns_m.block(dq.parse_S(rows))
    if th is not None: extra = ['rtag=mle%s' % str(th).replace('/', 'o')] + ['hyp=' + h for h in ns_m.hyps(b[0], b[1], Fr(0), th)]
    for reg in RC[n]['open']:
        res = []
        for mode, budget in ((('diag', '100'), ('full', '300')) if th is not None else (('full', '300'),)):
            t0 = time.time(); p = subprocess.run(['nice', '-n', '10', 'python3', os.path.join(HERE, 'nscheme2.py'), n, rows, '20', 'mode=' + mode, 'regions', 'sym', 'trees=none,ac', 'first', 'budget=' + budget, 'only=%s,%s' % (reg[1], reg[3])] + extra, capture_output=True, text=True, cwd=HERE)
            line = [l for l in p.stdout.splitlines() if 'CLOSING' in l or 'already' in l]; closed = bool(line) and ('CLOSING: [(' in line[-1] or 'closed = True' in line[-1]); res.append((mode, closed, round(time.time() - t0, 1), (line[-1][-60:] if line else p.stderr[-200:])))
            if closed: break
        out = dict(cls=c, region=reg, m_le=(str(th) if th is not None else None), runs=res, closed=res[-1][1]); open(os.path.join(HERE, 'ns_comb.jsonl'), 'a').write(json.dumps(out) + '\n'); print(c, reg, 'm<=%s' % th, [(m, 'CLOSED' if cl else 'open', s) for m, cl, s, _ in res], flush=True)
