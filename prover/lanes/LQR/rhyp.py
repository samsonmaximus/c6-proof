# rhyp.py (L-QR): hypothesis builders.  ordering hypotheses "the leaves d and c2 are the smallest", for missing colour m.
#   both(S, m, small, others, rows=True, cols=True): D(m,x) <= D(m,g) and D(x,m) <= D(g,m) for x in small, g in others (only where both cells are in S;
#   a comparison whose left cell is absent is trivially true and is skipped; one whose right cell is absent while the left is present is
#   contradictory and raises).
def order(S, m, small, others, rows=True, cols=True):
    hyps = []
    for x in small:
        for g in others:
            for side, on in ((0, rows), (1, cols)):
                if not on: continue
                lo = (m, x) if side == 0 else (x, m); hi = (m, g) if side == 0 else (g, m)
                if lo not in S: continue
                if hi not in S: raise ValueError('contradictory hypothesis %s <= %s' % (lo, hi))
                hyps.append(({hi: 1, lo: -1}, 0))
    return hyps
def spec(hyps):
    return ';'.join('+'.join('%d%d' % k for k, v in co.items() if v < 0 for _ in range(-v)) + '<=' + '+'.join('%d%d' % k for k, v in co.items() if v > 0 for _ in range(v)) for co, ka in hyps)
