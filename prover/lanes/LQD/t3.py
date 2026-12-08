# t3.py (L-QD): target 3.  Designs with JOIN nodes (two coverage words chosen on the SAME row).
#   rowgroup(I, (a,b), colours): cov words s_c (c in colours) on one row of type (a,b), plus the 4-word join nodes
#   (u,v,s_c,s_c') with requirement (a,b,c,c').  Different row groups are coupled through D only.
#   python3 t3.py NAME 'a,b a,b ...' [tl] [l1]      (l1: also add every level-1 cell as an independent word)
import sys, time, json, itertools
sys.path.insert(0, '/home/user/erdos811-workspace/prover/lanes/LQB')
import dq
def supp(name):
    import dlist
    k, D = dlist.DL[name]; return {(a, b) for a in range(6) for b in range(6) if D[a][b]}
def rowgroup(I, cell, colours=None, joins=True):
    a, b = cell; colours = colours or [c for c in range(6) if c not in (a, b)]
    ns = {c: I.add_cov(0, (a, b), c) for c in colours}
    if joins:
        for c1, c2 in itertools.combinations(colours, 2): I.add_join([ns[c1], ns[c2]], req=(a, b, c1, c2))
    return ns
def build(S, rows, minagr=True, hyps=(), joins=True, l1=False):
    I = dq.Inst(S, minagr=minagr, hyps=hyps)
    for cell in rows: rowgroup(I, cell, joins=joins)
    if l1:
        for (a, b) in sorted(S):
            for c in range(6):
                if c not in (a, b): I.add_cov(0, (a, b), c)
    I.finalize(); return I
if __name__ == '__main__':
    name = sys.argv[1]; rows = [tuple(map(int, x.split(','))) for x in sys.argv[2].split()]; tl = float(sys.argv[3]) if len(sys.argv) > 3 else 600
    S = supp(name); t0 = time.time(); I = build(S, rows, joins='nojoin' not in sys.argv, l1='l1' in sys.argv)
    print('nodes', len(I.nodes), 'words', I.nw, 'clauses', len(I.cl), 'auts', len(I.auts()), flush=True)
    res, it = I.run(tlimit=tl, verbose=50)
    tag = 't3_%s_%s' % (name, '_'.join('%d%d' % r for r in rows)) + ('_nojoin' if 'nojoin' in sys.argv else '') + ('_l1' if 'l1' in sys.argv else '')
    rec = dict(tag=tag, result=res, it=it, cuts=len(I.cuts), unverified=I.unverified, nlp=I.nlp, stat=I.stat, sec=round(time.time() - t0, 1))
    if res == 'FEASIBLE': rec['D'] = {'%d%d' % I.S[t]: round(v, 4) for t, v in I.model['sol'][0].items()}
    print(json.dumps(rec), flush=True); open('/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqd/t3.jsonl', 'a').write(json.dumps(rec) + '\n')
    if res == 'INFEASIBLE' and I.unverified == 0: print(I.export('certs/%s.json' % tag, name=tag))
