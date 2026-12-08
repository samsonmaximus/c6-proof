# rgrowval.py (L-QR): word-level test of a GROWN certificate.
#   The grown instance = base tree (level-1 node p and the hand level-2 nodes; NB nodes) + grown conditional nodes, same hypotheses.
#   1. engine on the base tree WITH the hypotheses -> FEASIBLE D* (inside the region);  D := D* scaled to integers if its line sum is <= KMAX,
#      else the integer matrix with line sum KMAX nearest to KMAX*D* that satisfies the hypotheses.
#   2. word level at D:  base tree (reported; SAT expected when D is exact and realisable at this size)  and  the FULL grown tree (expected UNSAT).
#   python3 rgrowval.py cert.json NB [kmax=20] [tmo=400]
import sys, json, os
import dq, rfeasD, rnear, rwl
cert = sys.argv[1]; NB = int(sys.argv[2]); kmax = int(sys.argv[3]) if len(sys.argv) > 3 else 20; tmo = int(sys.argv[4]) if len(sys.argv) > 4 else 400
J = __import__('rcert').load(cert); S = {tuple(s) for s in J['S']}; hyps = [({tuple(c): x for c, x in co}, ka) for co, ka in J['hyps']]
I = dq.Inst(S, minagr=J['minagr'], hyps=hyps)
for n in J['nodes'][1:NB]: I.add_cov(n['parents'][0], n['req'][:-1], n['req'][-1])
I.finalize(); res, it = I.run(tlimit=120); out = dict(cert=__import__('rcert').name(cert), nodes=len(J['nodes']), base_nodes=NB, base=res)
if res == 'FEASIBLE':
    Dd = {'%d%d' % I.S[t]: v for t, v in I.model['sol'][0].items()}; Ds, k, ok = rfeasD.intD(Dd, 60); exact = ok and k <= kmax
    if exact:
        mult = -(-6 // k) if k < 6 else 1; D = [[x * mult for x in r] for r in Ds]; k *= mult
    else:
        Dt = [[int(round(Dd.get('%d%d' % (a, b), 0) * kmax)) for b in range(6)] for a in range(6)]
        # make the target balanced enough for nearest(): nearest() only needs the line sum of row 0
        Dt[0] = [x for x in Dt[0]]; s0 = sum(Dt[0]); j = max(range(6), key=lambda b: Dt[0][b]); Dt[0][j] += kmax - s0
        D, dist = rnear.nearest(J, Dt); k = kmax
    out.update(k=k, N=6 * k, D=D, D_exact_LP_solution=exact)
    Jb = dict(J, nodes=J['nodes'][:NB]); r1, words, rec = rwl.solve(Jb, D, tmo, tag='rgv'); out['base_tree'] = dict(result=r1, **rec)
    if r1 == 'SAT': bad, ex = rwl.check_words(Jb, words); out['base_tree']['bruteforce'] = 'OK' if not bad else bad[:5]; out['base_tree']['existing_nodes'] = sum(ex.values())
    r2, words, rec = rwl.solve(J, D, tmo, tag='rgv'); out['grown_tree'] = dict(result=r2, **rec)
    if r2 == 'SAT': bad, ex = rwl.check_words(J, words); out['grown_tree']['bruteforce'] = 'OK' if not bad else bad[:5]; out['grown_tree']['words'] = [''.join(map(str, w)) for w in words]
open(rwl.SCR + '/rgrowval.jsonl', 'a').write(json.dumps(out) + '\n')
if 'grown_tree' in out: out['grown_tree'].pop('words', None)
print(json.dumps(out)[:900], flush=True)
