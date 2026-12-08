import json, dq, sfam, sfam_aw
T = {t['cls']: t for t in json.load(open('targets.json'))}
for cls in (2867, 47647, 2868):
    S = sorted(dq.parse_S(T[cls]['rows'])); hy = sfam_aw.order(S) + [sfam.t_hyp(S, True)]; out = []
    I = dq.Inst(S, minagr=True, hyps=hy); n = I.add_cov(0, (0, 0), 1); r = sfam.finish(I, 30, None, set()); out.append(('no AW row', r['result'], round(sum(v for k, v in (r['D'] or {}).items() if k[0] == k[1]), 2)))
    I = dq.Inst(S, minagr=False, hyps=hy); n = I.add_cov(0, (0, 0), 1); sfam.aw_row(I, n, S); r = sfam.finish(I, 30, None, set()); out.append(('AW row, rule of record off', r['result']))
    I = dq.Inst(S, minagr=True, hyps=[sfam.t_hyp(S, True)]); n = I.add_cov(0, (0, 0), 1); sfam.aw_row(I, n, S); r = sfam.finish(I, 30, None, set()); out.append(('AW, no order', r['result']))
    I = dq.Inst(S, minagr=True, hyps=[]); n = I.add_cov(0, (0, 0), 1); sfam.aw_row(I, n, S); r = sfam.finish(I, 30, None, set()); out.append(('AW, no region hypothesis', r['result'], round(sum(v for k, v in (r['D'] or {}).items() if k[0] == k[1]), 2)))
    I = dq.Inst(S, minagr=True, hyps=[sfam.t_hyp(S, False)]); n = I.add_cov(0, (0, 0), 1); r = sfam.finish(I, 30, None, set()); out.append(('region t<=2.04 non-empty', r['result'], round(sum(v for k, v in (r['D'] or {}).items() if k[0] == k[1]), 2)))
    print(cls, out)
