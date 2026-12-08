#!/usr/bin/env python3
"""bary_reg.py: the NOTE8 loop on one region of nscheme2.jsonl (hypotheses read from the region's summary record), then the six averaging files.  python3 bary_reg.py cls REGION maxit"""
import sys, os, json, time, dq, sfam, grow_run, bary, sf_new
cls = int(sys.argv[1]); reg = sys.argv[2]; maxit = int(sys.argv[3]); rec = None
for l in open(os.path.join(sfam.HERE, 'nscheme2.jsonl')):
    r = json.loads(l)
    if r.get('summary') and r['name'] == 'c%d' % cls and r['region'] == reg: rec = r
S = sorted(dq.parse_S(rec['S'])); hy = [(sfam.tok(S, x) if x in sfam.TOK else grow_run.parse(S, x)) for x in rec['hyps']]; t0 = time.time(); b = bary.loop(S, hy, 'c%d %s' % (cls, reg), maxit)
out = dict(cls=cls, region=reg, scope='region', hyps=rec['hyps'], status=b['status'], it=b.get('it'), pool=b.get('pool'), margin=b.get('margin', b.get('last_margin')), E=b.get('E'), g=b.get('g'), decomposition=b.get('decomposition'), residual=b.get('residual'), t='–')
if b['status'] == 'EXCLUDED':
    TY = [(s[0], s[1], m) for s in S for m in range(6)]; g = [b['g'].get('%d%d%d' % t, 0) for t in TY]; row = bary.mkrow(g, TY, S, b['E']); fl = []; res6 = ''
    for c in range(6):
        f = os.path.join(sf_new.CS, 'c%d_%s_AVG_c%d.json' % (cls, reg, c)); res, m, D = bary.case(S, hy, c, TY, row, 120, f); res6 += res[0]; fl.append(f)
    out['whole_region'] = res6
    if res6 == 'IIIIII': sf_new.check(fl, 'sf')
out['sec'] = round(time.time() - t0, 1); open(os.path.join(sfam.HERE, 'bary.jsonl'), 'a').write(json.dumps(out) + '\n'); print(json.dumps({k: v for k, v in out.items() if k not in ('g', 'decomposition', 'hyps')}))
for d in (out['decomposition'] or [])[:10]: print('  ', d['weight'], 'case', d['case'], 'agr', d['agr_u'], d['agr_v'], 'sc_u', d['sc_u'][:3], 'sc_v', d['sc_v'][:3])
