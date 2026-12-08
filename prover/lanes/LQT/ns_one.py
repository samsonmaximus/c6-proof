#!/usr/bin/env python3
"""ns_one.py: one C1 instance of nscheme2 with a chosen time limit.  python3 ns_one.py NAME rows d,c2|free Zx,Zy a conds(e.g. u03v03) tree TL [x]"""
import sys, os, json, time, dq, diag_cover, nscheme2 as ns
name, rows, reg, Zs, a, cds, tree, tl = sys.argv[1:9]; S = sorted(dq.parse_S(rows)); Z = tuple(int(x) for x in Zs.split(',')); a = int(a); tl = float(tl)
hy = [] if reg == 'free' else diag_cover.hyps(S, *[int(x) for x in reg.split(',')]); rname = 'free' if reg == 'free' else 'act' + reg.replace(',', '')
def ph(x):       # 'k1*ab>=k2*cd'  ->  k1*D(a,b) - k2*D(c,d) >= 0
    l, r = x.split('>='); f = lambda t: (int(t.split('*')[0]), (int(t.split('*')[1][0]), int(t.split('*')[1][1]))) if '*' in t else (1, (int(t[0]), int(t[1])))
    (k1, c1), (k2, c2) = f(l), f(r); return ({c1: k1, c2: -k2}, 0)
ex = [x for x in sys.argv[9:] if '>=' in x]; hy = hy + [ph(x) for x in ex]; rname += ''.join('_' + x.replace('>=', 'ge').replace('*', 'x') for x in ex); exp = 'x' in sys.argv[9:]
cd = tuple(('uv'.index(cds[i]), (int(cds[i + 1]), int(cds[i + 2]))) for i in range(0, len(cds), 3)); t0 = time.time()
tag = '%s_%s_C1_z%sa%d_%s_%s' % (name, rname, ns.cs(Z), a, ns.cstr(cd), tree)
res, cuts, nodes, D = ns.C1(S, hy, Z, a, cd, tree, tl, export=(os.path.join(ns.HERE, 'certs', tag + '.json') if exp else None))
out = dict(name=name, S=rows, region=rname, extra=ex, one=True, Z=list(Z), a=a, conds=cds, tree=tree, tl=tl, C1=res, cuts=cuts, nodes=nodes, D=D, cert=(tag + '.json' if res == 'INFEASIBLE' and exp else None), sec=round(time.time() - t0, 1))
open(os.path.join(ns.HERE, 'ns_one.jsonl'), 'a').write(json.dumps(out) + '\n'); print(json.dumps({k: v for k, v in out.items() if k != 'S'}))
