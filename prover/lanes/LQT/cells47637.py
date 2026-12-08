#!/usr/bin/env python3
"""cells47637.py (L-QT, round 6): class 47637 (three blocks {0,5}, {1,4}, {2,3}; D-space = (m_a, m_b, m_c), m = off-diagonal cell of a block, t = 6 lam - 2(m_a+m_b+m_c)).
 Region t <= 2.04 lam, i.e. m_a + m_b + m_c >= 1.98 lam.  WLOG m_a <= m_b <= m_c (permutations of the blocks are colour renamings that fix S).  Cover by the cells
 [g_i,g_i+1] x [g_j,g_j+1] x [g_k,g_k+1], i <= j <= k, of the grid GRID (cells whose upper corner has sum < 1.98 are empty under t <= 2.04 lam and are skipped).
 Per cell: a plain row-dichotomy pair (nscheme2.py, hypotheses = the six bounds of the cell + t <= 2.04 lam), else the NOTE8 loop (six averaging files).   python3 cells47637.py K N [GRID]"""
import sys, os, json, time, subprocess, itertools
from fractions import Fraction as Fr
import dq, sfam, grow_run, ns_m, bary, sf_new
HERE = sfam.HERE; ROWS = '1....1/.1..1./..11../..11../.1..1./1....1'; BL = ((0, 5), (1, 4), (2, 3)); LOG = os.path.join(HERE, 'cells47637.jsonl')
def cells(G):
    out = []
    for i, j, k in itertools.combinations_with_replacement(range(len(G) - 1), 3):
        if G[i + 1] + G[j + 1] + G[k + 1] >= Fr(198, 100): out.append((i, j, k))
    return out
def hyp_strings(G, cell): return [h for b, x in zip(BL, cell) for h in ns_m.hyps(b[0], b[1], G[x], G[x + 1])] + ['tlo']
if __name__ == '__main__':
    k, n = int(sys.argv[1]), int(sys.argv[2]); G = [Fr(x) for x in (sys.argv[3] if len(sys.argv) > 3 else '0,1/5,2/5,3/5,4/5,1').split(',')]; S = sorted(dq.parse_S(ROWS))
    for idx, cell in enumerate(cells(G)):
        if idx % n != k: continue
        tag = 'cell_' + '_'.join('%sto%s' % (str(G[x]).replace('/', 'o'), str(G[x + 1]).replace('/', 'o')) for x in cell)
        done = {json.loads(l)['tag'] for l in open(LOG)} if os.path.exists(LOG) else set()
        if tag in done: continue
        hs = hyp_strings(G, cell); t0 = time.time(); out = dict(tag=tag, cell=[[str(G[x]), str(G[x + 1])] for x in cell], hyps=hs, kind=None); env = dict(os.environ, NS_LOG=os.path.join(HERE, 'nscheme2_cells_w%d.jsonl' % k)); pr = None
        for mode, budget in (('diag', 60), ('full', 150)):
            subprocess.run(['nice', '-n', '10', 'python3', os.path.join(HERE, 'nscheme2.py'), 'c47637', ROWS, '20', 'mode=' + mode, 'trees=none,ac', 'first', 'budget=%d' % budget, 'rtag=' + tag] + ['hyp=' + h for h in hs], capture_output=True, text=True, env=env, cwd=HERE)
            for l in open(env['NS_LOG']):
                r = json.loads(l)
                if r.get('summary') and r['region'] == 'free_' + tag and r['closing']: pr = r['closing'][0]
            if pr: break
        if pr: sf_new.check([os.path.join(HERE, 'certs', pr[0]), os.path.join(HERE, 'certs', pr[1])], 'ns'); out.update(kind='pair', pair=list(pr))
        else:
            hy = [(sfam.tok(S, x) if x in sfam.TOK else grow_run.parse(S, x)) for x in hs]; b = bary.loop(S, hy, tag, 150); out['loop'] = dict(status=b['status'], it=b.get('it'), pool=b.get('pool'), margin=b.get('margin', b.get('last_margin')))
            if b['status'] == 'EXCLUDED':
                TY = [(s[0], s[1], m) for s in S for m in range(6)]; g = [b['g'].get('%d%d%d' % t, 0) for t in TY]; row = bary.mkrow(g, TY, S, b['E']); fl = []; ok = True
                for c in range(6):
                    f = os.path.join(sf_new.CS, 'c47637_%s_AVG_c%d.json' % (tag, c)); res, m, D = bary.case(S, hy, c, TY, row, 120, f); ok = ok and res == 'INFEASIBLE' and os.path.exists(f); fl.append(os.path.basename(f))
                if ok: sf_new.check([os.path.join(sf_new.CS, f) for f in fl], 'sf'); out.update(kind='AVG', avg=fl, E=b['E'])
                else: out['kind'] = 'OPEN (export)'
            else:
                out['kind'] = 'OPEN: ' + b['status']
                if b['status'] == 'IN HULL': out['decomposition'] = b['decomposition'][:14]
        out['sec'] = round(time.time() - t0, 1); open(LOG, 'a').write(json.dumps(out) + '\n'); print(tag, out['kind'], out.get('loop'), out['sec'], flush=True)
