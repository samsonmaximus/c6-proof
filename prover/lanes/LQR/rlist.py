# rlist.py (L-QR): the 32 residual class (a) supports (LQH/residue_final.json minus the killed ones and minus #45).
import json
RF = '/home/user/erdos811-workspace/prover/lanes/LQH/residue_final.json'
def load(group='res'):
    """group 'res': the 32 supports left open by L-QH (index 45 = S5 excluded);  'n2': the 21 supports L-QH killed by nested lemmas;  'all': both."""
    out = {}
    for e in json.load(open(RF)):
        g = 'n2' if e['n2'] == 'KILLED' else 'res'
        if e['index'] != 45 and group in (g, 'all'):
            S = {(a, b) for a, r in enumerate(e['S'].split('/')) for b, ch in enumerate(r) if ch == '1'}
            assert all(((e['mask'] >> (6 * a + b)) & 1) == ((a, b) in S) for a in range(6) for b in range(6))
            out[e['index']] = dict(S=S, s=e['S'], miss=e['missing_diagonal'], leaves=e['symmetric_leaves'], diag=e['diag'], cells=e['cells'], group=g)
    assert len(out) == dict(res=32, n2=21, all=53)[group]
    return out
if __name__ == '__main__':
    for i, e in load().items(): print(i, e['s'], e['cells'], e['diag'], e['miss'], e['leaves'])

# ---- round 3: class (b) supports (full diagonal).  Keys: 1055 = L-QT's sample support 55;  2001 = J3+J3+(0,3),(3,0);  2004 = 4-leaf star with centre;
#      100000 + cls = class cls of LQC/residue_depth1_feasible.json, shapes {4,2}, {4,1,1} and the stars with centre (vc = 1).
def _entry(S, group, **kw):
    S = set(S); assert all((g, g) in S for g in range(6))
    return dict(S=S, s='/'.join(''.join('1' if (a, b) in S else '.' for b in range(6)) for a in range(6)), miss=[], leaves=None, diag=6, cells=len(S), group=group, **kw)
def pinned(S): return [g for g in range(6) if (g, g) in S and not any((g, x) in S or (x, g) in S for x in range(6) if x != g)]
def active(S): return [g for g in range(6) if (g, g) in S and g not in pinned(S)]
def loadb():
    cells = lambda mask: {(a, b) for a in range(6) for b in range(6) if (mask >> (6 * a + b)) & 1}; out = {}; D = {(g, g) for g in range(6)}
    T = json.load(open('/home/user/erdos811-workspace/prover/lanes/LQT/classb_sample200.json'))
    out[1055] = _entry(cells(T[55]['mask']), 'b', name='sample 55'); assert out[1055]['S'] == D | {(2, 1), (1, 2), (1, 0), (0, 1), (0, 3), (3, 0), (0, 4), (4, 0)}
    out[2001] = _entry({(a, b) for a in range(3) for b in range(3)} | {(a, b) for a in range(3, 6) for b in range(3, 6)} | {(0, 3), (3, 0)}, 'b', name='J3+J3+(0,3),(3,0)')
    out[2004] = _entry(D | {(0, i) for i in range(1, 5)} | {(i, 0) for i in range(1, 5)}, 'b', name='4-leaf star with centre')
    R = json.load(open('/home/user/erdos811-workspace/prover/lanes/LQC/residue_depth1_feasible.json'))
    K = {r['cls'] for r in json.load(open('/home/user/erdos811-workspace/prover/lanes/LQC/residue_depth2_killed.json'))}
    for r in R:
        if r['shape'] in ('411', '42') or r['vc'] == 1:
            out[100000 + r['cls']] = _entry(cells(r['mask']), 'b', name='L-QC class %d' % r['cls'], shape=r['shape'], vc=r['vc'], lqc_killed=r['cls'] in K)
    return out
_load2 = load
def load(group='res'):
    if group == 'b': return loadb()
    if group == 'x': d = dict(_load2('all')); d.update(loadb()); return d           # everything: class (a) lists of rounds 1-2 and the class (b) targets of round 3
    return _load2(group)
