# r45_ctrl_c.py (REF_45): control (c), word level, own encoder r45_wl.py.
# For killed supports (list entry + pointing of record, NOT moved to standard position): the word-level instance at
# N = 12 (18, 24) must be UNSAT; non-vacuity: the same instance without the hexagon clauses must be SAT.
# For non-killed supports: every pointing, report SAT / UNSAT.
import sys, json, time, itertools
import numpy as np
import r45lib as L, r45_wl as W
ROOT = '/home/user/erdos811-workspace'; LQH = ROOT + '/prover/lanes/LQH'; HERE = ROOT + '/prover/lanes/REF_45'
T = L.load_tables(LQH); sup = T['sup']; out = []; t0 = time.time()
pc = lambda m: bin(int(m)).count('1')
def show(m): return '/'.join(''.join('1' if (int(m) >> (6 * a + b)) & 1 else '.' for b in range(6)) for a in range(6))
def realisable(S, N):
    a = next(i for i in range(36) if (S >> i) & 1)
    return W.solve(N, S, (a // 6, a % 6), False, rf=False)[0] == 'SAT'
picks = []
for name, kind, level, std, want in (('S1_off', 3, 1, 'off', 1), ('S1_diag', 3, 1, 'diag', 2), ('M1_diag', 3, 2, 'diag', 2), ('M2_off', 4, None, 'off', 1), ('M2_diag', 4, None, 'diag', 2)):
    idx = L.kills_of(T, kind, level, std); got = 0
    order = sorted(idx.tolist(), key=lambda i: (pc(sup[i]) > 12, i * 7919 % 100003))       # small supports first, pseudo-random among them
    for i in order:
        S = int(sup[i]); N0 = 12 if pc(S) <= 12 else 18
        if pc(S) > 18: continue
        if not realisable(S, N0): continue
        code = int((T['cell3'] if kind == 3 else T['row4'])[i])
        pt = (code // 36, (code // 6) % 6, code % 6) if kind == 3 else (code // 216, (code // 36) % 6, (code // 6) % 6, code % 6)
        picks.append((name, i, S, pt, N0)); got += 1
        if got == want: break
print('picked', [(p[0], p[1], p[3], p[4]) for p in picks], round(time.time() - t0, 1), flush=True)
for name, i, S, pt, N0 in picks:
    rule = not name.startswith('S1')
    for N in (N0, N0 + 6, N0 + 12):
        nv = W.solve(N, S, pt, rule, rf=False)[0]
        r = W.solve(N, S, pt, rule, timeout=600)[0]
        r2 = W.solve(N, S, pt, False, timeout=600)[0] if rule else None
        rec = dict(kind='killed', table=name, list_index=i, S=show(S), cells=pc(S), pointing=pt, N=N, without_hexagon_clauses=nv, instance=r, without_rule=r2)
        out.append(rec); print(json.dumps(rec), round(time.time() - t0, 1), flush=True)
# non-killed supports: residue index 0 and index 45 (pure star) of LQH/residue_final.json, and one sc entry of the list
res = json.load(open(LQH + '/residue_final.json'))
scl = [int(s) for s in sup if L.is_sc(int(s)) and pc(s) <= 12]
for label, S, Ns in (('residue_0', res[0]['mask'], (12, 18)), ('residue_45_pure_star', res[45]['mask'], (18, 24)), ('sc_list_entry', scl[0], (12, 18))):
    cells = [(k // 6, k % 6) for k in range(36) if (S >> k) & 1]
    for N in Ns:
        if not realisable(S, N): rec = dict(kind='not killed', label=label, S=show(S), N=N, note='support not realisable at this N'); out.append(rec); print(json.dumps(rec), flush=True); continue
        cnt = {'SAT': 0, 'UNSAT': 0, 'TIMEOUT': 0}; unsat = []
        for (a, b) in cells:
            for c in range(6):
                if c in (a, b): continue
                r = W.solve(N, S, (a, b, c), True, timeout=120)[0]; cnt[r] += 1
                if r != 'SAT': unsat.append(((a, b, c), r))
        cnt4 = {'SAT': 0, 'UNSAT': 0, 'TIMEOUT': 0}; un4 = []
        for (a, b) in cells:
            for c1, c2 in itertools.combinations([c for c in range(6) if c not in (a, b)], 2):
                r = W.solve(N, S, (a, b, c1, c2), True, timeout=120)[0]; cnt4[r] += 1
                if r != 'SAT': un4.append(((a, b, c1, c2), r))
        rec = dict(kind='not killed', label=label, S=show(S), cells=len(cells), N=N, rule=True, pointings3=cnt, not_sat3=unsat, pointings4=cnt4, not_sat4=un4)
        out.append(rec); print(json.dumps(rec), round(time.time() - t0, 1), flush=True)
json.dump(out, open(HERE + '/ctrl_c.json', 'w'), indent=1)
