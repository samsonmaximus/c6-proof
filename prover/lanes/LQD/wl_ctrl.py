# wl_ctrl.py (L-QD): SAT-direction controls for the word-level encoder wl.py on the S5 instance.
import json, wl, wcheck
J = json.load(open('certs/starlem_12_12345_both_hand_vcol.json'))
def Dof(n):
    k = sum(n); D = [[0] * 6 for _ in range(6)]
    for l in range(1, 6): D[0][l] = D[l][0] = n[l - 1]; D[l][l] = k - n[l - 1]
    return D
def go(tag, J2, n, tmo=120):
    res, words, info = wl.solve(J2, Dof(n), tmo, tag='wlctrl'); rec = dict(control=tag, n=n, result=res, **info)
    if res == 'SAT': rec['wcheck'] = wcheck.check(dict(S=J2['S'], minagr=J2['minagr'], nodes=J2['nodes'], words={str(i): w for i, w in words.items()}))
    print(json.dumps(rec), flush=True)
J1 = dict(J, nodes=J['nodes'][:2])                       # only p: must be SAT
go('level 1 only (u,v,p)', J1, [1, 1, 1, 1, 1]); go('level 1 only (u,v,p)', J1, [1, 1, 1, 1, 2])
J2 = dict(J, minagr=False)                               # no min-agreement rule
go('full tree, no min-agreement', J2, [1, 1, 1, 1, 1]); go('full tree, no min-agreement', J2, [1, 1, 1, 2, 2])
J3 = dict(J, nodes=J['nodes'][:3])                       # p and one q
go('p and one q', J3, [1, 1, 1, 1, 1]); go('p and one q', J3, [2, 1, 1, 1, 1]); go('p and one q', J3, [5, 1, 1, 1, 1], 200)
go('full tree, hypothesis violated', J, [5, 1, 1, 1, 1], 200); go('full tree, hypothesis violated', J, [1, 5, 1, 1, 1], 200)
