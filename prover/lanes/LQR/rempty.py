# rempty.py (L-QR): cross-check of the "empty clause" certificates: is the region {D >= 1 on S, all 12 line sums equal, hypotheses} empty?
#   (float LP, Evidence only; the exact statement is the verified cut.)
import json, sys, os
import numpy as np
from scipy.optimize import linprog
import rstatus
for l in open(rstatus.SCR + 'rv.jsonl'):
    r = json.loads(l)
    if not (r['result'].startswith('REGION EMPTY') or r['result'].startswith('INFEASIBLE BY ONE CUT')): continue
    J = __import__('rcert').load('certs/' + r['cert']); S = [tuple(s) for s in J['S']]; n = len(S)
    A = np.zeros((12, n + 1))
    for i, (a, b) in enumerate(S): A[a, i] = 1; A[6 + b, i] = 1
    A[:, n] = -1
    H = np.zeros((len(J['hyps']), n + 1))
    for h, (co, ka) in enumerate(J['hyps']):
        for c, x in co: H[h, S.index(tuple(c))] = -x
    res = linprog(np.zeros(n + 1), A_ub=H if len(H) else None, b_ub=np.zeros(len(H)) if len(H) else None, A_eq=A, b_eq=np.zeros(12), bounds=[(1, None)] * (n + 1), method='highs')
    print(r['cert'], r.get('empty_clause_from', '?'), 'region LP:', 'EMPTY' if res.status == 2 else 'NON-EMPTY (status %d)' % res.status)
