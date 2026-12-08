# forcing_table.py (L-QC): outcome of the stratified forcing sample (forcing_sample.json) under design L1.
#   python3 forcing_table.py TAG [TAG ...]
# Universal engine: status of the class of each sample support in the cover runs.  Existing engine (LQD/dq.py): results_forcing_L1_dq.jsonl.
import sys, json, collections
import lookup, cq, symcanon
M, idx, sh, fo = lookup.load(); st = lookup.merged_status(sys.argv[1:]); G = cq.Group()
L = json.load(open('forcing_sample.json')); dq = {}
for l in open('results_forcing_L1_dq.jsonl'):
    r = json.loads(l); dq[r['idx']] = r
lab = lambda s: 'killed (inside a cube)' if s > 0 else {0: 'not processed', -1: 'FEASIBLE', -2: 'UNKNOWN'}[s]
T = collections.Counter(); X = collections.Counter(); W = collections.Counter(); pop = {}
for i, e in enumerate(L):
    s = int(st[idx[symcanon.canon(G, e['mask'])]]); k = tuple(e['stratum']); T[(k, lab(s))] += 1; pop[k] = (e['population'], e['sampled'])
    if i in dq: X[(dq[i]['result'], lab(s))] += 1
    W[lab(s)] += e['population'] / e['sampled']
print('stratum (cells, b1/b2) | population | sampled | universal engine: killed / FEASIBLE / UNKNOWN / not processed')
for k in sorted(pop, key=lambda k: (k[1], len(k[0]), k[0])):
    print(' %-6s %s | %6d | %3d | %3d / %d / %d / %d' % (k[0], k[1], pop[k][0], pop[k][1], T[(k, 'killed (inside a cube)')], T[(k, 'FEASIBLE')], T[(k, 'UNKNOWN')], T[(k, 'not processed')]))
print('all:', dict(collections.Counter(v for (k, v), n in T.items() for _ in range(n))))
tot = sum(W.values()); print('population-weighted estimate for the 444,498 forcing classes:', {k: '%.1f%%' % (100 * v / tot) for k, v in W.items()})
print('existing engine (dq.py, cap 45 s wall) vs universal engine, on the %d supports run with both:' % len(dq)); 
for k, v in sorted(X.items()): print('  dq %-10s | universal %-22s | %d' % (k[0], k[1], v))
