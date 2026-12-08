# t_sel.py: regression test of the label-selector shrink: cubes from the small solver vs cubes from the main solver, then verifier.
import sys, json, subprocess, time, cq
SC = '/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqc/'
E = cq.Engine(boost=20); cubes = []
for S in map(int, sys.argv[1:]):
    v, inf = E.kill(S, 60)
    if v != 'KILLED': print(S, v); continue
    t0 = time.time(); a = E.shrink_core(inf['core'], inf['labels']); t1 = time.time(); b = E.shrink_core(inf['core']); t2 = time.time()
    lit = lambda c: bin((c[0] | c[1]) & ~cq.DIAG).count('1')
    print(S, v, 'labels', len(inf['labels']), 'cube(small solver) lits', lit(a), '%.2fs' % (t1 - t0), '| cube(main solver) lits', lit(b), '%.2fs' % (t2 - t1), flush=True); cubes += [a, b]
E.export(SC + 't_sel.json', cubes, name='selector test'); r = subprocess.run(['python3', 'cqverify.py', SC + 't_sel.json', SC], capture_output=True, text=True); print(r.stdout[-420:], r.stderr[-300:])
