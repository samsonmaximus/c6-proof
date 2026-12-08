#!/usr/bin/env python3
"""ns_neg.py: NEGATIVE controls for the verifier on row-dichotomy certificates.  For a certificate, two damaged copies are made:
   norow:  the zero row is deleted (the cuts keep their multipliers on it);     nohyp:  the order hypotheses are deleted.
 tqverify.py must NOT return 's UNSATISFIABLE' + verified for a damaged copy when the deleted item is used by some cut (it must reject the cut or end SAT).
   python3 ns_neg.py cert.json ..."""
import sys, os, json, subprocess
HERE = os.path.dirname(os.path.abspath(__file__)); SC = '/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqt'
for f in sys.argv[1:]:
    J = json.load(open(f)); out = dict(cert=os.path.basename(f), hyps=len(J['hyps']), cuts=len(J['cuts']))
    for kind in ('norow', 'nohyp'):
        K = dict(J)
        if kind == 'norow': K['mrows'] = []
        else:
            if not J['hyps']: out[kind] = 'no hypothesis in the certificate'; continue
            K['hyps'] = []
        g = os.path.join(SC, 'neg_%s.json' % kind); json.dump(K, open(g, 'w'))
        p = subprocess.run(['nice', '-n', '10', 'python3', os.path.join(HERE, 'tqverify.py'), g, os.path.join(SC, 'ver')], capture_output=True, text=True, timeout=900); res = None
        for l in p.stdout.splitlines():
            if l.startswith('{'): r = json.loads(l); res = '%s / %s' % (r.get('result'), r.get('check'))
        out[kind] = res if res else 'REJECTED: ' + (p.stderr.strip().splitlines() or ['?'])[-1][:120]
    open(os.path.join(HERE, 'ns_neg.jsonl'), 'a').write(json.dumps(out) + '\n'); print(json.dumps(out), flush=True)
