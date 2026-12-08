#!/usr/bin/env python3
"""ns_verify.py: run BOTH verifiers on certificates and append one record per certificate to ns_verify.jsonl.
   (1) tqverify.py (mine; builds the CNF, CaDiCaL, drat-trim);  (2) REF_31/r31_verify.py (independent CNF) + cadical --no-binary + drat-trim.
   python3 ns_verify.py cert.json [cert.json ...]      resumable: certificates with a record (same md5) are skipped."""
import sys, os, json, subprocess, hashlib
HERE = os.path.dirname(os.path.abspath(__file__)); SC = '/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqt'
CAD = '/home/user/erdos811-workspace/solvers/cadical/build/cadical'; DT = '/home/user/erdos811-workspace/solvers/drat-trim/drat-trim'; LOG = os.path.join(HERE, 'ns_verify.jsonl')
done = set()
if os.path.exists(LOG): done = {json.loads(l)['cert_md5'] for l in open(LOG)}
def sh(cmd, tmo=900):
    try: return subprocess.run(['nice', '-n', '10'] + cmd, capture_output=True, text=True, timeout=tmo).stdout
    except subprocess.TimeoutExpired: return 'TIMEOUT'
for f in sys.argv[1:]:
    md5 = hashlib.md5(open(f, 'rb').read()).hexdigest()
    if md5 in done: continue
    J = json.load(open(f)); base = os.path.basename(f)[:-5]
    o1 = sh(['python3', os.path.join(HERE, 'tqverify.py'), f, os.path.join(SC, 'ver')]); r1 = {}
    for l in o1.splitlines():
        if l.startswith('{'): r1 = json.loads(l)
    pre = os.path.join(SC, 'r31', base); f31 = f
    if 'family_hyps' in J:          # REF_31's verifier accepts only the ten data fields; the label family_hyps is an annotation (no part of the instance), so it is given a copy without it
        f31 = os.path.join(SC, 'r31', base + '.stripped.json'); json.dump({k: v for k, v in J.items() if k != 'family_hyps'}, open(f31, 'w'))
    o2 = sh(['python3', os.path.join(HERE, '..', 'REF_31', 'r31_verify.py'), f31, pre]); r2 = {}
    for l in o2.splitlines():
        if l.startswith('{'): r2 = json.loads(l)
    res2 = chk2 = hdr2 = md2 = None
    if os.path.exists(pre + '.cnf'):
        hdr2 = open(pre + '.cnf').readline().strip(); md2 = hashlib.md5(open(pre + '.cnf', 'rb').read()).hexdigest()
        o3 = sh([CAD, '-q', '--no-binary', pre + '.cnf', pre + '.drat']); res2 = ([l for l in o3.splitlines() if l.startswith('s ')] or [None])[0]
        o4 = sh([DT, pre + '.cnf', pre + '.drat']); chk2 = ([l for l in o4.splitlines() if l.startswith('s ')] or [None])[0]
        for x in ('.cnf', '.drat'):
            if os.path.exists(pre + x): os.remove(pre + x)
    out = dict(cert=os.path.basename(f), cert_md5=md5, family_hyps=J.get('family_hyps'), nodes=len(J['nodes']), cuts=len(J['cuts']), hyps=len(J['hyps']), mrows=len(J.get('mrows', [])),
               tq_header=r1.get('header'), tq_header_ok=r1.get('header_ok'), tq_cnf_md5=r1.get('md5'), tq_result=r1.get('result'), tq_check=r1.get('check'),
               r31_header=hdr2, r31_cnf_md5=md2, r31_selfmd5=r2.get('md5'), r31_result=res2, r31_check=chk2,
               ok=(r1.get('result') == 's UNSATISFIABLE' and r1.get('check') == 's VERIFIED' and r1.get('header_ok') and res2 == 's UNSATISFIABLE' and chk2 == 's VERIFIED'))
    open(LOG, 'a').write(json.dumps(out) + '\n'); print(json.dumps(out), flush=True)
