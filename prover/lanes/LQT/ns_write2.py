#!/usr/bin/env python3
"""ns_write2.py: (re)write TPROOF.md sections 12.7-12.9 from the data files.  Everything before the line '### 12.7' (or the whole file if there is none) is kept byte for byte."""
import json, collections, subprocess
SC = '/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqt/'
subprocess.run(['python3', 'ns_open.py', SC + 'open_table2.md'], capture_output=True); p = subprocess.run(['python3', 'ns_m_table.py', SC + 'm_table.md'], capture_output=True, text=True); assert 'missing): []' in p.stdout, p.stdout
p2 = subprocess.run(['python3', 'ns_reg_table.py', SC + 'reg_table.md'], capture_output=True, text=True); RG = json.load(open('ns_reg_closed.json')); rtab = open(SC + 'reg_table.md').read(); rcl = [n[1:] for n in RG['closed']]
otab = open(SC + 'open_table2.md').read(); mtab = open(SC + 'm_table.md').read(); MC = json.load(open('ns_m_closed.json')); O = json.load(open('ns_open.json'))
otab = '\n'.join(l for l in otab.splitlines() if not l.startswith('| 10 |')) + '\n'
K = collections.defaultdict(dict)
for l in open('nscheme3.jsonl'):
    r = json.loads(l)
    if r.get('summary'): K[r['name']][r['k']] = r['c2k_infeasible']
M = collections.OrderedDict()
for l in open('ns_m.jsonl'):
    r = json.loads(l)
    if r['mode'] == 'diag' and not r['grid'].startswith('pt:'): M[r['cls']] = r
mrows = '\n'.join('| %d | {%d,%d} | %s |' % (c, r['block'][0], r['block'][1], ' | '.join('closed' if iv[2] else 'open' for iv in r['intervals'])) for c, r in sorted(M.items()))
rng = MC['closed_ranges']; rtxt = '; '.join('%s: %s' % (n[1:], ' and '.join(('m = %s λ' % a) if a == b else ('%s λ ≤ m ≤ λ' % a if b == '1' else '%s λ ≤ m ≤ %s λ' % (a, b)) for a, b in L)) for n, L in sorted(rng.items(), key=lambda x: int(x[0][1:])))
names = []
for r in json.load(open('ns_closures.json')): names += [r['C1'], r['C2']]
for r in MC['intervals']: names += [r['C1'], r['C2']]
names += [d[k] for v in RG['closed'].values() for d in v for k in ('C1', 'C2')]; names = sorted(set(names))
D = [json.loads(l) for l in subprocess.run(['python3', 'ns_depth.py'] + ['certs/' + n for n in names] + ['certs/star_g1_12_ac.json', 'certs/star_am_34.json'], capture_output=True, text=True).stdout.splitlines()]
assert all(d['joins'] == 0 and d['mrows'] == 1 and d['mrows_with_D_part'] == 0 and d['zero_rows'] == 1 and d['depth'] in (2, 3) for d in D), [d for d in D if d['mrows'] != 1][:3]; dc = collections.Counter(d['depth'] for d in D)
regt = '\n'.join('| %s | %d | %s | %s |' % (n[1:], st['orbits'], ' '.join(st['closed']) or '–', ' '.join(st['open']) or '–') for n, st in sorted(RG['status'].items(), key=lambda x: int(x[0][1:])) if int(n[1:]) in [o['cls'] for o in O])
nreg = sum(len(v) for v in RG['closed'].values()); still = [str(o['cls']) for o in O if str(o['cls']) not in rcl and o['cls'] != 10]
names_r = [d[k] for v in RG['closed'].values() for d in v for k in ('C1', 'C2')]
CB = [json.loads(l) for l in open('ns_comb.jsonl')] if __import__('os').path.exists('ns_comb.jsonl') else []
combt = '; '.join('%d %s%s: %s' % (c['cls'], c['region'], (' with m ≤ %s λ' % c['m_le']) if c['m_le'] else '', ', '.join('%s %s' % (m, 'closed' if cl else 'open') for m, cl, sec, _ in c['runs'])) for c in CB)
txt = f"""### 12.7 The 19 classes that remain: thresholds, the m-axis, regions (third part)

After Theorem 12.3 and §9.6 (class 10), 19 classes of the list were open: 2868 (shape {{6}}) and the 18 classes of shape {{4,2}}:
2867, 5103, 5104, 5405, 8493, 8494, 47638, 47639, 47640, 47645, 47647, 47650, 49934, 54549, 55976, 55977, 55979, 250988.
Each {{4,2}} support has a **block** {{i, j}}: the cells (i,i), (i,j), (j,i), (j,j) and no other cell in the rows and columns i, j. The
line sums give D(i,j) = D(j,i) =: m and D(i,i) = D(j,j) = λ − m, so the block has one parameter m ∈ (0, λ), and
m ≥ (p/q)λ ⟺ (q−p)·D(i,j) − p·D(i,i) ≥ 0, m ≤ (p/q)λ ⟺ p·D(i,i) − (q−p)·D(i,j) ≥ 0 (hypotheses on two cells, κ = 0). The
transposition (i j) maps S onto itself; its order hypothesis D(i,i) ≥ D(j,j) holds with equality for every table, so it adds nothing.

**(a) Hypothesis-free scan, both modes (complete).** Table of partial results (columns as in §12.5; this table replaces the rows of
§12.5 for these classes; the full mode was run with 20 s per instance and 150–300 s per class; the regions column lists the regions
of the cover by the two largest active diagonal cells that were run, closed in either mode). F = FEASIBLE is a final verdict of the
engine for that instance; U = UNKNOWN at the time limit.

| class | shape | rows | diag: C2 inf. | diag: C1 | full: C2 inf.; C1 | regions | a feasible table (off-diagonal cells) |
|---|---|---|---|---|---|---|---|
{otab}
No class closes hypothesis-free. In diagonal mode every C1 instance with T^{{ac}} has the final verdict FEASIBLE, except one instance of class 5103
(UNKNOWN after 300 s, 3129 cuts). In full mode the instances marked U were stopped at 20 s, and for the classes marked (budget) not
all instances were run, so full mode is not exhausted there.

**(b) Thresholded dichotomy (§12.1 item 4; `nscheme3.py`, `nscheme3.jsonl`): no instance to work with.** C2 with threshold θ is the
instance "a word with colour c on a row of A_h that has colour q on at most (1−θ)·|A_q| rows of A_q" (mixed row
−k·μ₁(q,q,q) + (k−1)·D(q,q) ≥ 0 for θ = 1/k). If it is infeasible for θ it is infeasible for every θ′ ≥ θ (the hypothesis becomes
stronger). A scheme with two or more parameter sets and Σθᵢ ≤ 1 needs a set with θ ≤ 1/2, hence an infeasible C2 at θ = 1/2.
Result of the scan of all 120 diagonal C2 instances at θ = 1/2 (and at θ = 1/3), hypothesis-free with the order, 20 s per
instance: the number of infeasible ones is 0 for each of the 18 classes of shape {{4,2}} and 2 for class 2868 (both give the same
pair, so no second set). So the thresholded scheme in diagonal form cannot be started on any of the 19 classes; no C1 instance was
run and no certificate with a D-part in a mixed row exists. (The verdict of the other instances was not recorded; they are 2-node
instances.)

**(c) Cover of the m-axis (diagonal mode; `ns_m.py`, `ns_m.jsonl`).** For each of the 18 block classes the diagonal scan was run on the
five intervals m/λ ∈ [0,1/5], [1/5,2/5], [2/5,3/5], [3/5,4/5], [4/5,1] (the two hypotheses above, plus the order for the
transpositions that fix them; trees none, T^{{ac}}; 15 s per instance, 80 s per interval).

| class | block | [0,1/5] | [1/5,2/5] | [2/5,3/5] | [3/5,4/5] | [4/5,1] |
|---|---|---|---|---|---|---|
{mrows}

**Proposition 12.4 (Certified, not refereed; partial results).** For every N, no covering rainbow-free family
of balanced words has a minimum-agreement non-split-compatible pair whose table has the support of the class and block parameter
in the stated range: {rtxt}.
*Proof.* Proposition 12.2 on each interval of the table below, with the two certificates of the row; the intervals of a class cover
the stated range; the order hypotheses of a row come from transpositions of colours that map S onto itself and fix the two
m-hypotheses, so they are without loss of generality inside the interval (§12.2). ∎

Columns: class; block; the interval of m/λ; order; Z; r; a; T; c; U pair / V pair; tree; md5 (cuts) of C1 and of C2. File names:
`certs/c<class>_free_m<lo>_<hi>s_C1_…json`, `…_C2_…json` (a fraction p/q is written poq). Every file: both verifiers s UNSATISFIABLE /
s VERIFIED (`ns_verify.jsonl`); every pair passes `ns_stmt.py`, which reports the m-hypotheses read from the files (field `extra`);
`ns_m_table.py` checks that they are exactly the interval of the row (`ns_m_closed.json`).

| class | block | m/λ | order | Z | r | a | T | c | U pair / V pair | tree | C1 md5 (cuts) | C2 md5 (cuts) |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
{mtab}
What is open on the m-axis: the low end for every class (m ≤ λ/5 for 250988, m < 2λ/5 for 8494 apart from the value 3λ/10,
m ≤ 3λ/5 or 4λ/5 for seven classes) and the whole axis for 8493, 47639, 47645, 47647, 47650, 54549, 55976, 55977, 55979. Single
values of m (class 250988 at m/λ = 1/20, 1/10, 3/20; class 8494 at 1/10, 1/5) stayed open in both modes within the budgets (80 s
diagonal, 200 s full; the budgets were reached, so these are not final). The feasible tables of the open intervals sit mostly on the
upper end of the interval for low intervals and on the lower end for high intervals (`ns_m_an.py`), i.e. the instances that fail for
small m are feasible for larger m and conversely, and at intermediate m both kinds are feasible.
A plain depth-1 instance (all first words, 59–63 nodes, no mixed row; `l1m.py`) on tenths of the m-axis was UNKNOWN on every interval
tried (classes 2867, 5103, 5104 at 20 s; 2867, 5103, 47647 on [0, 1/10] and 2867 on [9/10, 1] at 130 s): no information.

**(d) Cover by the two largest active diagonal cells (§8), diagonal mode: four classes close.** Every table D has an unordered pair
{{d, c₂}} of active colours carrying the two largest values D(g,g) (all six colours are active here), so D satisfies the region
hypotheses H(d,c₂): D(d,d) ≥ D(g,g) and D(c₂,c₂) ≥ D(g,g) for g ∉ {{d, c₂}}. A permutation of the colours that maps S onto itself,
with or without the exchange of u and v, maps a family with a pair of record of support S to one of the same kind and H(P) to
H(gP); so one pair per orbit suffices. Inside H(d,c₂) the order D(i,i) ≥ D(j,j) is added for the transpositions (i j) that map S
and {{d,c₂}} onto themselves (WLOG as in §12.2, because H(d,c₂) is invariant under them). The scan was run on every orbit of every
open class (trees none / T^{{ac}}, 15–20 s per instance, 60 s per region). A region whose hypotheses are contradictory with the
support is closed by the first pair tried (a single cut gives the empty clause).

**Theorem 12.5 (Certified, not refereed).** For every N, no covering rainbow-free family of balanced words has a minimum-agreement
non-split-compatible pair whose table has the support of class {', '.join(rcl)}.
*Proof.* For each class, every orbit of pairs {{d,c₂}} has a row in the table below: two certificates with the hypotheses of the row
(the region hypotheses of one pair of the orbit, the order, and where stated m ≤ θλ; in the last case the tables of the region
with m ≥ θλ are excluded by Proposition 12.4, m being invariant under the permutations used). Proposition 12.2 excludes the region;
the regions cover all tables. ∎

`ns_reg_table.py` recomputes the orbits from S and lists a class only if every orbit has a pair that passes both verifiers and
`ns_stmt.py` with hypotheses "region(d,c₂)" or "region(d,c₂)+order" for a pair of that orbit (`ns_reg_closed.json`). Columns: class;
the orbit; all hypotheses D(i,i) ≥ D(j,j) of the two files (region and order); Z; r; a; T; c; U pair / V pair; tree; md5 (cuts) of
C1 and C2 (files `certs/c<class>_act<d><c₂>s_C1_…json`, `…_C2_…json`). {nreg} rows.

| class | orbit of {{d,c₂}} | hypotheses | Z | r | a | T | c | U pair / V pair | tree | C1 md5 (cuts) | C2 md5 (cuts) |
|---|---|---|---|---|---|---|---|---|---|---|---|
{rtab}
Status of the region cover for the 19 classes (number of orbits; orbits closed; orbits open; an orbit is named by its first pair):

| class | orbits | closed | open |
|---|---|---|---|
{regt}

Second pass on the open regions (`ns_comb.py`, `ns_comb.jsonl`; diagonal mode 100 s and full mode 300 s per region, with the
hypothesis m ≤ θλ where Proposition 12.4 covers m ≥ θλ, otherwise full mode only): {combt or 'not run'}.
A region reported open after a budget is not final.

### 12.8 Kinds of certificates and coverage depth of the closures of this round

The closures of record of round 4 are: Theorem 11.2 (two files), Theorem 12.3 (75 pairs, 150 files), Theorem 12.5 ({nreg} pairs), and the
partial results of Proposition 12.4 ({len(MC['intervals'])} pairs). `ns_depth.py` reads the {len(D)} files: every file has exactly one mixed row, a **zero row** (coefficients −1
on types, no D-part), no join node, and no other mixed row. No triangle-rule row (Lemma T, §1–§2) and no row with a D-part is used
in any of them. The coverage depth in the sense of the lead's note (number of words of the parent node + number of words chosen at
one common row − 1; without join nodes this is the number of words of the parent node) is 2 for {dc[2]} files (node 1 below (u, v): all
C2 files and the C1 files without tree) and 3 for {dc[3]} files (C1 with T^{{ac}}: conditional words below (u, v, w)). The largest value
is 3. The argument of Proposition 12.2 itself uses the family through two coverage steps of depth 2 (one word w′ with colour c on one
row of R_T; one word w with colour a on one row of R_Z) and one hexagon on the words (W, w′, w) with W ∈ {{u, v}}.
Class 10 (support 8) is closed by the round-2 file `certs/s8_small_32_none.json`: a plain instance of 4 nodes, no mixed row, depth 3.
The thresholded instances of §12.7(b) have a mixed row with a D-part (a hypothesis on one word, not the triangle rule); none of them
is part of a closure.

### 12.9 Status of the 95 classes of the list after round 4

Closed (Certified, not refereed): 75 by Theorem 12.3, {len(rcl)} by Theorem 12.5 ({', '.join(rcl)}), and class 10 by §9.6. Open: {len(still)}
({', '.join(still)}), with the partial results of §12.7. No closure of this document for these classes uses the triangle rule.
"""
s = open('TPROOF.md').read(); pre = open(SC + 'TPROOF_before12.md').read(); assert s.startswith(pre); i = s.find('### 12.7 '); s = (s if i < 0 else s[:i]).rstrip('\n') + '\n\n' + txt
open('TPROOF.md', 'w').write(s); print('written', len(s.splitlines()), 'lines'); print(rtxt); print(regt)
