#!/usr/bin/env python3
"""ns_write.py: (re)write TPROOF.md sections 12.2-12.6 from the data files (ns_closures.json, ns_open.json, ns_verify.jsonl, ns_stmt.jsonl, val_ns.jsonl, ns_neg.jsonl).
 Everything before the line '### 12.2' is kept byte for byte."""
import json, collections, subprocess, sys
SC = '/tmp/claude-0/-home-user-erdos811-workspace/8d42b55d-bb73-54ec-a283-060cb67c94ac/scratchpad/lqt/'
subprocess.run(['python3', 'ns_table.py', SC + 'closure_table.md'], capture_output=True); subprocess.run(['python3', 'ns_open.py', SC + 'open_table.md'], capture_output=True)
J = json.load(open('ns_closures.json')); O = json.load(open('ns_open.json')); T = json.load(open('targets.json')); F = {f['cls']: f for f in json.load(open('ns_features.json'))}
tab = open(SC + 'closure_table.md').read(); otab = open(SC + 'open_table.md').read()
names = {r['C1'] for r in J} | {r['C2'] for r in J}; V = [json.loads(l) for l in open('ns_verify.jsonl')]; V = [v for v in V if v['cert'] in names]; assert len(V) == len(names) and all(v['ok'] for v in V)
W = [json.loads(l) for l in open('val_ns.jsonl')]; W = [w for w in W if w['cert'] in names]; NG = [json.loads(l) for l in open('ns_neg.jsonl')]
sh = collections.Counter(r['shape'] for r in J); bf = collections.Counter(r['before'] for r in J); tr = collections.Counter(r['tree'] for r in J); fm = collections.Counter(r['form'] for r in J)
gen = [r for r in J if r['form'] == 'general']; cls = lambda L: ', '.join(str(r['cls']) for r in L)
wc = collections.Counter((('C1' if '_C1_' in w['cert'] else 'C2'), w['tree_without_row']) for w in W); nowl = [r['cls'] for r in J if not r['wl_tables']]
adj = collections.Counter((k, v) for r in J for k, v in r['adj'].items()); dz = collections.Counter(r['degZ'] for r in J); n = len(J)
opn = [o['cls'] for o in O]; lv = lambda c: F[c]['leaves']
txt = f"""### 12.2 The scan and the theorem (Certified, not refereed)

Target list: the 95 classes with status OPEN in the lead's consolidation `LEAD_PM/classb_residue_consolidated.json` (made 28 Nov 2026,
12:08 UTC), copied with their row strings to `targets.json`. All 95 supports contain the whole diagonal. A row string lists, for
u = 0..5, the colours v with (u, v) ∈ S.

Scan (`nscheme2.py`). *Diagonal mode*: every C2 instance with Z = (q,q), r = q, T = (h,h), c ∉ {{h, q}} is run (120 depth-1 instances);
for every (Z, a, N) with an infeasible C2 the instance C1 is run without tree and then with the tree **T^{{ac}}**: for g ∈ {{q, a}}
(in general: g one of the two colours of the Z-cell or a) and every colour c₃ ≠ g: IF w has colour g on a row of A_g, a word has
colour c₃ on one such row (10 conditional words). *Full mode*: the same with all cells Z, T ∈ S and all colours r ≠ c (3240–4950
C2 instances per class, reduced by the symmetries of S). Time limit 20 s per instance; the diagonal instances left UNKNOWN were rerun
with 100 s. No hypothesis on D is used except the **order**: for every transposition (i j) of two colours that maps S onto itself,
D(i,i) ≥ D(j,j) (i < j).

**The order is without loss of generality.** Let Π, (u, v) be a covering rainbow-free family with a pair of record of support S.
Renaming the colours by a permutation π (in every word of Π) gives a covering rainbow-free family in which (πu, πv) is a pair of
record (agreements and split-compatibility are invariant; Lemma 2.1 of RPROOF), with table D′(πa, πb) = D(a, b). The
transpositions of colours that map S onto itself generate a product of full symmetric groups on the classes of the relation
"i = j or (i j) maps S onto itself" (if (i j) and (j k) do, so does (i k) = (i j)(j k)(i j)); a product of permutations sorting the
values D(g,g) inside each class maps S onto itself and produces a table of support S with D(i,i) ≥ D(j,j) for all i < j in a class.
The exchange of u and v is not used.

**Theorem 12.3 (Certified).** For every N, no covering rainbow-free family of balanced words has a minimum-agreement
non-split-compatible pair whose table has one of the following {n} supports (class numbers of L-QC's list):
{cls([r for r in J if r['shape'] == '51'])} (shape {{5,1}}); {cls([r for r in J if r['shape'] == '42'])} (shape {{4,2}}); and the {sh['6']} classes of shape {{6}} of the table of §12.3 (among them
the two forcing classes {cls([r for r in J if r['forcing']])}).

*Proof.* For each class the table of §12.3 gives the cells Z, T, the colours r, a, c and two certificates. C2 certifies
(Theorem 2.3) that, under the order, no word has colour c on a row of R_T and avoids colour r on all of R_Z; C1 certifies that no
word of N has colour a on a row of R_Z, N being defined by the U-side and V-side pairs of the table. By the paragraph above the order
may be assumed. Proposition 12.2 gives the claim. ∎

Each certificate is an instance of §2 with one mixed row (a zero row: all coefficients −1 on types, no D-part), the rule of
record on, and the order as its only hypotheses. {fm['diagonal']} closures have the diagonal form of §11 (Z = A_q, r = q, T = A_h, both sides
with the same pair); {fm['general']} use an off-diagonal T-cell ({cls(gen)}), found in full mode after the diagonal mode had failed; in
{sum(1 for r in gen if not (r['U_pair'] and r['V_pair']))} of these only one side is defined. {tr['none']} closures need no tree (two certificates of 2 nodes), {tr['T^ac']} use T^{{ac}} (12 nodes).
{sum(1 for r in J if not r['order'])} closures use no hypothesis at all, {sum(1 for r in J if r['order'])} use the order.

### 12.3 The {n} closures

Columns: class; shape; R = the class had resisted the designs run on it by L-QC (– = it had not been run at depth 2); the order
hypotheses (i≥j means D(i,i) ≥ D(j,j)); the Z-cell; r; a; the T-cell; c; the U-side and V-side pairs of N; the tree below w in C1;
md5 and (number of cuts) of the two files, named `certs/c<class>_frees_C1_z<Z>a<a>_<sides>_<none|ac>.json` and
`certs/c<class>_frees_C2_t<T>c<c>_z<Z>r<r>.json`. The same data with the CNF headers and CNF md5 of both verifiers: `ns_closures.json`.

| class | shape | L-QC | order | Z | r | a | T | c | U pair / V pair | tree | C1 md5 (cuts) | C2 md5 (cuts) |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
{tab}
### 12.4 Verification and controls

**Verification (all {len(V)} files).** `ns_verify.py` runs (1) `tqverify.py` (rebuilds the CNF from the instance description, re-derives
every cut from its integer multipliers, CaDiCaL, drat-trim) and (2) REF_31's `r31_verify.py` (independent CNF construction) followed by
`cadical --no-binary` and `drat-trim`. Result for every file: s UNSATISFIABLE and s VERIFIED from both, header = number of clauses
in the file (`ns_verify.jsonl`; {sum(v['cuts'] for v in V)} cuts in total, at most {max(v['cuts'] for v in V)} in one file; largest CNF {max(int(v['tq_header'].split()[3]) for v in V)} clauses).

**Form check (all {n} pairs).** `ns_stmt.py` shares no code with the scanner. It reads the two JSON files of a pair and checks:
same support, rule of record on, no other hypothesis than the order (recomputed from S); C2 = two nodes, node 1 a word with colour
c on a row of the T-cell, c ∉ T, one zero row on the single type (Z, r); C1 = node 1 a word with colour a on a row of the Z-cell,
a ∉ Z, a, r, c distinct, one zero row whose types are exactly the types of N computed from (a, r, c, T), at least one side defined;
every further node a conditional word below node 1 whose demand is given by covering. {n} of {n} pairs pass (`ns_stmt.jsonl`).

**Negative controls of the verifier (Evidence).** `ns_neg.py` deletes the zero row, or the order hypotheses, from a certificate and
runs `tqverify.py` on the damaged copy. Results (`ns_neg.jsonl`): {'; '.join('%s: zero row deleted → %s, order deleted → %s' % (g['cert'].split('_frees_')[0] + ' ' + g['cert'].split('_')[2], g['norow'].split(':')[0], g['nohyp'].split(':')[0]) for g in NG)}.
"REJECTED" means that a cut could not be re-derived; a damaged copy that still verifies shows that the deleted item is not used by that
certificate (the instance is then infeasible without it, which makes the statement stronger, not weaker).

**Word-level controls (Evidence; small N proves nothing for all N).** `val_ns.py` encodes the instance of a certificate at word level
(L-QD's `wl.py`, plus unit clauses for the zero row) on the three smallest integer tables with the support and the order (line sum
λ ≤ 7, N = 6λ between 18 and 42). {len(W)} instances on {len({w['cert'] for w in W})} certificates: all UNSAT, as the certificates say (`val_ns.jsonl`). The
control is weak for C1: on these small tables the tree without the zero row is already UNSAT in {wc[('C1','UNSAT')]} of {wc[('C1','UNSAT')] + wc[('C1','SAT')]} C1 cases; the zero
row is seen to matter (SAT without it, UNSAT with it) in {wc[('C2','SAT')]} of {wc[('C2','UNSAT')] + wc[('C2','SAT')]} C2 cases and {wc[('C1','SAT')]} C1 cases. No table with λ ≤ 7 was produced
for the classes {', '.join(map(str, nowl)) or 'none'}.

### 12.5 Statistics: what falls and what resists (Evidence)

Of the 95 OPEN classes of the list, the hypothesis-free row dichotomy with trees none / T^{{ac}} closes **{n}**:
{sh['51']} of 8 of shape {{5,1}} (two hubs), {sh['42']} of 19 of shape {{4,2}}, {sh['6']} of 67 of shape {{6}}, 0 of 1 of shape {{4,1,1}}; by the status of
the list, {bf['resists']} of the 34 classes that had resisted the designs run on them and {bf['never run at depth 2']} of the 61 never run at depth 2.

*Pattern of the closing pairs* (the first pair found in scan order, so partly an artefact of that order): the colour c that w′ takes
on the T-row is not a neighbour of a colour of T in the support graph (the graph on the colours with an edge {{x, y}} when (x,y) or
(y,x) is a cell) in {adj[('hc', False)]} of {n}; c is not a neighbour of a colour of Z in {adj[('qc', False)]}; {{a, c}} is not an edge in {adj[('ac', False)]}; a forbidden pair of N IS an
edge of the support graph in {adj[('ef', True)]}. The Z-colour has {', '.join('%d neighbours in %d closures' % (k, v) for k, v in sorted(dz.items()))} (0 = pinned colour).
So the typical closing configuration is: Z a class of a colour of small degree; w′ reaches a T-row in a colour foreign to T and to
Z; the word w is then forbidden to realise one cell pattern {{e,f}} that the pair (u,v) itself realises.

*What resists.* Not closed by Theorem 12.3: {', '.join(map(str, opn))}. Class 10 is support 8 of §9.6 and is closed there by
another certificate (`certs/s8_small_32_none.json`, hypothesis-free), so {len(opn) - 1} classes of the list remain open: {sum(1 for o in O if o['shape'] == '42')} of the 19
two-component classes of shape {{4,2}} (four colours plus a full 2×2 block on two colours) and {', '.join(str(o['cls']) for o in O if o['shape'] == '6') or 'no'} of shape {{6}}.
Every class not closed has at least two leaves in the support graph (colours with exactly one neighbour): {sum(1 for c in opn if lv(c) >= 2)} of {len(opn)};
among the {n} closed classes {sum(1 for r in J if lv(r['cls']) >= 2)} have two or more leaves and {sum(1 for r in J if lv(r['cls']) < 2)} have fewer.

Partial results for the classes not closed (hypothesis-free with the order; F = FEASIBLE, a final verdict; U = UNKNOWN at the time
limit). Columns: class; shape; rows; diagonal mode: infeasible C2 / all C2, verdicts of the C1 instances with T^{{ac}}; full mode:
the same (20 s per instance, 150–300 s per class, "(budget)" = not all instances were run); regions of the cover by the two
largest active diagonal cells where they were run (with the order; trees none, T^{{ac}}); the off-diagonal cells of the feasible table
D/λ of one C1 instance with T^{{ac}} (`ns_open.json` has the instance and the full table; `nscheme2.jsonl` has the table of every
FEASIBLE instance).

| class | shape | rows | diag: C2 inf. | diag: C1 | full: C2 inf.; C1 | regions | a feasible table (off-diagonal cells) |
|---|---|---|---|---|---|---|---|
{otab}
What was tried beyond the plain scan on resisting classes (all without success; records `nscheme2.jsonl`, `ns_one.jsonl`):
- *Class 2867* (3-leaf star with centre plus a block on colours 1, 2). Cover by the two largest active diagonal cells: 2 regions are
  empty, on the other 3 every C1 with none / T^{{ac}} is FEASIBLE; with the larger trees (T^{{ac}} + hand tree, 22 conditional words; all
  30 conditional words) the instances are UNKNOWN at 40–60 s with 1400–1700 cuts. The hardest T^{{ac}} instance (Z = A_1, a = 2, pair
  {{0,3}}, region {{1,2}}) became FEASIBLE after 187 s and 1017 cuts at m = n₃ = 0.205, n₄ = 0.243, n₅ = 0.347 (m = D(1,2)/λ, n_l = D(0,l)/λ).
- *Class 47647* (block on colours 2, 3 with parameter m = D(2,3)/λ). In the hypothesis-free scan the feasible tables have m ≥ 0.6 when
  Z is a block class and m ≤ 0.25 when Z is outside the block, but splitting D-space at m = 0.5 does not help: on each side every
  instance stays FEASIBLE, most of them at the boundary m = 0.5; the same at 0.4 and 0.6 for the two instances tried.
- *Class 5103*: one instance (Z = A_5, a = 3, pair {{0,1}}, T^{{ac}}) is still UNKNOWN after 300 s and 3129 cuts.
- *Classes 2868, 2869, 2870, 2958, 417, 47845, regions*: with the cover by the two largest active diagonal cells some regions close and
  others do not (table above for 2868; the other five were then closed hypothesis-free in full mode).
The thresholded version (12.1 item 4; `nscheme3.py`) is written but was not run.

### 12.6 Remarks

1. Class 79 is support 55 of the sample (§9.3, left open there); it is closed here by the pair of the table. The 4-leaf star with
   centre (class 61, §11) is the same scheme with the leaf order as its order hypothesis.
2. Theorem 12.3 rests on Theorem 2.3 for instances with mixed rows (§2), on the two verifiers, and on Proposition 12.2. It is not
   refereed.
3. The scan order stops at the first closing pair; several classes have many closing pairs (not enumerated).
"""
s = open('TPROOF.md').read(); pre = open(SC + 'TPROOF_before12.md').read(); assert s.startswith(pre); i = s.index('### 12.2 The scan and the theorem'); s = s[:i] + txt
open('TPROOF.md', 'w').write(s); print('written', len(s.splitlines()), 'lines; closures', n, 'open', len(opn))
