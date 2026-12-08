# L-QR: the residual class (a) supports, by region covers and coupled trees (28 Nov 2026)

Status: written by the lane, unrefereed. Labels: Proved / Certified / Evidence / Refuted (verified) / Open.
Everything is in `prover/lanes/LQR/`. Logs are in the scratchpad directory named in the lane report.

## 0. What is claimed

Words are balanced maps [N] → [6], λ = N/6. RF = no rainbow hexagon; covering = every (row, colour) cell is hit.
D_pq(a,b) = #{x : p(x) = a, q(x) = b}; agr = trace of D; sc = support inside one of the 20 masks (`DPROOF.md` §0).
**Rule of record:** (u, v) is a non-sc pair of minimum agreement among the non-sc pairs of Π; then any two words p, q of Π
satisfy sc(p,q) or agr(p,q) ≥ agr(u,v).

For each support S listed as **Certified** in §4:

> **Statement K(S).** For every N there is no covering RF family Π of balanced words [N] → [6] with a pair (u, v) such
> that, after one colour permutation applied to all words (and possibly exchanging the names u and v),
> supp D_uv = S exactly and (u, v) is of minimum agreement among the non-sc pairs of Π.

S is given as six rows of the 6 × 6 pattern, row = colour of u, column = colour of v, e.g.
`.11111/111.../1.1.../1..1../1...1./1....1` (index 51 of `LQH/residue_final.json`).

What is used from elsewhere (all refereed, REF_24 / REF_28):
- a hexagon on three words depends only on the three pair supports;
- the rule of record;
- the cut rule for coupled nodes and Lemma 3.1 / Theorem 3.2 of `LQD/DPROOF.md` (re-derived by REF_28 for exactly the
  kind of instance used here: root, one unconditional coverage node, conditional coverage nodes under it, linear
  hypotheses on D with κ = 0).

## 1. Instances

All instances here have the same shape (`rtree.py`, `rsum.py`):

- **Hypotheses** on D = D_uv: a list of integer linear inequalities Σ coef(s)·D(s) ≥ 0 over cells s ∈ S.
- **Level 1.** One word p: *p covers a row of (u,v)-type (d,d) in colour c2.* Exists by covering, because (d,d) ∈ S.
- **Level 2** (the "hand" design of S5). Let M be the set of colours m with (m,m) ∉ S, and E the colours outside
  M ∪ {d, c2}. For g ∈ E with (g,g) ∈ S and c3 ∈ E ∖ {g}: *if a row of (u,v,p)-type (g,g,g) exists, the word q_{g,c3}
  covers one such row in colour c3.* These nodes are conditional (trigger = presence of the type (g,g,g)).
- RF is imposed on every triple of words inside a node ({u,v,p} and {u,v,p,q}); the rule of record on every pair of
  words inside a node other than (u,v). Words of different nodes are never compared, no word is assumed distinct from
  another, and nothing depends on N.

By Theorem 3.2 of `DPROOF.md`: if the CNF of such an instance is unsatisfiable, then no covering RF family contains a
min-agreement non-sc pair (u,v) with supp D_uv = S whose matrix D_uv satisfies the hypotheses.

Notation: **T(d,c2)** is the instance with level-1 cell (d,d), colour c2 and the level 2 above; its hypotheses depend on
the scheme (§2).

**Grown level 2** (`rgrow.py`). Some instances carry more conditional nodes of the same legal kind: for a (u,v,p)-type
σ = (a,b,c) with (a,b) ∈ S and a colour c3 ∉ {a,b,c}: *if a row of (u,v,p)-type σ exists, the word q_{σ,c3} covers one such
row in colour c3.* (If σ is the requirement type (d,d,c2) of p the node is unconditional.) Which (σ, c3) are present was
decided by a search loop: run the instance; if the engine answers FEASIBLE, add the nodes for the types σ that carry mass
in its LP solution, for every c3 ∉ σ; repeat. The loop is only a way of choosing the node list. The certified object is
the final instance, whose node list is in the certificate and is printed by the verifier (`instance` field of the record);
its legality is checked by the verifier (step 1 of §3), and Lemma 1.1 / Theorem 3.2 of `DPROOF.md` apply to it as to any
instance.

## 2. Covers of D-space

Let Δ = {c : (c,c) ∈ S} be the diagonal colours of S, and Stab(S) the set of pairs (π, sw), π ∈ S_6, sw ∈ {0,1}, with
{(πa, πb)} = S (cells transposed first if sw = 1). `rtree.stab` enumerates it by brute force over 720 × 2 candidates.

**Lemma 2.1 (renaming).** Let Π be a covering RF family with a min-agreement non-sc pair (u, v), supp D_uv = S, and let
(π, sw) ∈ Stab(S). Put Π′ = {π∘w : w ∈ Π} and (u′, v′) = (π∘u, π∘v) if sw = 0, (π∘v, π∘u) if sw = 1. Then Π′ is covering and
RF, (u′, v′) is a min-agreement non-sc pair of Π′, supp D_u′v′ = S, and D_u′v′(πa, πb) = D_uv(a, b) (sw = 0), resp.
D_u′v′(πb, πa) = D_uv(a, b) (sw = 1). In particular D_u′v′(πc, πc) = D_uv(c, c) for every colour c.
*Proof.* A colour permutation applied to all words preserves balance, covering, rainbow hexagons, agreements, and permutes
the 20 masks; the roles of u and v are symmetric in "non-sc pair of minimum agreement". ∎

### 2a. Scheme "diag": the two largest diagonal cells

For an ordered pair (d, c2) of distinct colours of Δ let

> **H_diag(d,c2):**  D(d,d) ≥ D(g,g) and D(c2,c2) ≥ D(g,g) for every g ∈ Δ ∖ {d, c2}.

**Lemma 2.2 (cover).** For every matrix D with support S there is an unordered pair {d, c2} ⊆ Δ with H_diag(d,c2) (which
is the same statement as H_diag(c2,d)).
*Proof.* Take d, c2 with the two largest values of D(c,c), c ∈ Δ, ties broken arbitrarily. ∎

**Proposition 2.3.** Suppose that for every orbit O of unordered pairs of Δ under Stab(S) there are a pair {d, c2} ∈ O and
an orientation such that the instance T(d,c2) with hypotheses H_diag(d,c2) has an unsatisfiable CNF. Then K(S) holds.
*Proof.* Let Π, (u, v) be a counterexample. By Lemma 2.2, D_uv satisfies H_diag(d′,c2′) for some pair {d′, c2′}; its orbit
contains a certified pair {d, c2} = {πd′, πc2′} with (π, sw) ∈ Stab(S). By Lemma 2.1 the family Π′ has a min-agreement
non-sc pair with support S whose matrix D′ has D′(πc,πc) = D(c,c), hence satisfies H_diag(d,c2) (the hypothesis is
symmetric in d and c2, so the orientation does not matter). This contradicts Theorem 3.2 of `DPROOF.md` for T(d,c2). ∎

For the pure 5-leaf star, D(l,l) = λ − n_l, so H_diag(1,2) is the hypothesis of Theorem S5 and T(1,2) is its instance.

### 2b. Scheme "sum": the two smallest leaf sums (supports with exactly one missing diagonal colour m)

s_l := D(m,l) + D(l,m) for l ≠ m, a cell outside S counting 0.

> **H_sum(d,c2):**  s_d ≤ s_g and s_c2 ≤ s_g for the three colours g outside {m, d, c2}.

An inequality whose left side is identically 0 is omitted; a pair for which a right side is identically 0 and the left
side is not (so that the region is empty because D ≥ 1 on S) is recorded as EMPTY-REGION and needs no instance.
Lemma 2.2 and Proposition 2.3 hold verbatim with "the two smallest s_l": every stabiliser element fixes m, and
s′_{πl} = s_l by Lemma 2.1 (for sw = 1 the two summands are exchanged).

### 2c. Empty regions found by the engine

For some pairs the hypotheses contradict balance (for instance D(d,d) ≥ D(5,5) = λ when colour 5 is pinned). The engine
then returns a cut that involves the root only, with an empty clause. The verifier re-derives that cut from its integers
like any other and reports `REGION EMPTY`; no SAT call is needed (a region with no D needs no instance).

### 2d. One instance without hypotheses

If an instance with NO hypothesis on D is unsatisfiable, K(S) follows from Theorem 3.2 directly: no cover and no renaming
is needed. This is the case for #16, #17, #33 (one grown instance each). For #18 (sum scheme) the only non-empty region
has an empty hypothesis list (the pinned colours 4, 5 have s = 0). For #9 the only non-empty region is {4,5}; its
hypotheses D(4,4), D(5,5) ≥ D(g,g) are in the certificate but hold for every D, because the colours 4, 5 are pinned
(D(4,4) = D(5,5) = λ).

### 2e. Splits inside a region

A region R (a list of hypotheses) may be split by one more inequality h: R = (R ∧ h ≥ 0) ∪ (R ∧ −h ≥ 0), which is exhaustive
because a number is ≥ 0 or ≤ 0. Each half then needs its own certified instance, with the hypotheses of R and the extra
one. Used only where stated in §4.

## 3. Certification (`rverify.py`)

Own code; no import of `dq.py`, `dqverify.py` or `r28_verify.py`; exact Python integers.

1. Legality of the instance: root, coverage nodes only (one parent, one new word, requirement (σ, c) with (σ_u, σ_v) ∈ S);
   a node may be unconditional only if its parent is the root or σ is the requirement type of the parent.
2. The CNF is rebuilt from the definitions: RF for every triple of words inside a node and every ordering of the six
   colours (a (u,v)-literal replaced by the constant [cell ∈ S]); min-agreement G ∨ 20 selectors ∨ ¬triggers of the
   ancestors of the first node containing the pair; presence A_n(τ) → Q_ij(τ_i, τ_j), A_n(τ) → A_P(τ|P); requirement.
3. **Every stored cut** is verified from its integer multipliers: sign conditions, c_λ ≥ 0, (Z > 0 or c_λ > 0),
   g_0 ≤ 0 on S, g_n recomputed on all types of every node touched; the clause is then written
   (positive types, ¬G for ω > 0, ¬Trig for all conditional ancestors).
4. **Every image**: the verifier generates the automorphisms of the instance itself (it does not read the list in the
   certificate), relabels the MULTIPLIERS of every stored cut by every automorphism, and verifies each relabelled cut by
   step 3. No clause enters the CNF without step 3, so the automorphisms are not part of the trust base.
5. DIMACS; CaDiCaL (`--no-binary`, DRAT) and drat-trim; recorded: md5 of certificate and CNF, header, clause count of
   the file, solver verdict, drat-trim verdict.

"Certified" in §4 means: step 3 passed for every stored cut and every image, `s UNSATISFIABLE`, `s VERIFIED`,
header = file count; or `REGION EMPTY` by a verified root-only cut.

The engine is L-QD's `dq.py` (md5 ff5e5f1f38efd9ca0435b7406d1a27d2 at the time of copy, kept as `dq_lqd_ff5e5f1f.py`)
with one changed line (a crash when a cut has no node; md5 of the patched file 7277530c5457d4c9295cacc43081402a).
The engine is not trusted: only its integer multipliers are read.

## 4. Certified supports: the residual list of L-QH

Of the 32 supports of `LQH/residue_final.json` other than index 45 (Theorem S5): indices 3 and 22 (3- and 4-leaf stars) were certified by lane L-QD and are not treated here. Of the remaining 30, **27 are Certified here: 1, 2, 7, 9, 12, 13, 15, 16, 17, 18, 20, 23, 24, 25, 27, 32, 33, 35, 40, 46, 47, 48, 49, 50, 51, 52, 53.** Open: 4, 10, 19 (§6).

**How to read a section.** Each row is one region of D-space with one certificate. The regions of a section cover every D (§2a/§2b: take the two largest diagonal cells, resp. the two smallest sums; the pairs of one orbit are carried to the certified pair by the stabiliser elements listed under the table, Lemma 2.1). The hypotheses are read from the certificate. For rows marked "grown nodes" **the certified object is the final instance alone**: its node list is in the certificate (compact list in Appendix A); the loop that chose the nodes is not part of the proof and nothing about it needs to be trusted or re-run. "cuts verified" counts every stored cut and every image under every instance automorphism, each re-derived from its integer multipliers (§3). Certificates above 5 MB are stored gzip-compressed (`.json.gz`); the md5 is that of the uncompressed content, and `rverify.py` reads both forms.

### #1  `1..1../.11.../.11.../1..1../.....1/....1.`  (10 cells, |Stab(S)| = 32)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {0,1} {0,2} {1,3} {2,3} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(0,0) ≥ D(2,2); D(0,0) ≥ D(3,3) | T(1,0) + 51 grown nodes (App. A) | `r1_diag_grow_10_out.json.gz` | `50e4f526aee52cda876354414cbb8d30` | 7098 / 2 / 14196 | `p cnf 22227 229323` | 229323 | `8ac08ac0565173694779ebbc86261b90` | s UNSATISFIABLE | s VERIFIED |
| {0,3} {1,2} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(0,0) ≥ D(1,1); D(0,0) ≥ D(2,2) | T(3,0) + 44 grown nodes (App. A) | `r1_diag_grow_30_out.json.gz` | `e7d3dcac1914e1f132f3d89cd7cda760` | 4300 / 2 / 8600 | `p cnf 17202 183874` | 183874 | `af1ae1ce1c637c4901703fe5dc9f4c9a` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {0,2} = π{1,0}, π = 021345; {1,3} = π{1,0}, π = 130245; {2,3} = π{1,0}, π = 230145; {1,2} = π{3,0}, π = 103245.

### #2  `1....1/.1.1../..1.1./...1.1/..1.1./11....`  (12 cells, |Stab(S)| = 4)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {0,1} {0,3} | D(0,0) ≥ D(2,2); D(0,0) ≥ D(3,3); D(0,0) ≥ D(4,4); D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4) | T(0,1) | `r2_diag_01_hand.json.gz` | `0cbb0cc02c39a61972881c7fc95f7e6c` | 1235 / 2 / 2470 | `p cnf 2786 28709` | 28709 | `0766ebd90c7c0bdd4a8ac8bcdce7f918` | s UNSATISFIABLE | s VERIFIED |
| {0,2} {0,4} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(0,0) ≥ D(1,1); D(0,0) ≥ D(3,3); D(0,0) ≥ D(4,4) | T(2,0) + 64 grown nodes (App. A) | `r2_diag_grow_20_out.json.gz` | `b89238eee861d95b4c19fb20a2bd68ab` | 19318 / 1 / 19318 | `p cnf 32239 325883` | 325883 | `04e298cba44b8164e3366f31cffd6f50` | s UNSATISFIABLE | s VERIFIED |
| {1,2} {1,4} {2,3} {3,4} | D(1,1) ≥ D(0,0); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(2,2) ≥ D(0,0); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4) | T(1,2) | `r2_diag_12_hand.json.gz` | `1ef8b665860befe7e30ce0f0dbe7f4a1` | 3796 / 1 / 3796 | `p cnf 3083 31873` | 31873 | `9c48fa9e405d3a47c418a4287ab7270e` | s UNSATISFIABLE | s VERIFIED |
| {1,3} | D(1,1) ≥ D(0,0); D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(3,3) ≥ D(0,0); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4) | T(1,3) | `r2_diag_13_hand.json.gz` | `56206a18b8a14e61fbf8650e12e937f3` | 551 / 2 / 1102 | `p cnf 2560 26004` | 26004 | `8d4dcbe489e1305f18d569b0f27fedef` | s UNSATISFIABLE | s VERIFIED |
| {2,4} | D(2,2) ≥ D(0,0); D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(4,4) ≥ D(0,0); D(4,4) ≥ D(1,1); D(4,4) ≥ D(3,3) | T(2,4) | `r2_diag_24_hand.json.gz` | `75fb5b63876f400fe01a3a44fae5ac0a` | 318 / 2 / 636 | `p cnf 2552 25503` | 25503 | `1fee27e577c6b0b4f9e902704416f20c` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {0,3} = π{0,1}, π = 032145 with u ↔ v; {0,4} = π{2,0}, π = 014325; {1,4} = π{1,2}, π = 014325; {2,3} = π{1,2}, π = 032145 with u ↔ v; {3,4} = π{1,2}, π = 034125 with u ↔ v.

### #7  `.1..11/11..../..11../..11../.1..1./1....1`  (13 cells, |Stab(S)| = 2)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} {1,3} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r7_diag_12_hand.json` | `5697888d36a893c6781b1fa956c8b52d` | 20 / 1 / 20 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,4} | D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5); D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(5,5) | T(4,1) | `r7_diag_41_hand.json.gz` | `64c81c44a535850285e23c6e6b7b52ac` | 344 / 2 / 688 | `p cnf 2740 26645` | 26645 | `322f04c386d0a4c4e0fcfeff62cbd3d3` | s UNSATISFIABLE | s VERIFIED |
| {1,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(1,5) | `r7_diag_15_hand.json` | `95082717ff78bc6d4ad756311ddda8c0` | 20 / 2 / 40 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {2,3} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5); D(3,3) ≥ D(1,1); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(2,3) | `r7_diag_23_hand.json.gz` | `740f2e5e69fe97b8df647efeafed6017` | 395 / 1 / 395 | `p cnf 2794 26714` | 26714 | `38a352a64aa50c94b4baae1989eb794e` | s UNSATISFIABLE | s VERIFIED |
| {2,4} {3,4} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(2,2) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(2,4) | `r7_diag_24_hand.json.gz` | `c3847512c64d9dbb7bc074cc41560f41` | 3589 / 1 / 3589 | `p cnf 3520 34264` | 34264 | `e0ac286b8c1e564fc189b4e781a1c3b7` | s UNSATISFIABLE | s VERIFIED |
| {2,5} {3,5}, half 04 ≤ 44 (§2e) | D(5,5) ≥ D(1,1); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4); D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(4,4) ≥ D(0,4) | T(5,2) | `r7_diag_grow_52_out_04le44.json.gz` | `683a252d4a8acd0888f55203fbc5fbdd` | 3916 / 1 / 3916 | `p cnf 3559 34825` | 34825 | `46c96bae00387c6a8ce0307304186e39` | s UNSATISFIABLE | s VERIFIED |
| {2,5} {3,5}, half 44 ≤ 04 (§2e) | D(5,5) ≥ D(1,1); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4); D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(0,4) ≥ D(4,4) | T(5,2) + 69 grown nodes (App. A) | `r7_diag_grow_52_out_44le04.json.gz` | `7a7d07226e9487092a49087b400d8020` | 37169 / 1 / 37169 | `p cnf 39602 395978` | 395978 | `c17bc74577718a782397033e1f841aa9` | s UNSATISFIABLE | s VERIFIED |
| {4,5} | D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3) | T(4,5) | `r7_diag_45_hand.json.gz` | `1de2c74a9c6449fbdca5ed0a2eb07ab1` | 1335 / 2 / 2670 | `p cnf 3132 30942` | 30942 | `6938881320b102112d0377b53ffefb27` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {1,3} = π{1,2}, π = 013245; {3,4} = π{2,4}, π = 013245; {3,5} = π{5,2}, π = 013245.

### #9  `111.../111.../11.1../..11../....1./.....1`  (13 cells, |Stab(S)| = 8)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {0,1} | D(0,0) ≥ D(3,3); D(0,0) ≥ D(4,4); D(0,0) ≥ D(5,5); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5) | T(0,1) | `r9_diag_01_hand.json` | `168eaecbdc35f1e3638c8c2828b7fd21` | 20 / 4 / 80 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {0,3} {1,3} | D(0,0) ≥ D(1,1); D(0,0) ≥ D(4,4); D(0,0) ≥ D(5,5); D(3,3) ≥ D(1,1); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(0,3) | `r9_diag_03_hand.json` | `ddbaffc1b05c50d99e0aee61ab711556` | 20 / 4 / 80 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {0,4} {0,5} {1,4} {1,5} | D(0,0) ≥ D(1,1); D(0,0) ≥ D(3,3); D(0,0) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(0,4) | `r9_diag_04_hand.json` | `869b4c4490ad89f135ebbb47dce0ba0a` | 20 / 2 / 40 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {3,4} {3,5} | D(3,3) ≥ D(0,0); D(3,3) ≥ D(1,1); D(3,3) ≥ D(5,5); D(4,4) ≥ D(0,0); D(4,4) ≥ D(1,1); D(4,4) ≥ D(5,5) | T(3,4) | `r9_diag_34_hand.json` | `b61682f67697b6e7f34b287272a5d37f` | 20 / 4 / 80 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {4,5} | D(4,4) ≥ D(0,0); D(4,4) ≥ D(1,1); D(4,4) ≥ D(3,3); D(5,5) ≥ D(0,0); D(5,5) ≥ D(1,1); D(5,5) ≥ D(3,3) | T(4,5) | `r9_diag_45_hand.json.gz` | `d30f8ede8570a160161ec5ce42116e48` | 194 / 4 / 776 | `p cnf 2884 27280` | 27280 | `fdadc504f5b4a4bf31b76ef0ce8213ab` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {1,3} = π{0,3}, π = 102345; {0,5} = π{0,4}, π = 012354; {1,4} = π{0,4}, π = 102345; {1,5} = π{0,4}, π = 102354; {3,5} = π{3,4}, π = 012354.

### #12  `11.1../111.../.11.../1..1../.....1/....1.`  (12 cells, |Stab(S)| = 8)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {0,1} | D(0,0) ≥ D(2,2); D(0,0) ≥ D(3,3); D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3) | T(0,1) | `r12_diag_01_hand.json` | `afd1c70754736432572e1d3c54da01d8` | 19 / 4 / 76 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {0,2} {1,3} | D(0,0) ≥ D(1,1); D(0,0) ≥ D(3,3); D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3) | T(0,2) | `r12_diag_02_hand.json` | `787b6e8f402a59436b48504206126fad` | 19 / 4 / 76 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {0,3} {1,2} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(0,0) ≥ D(1,1); D(0,0) ≥ D(2,2) | T(3,0) + 62 grown nodes (App. A) | `r12_diag_grow_30_out.json.gz` | `5e8baec8b98dec979769deed9592bc27` | 10802 / 2 / 21604 | `p cnf 27921 289096` | 289096 | `7a0c96e24710a26bdafbcfd4f1fcc540` | s UNSATISFIABLE | s VERIFIED |
| {2,3} | D(3,3) ≥ D(0,0); D(3,3) ≥ D(1,1); D(2,2) ≥ D(0,0); D(2,2) ≥ D(1,1) | T(3,2) + 114 grown nodes (App. A) | `r12_diag_grow_32_out.json.gz` | `09ad0a277c887293f15080004661e0b4` | 28122 / 1 / 28122 | `p cnf 47193 496031` | 496031 | `f365033b7ce511c5fe76db4e9e8c42cd` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {1,3} = π{0,2}, π = 103245; {1,2} = π{3,0}, π = 103245.

### #13  `.11..1/.1..1./..11../1..1../1...1./1....1`  (13 cells, |Stab(S)| = 4)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} {3,4} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r13_diag_12_hand.json.gz` | `0408c9eb4ad4f32f20b4e3a4e6510c05` | 1196 / 1 / 1196 | `p cnf 3056 29423` | 29423 | `b494b52d92e9fbd26087059333d6f9a9` | s UNSATISFIABLE | s VERIFIED |
| {1,3} {2,4} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r13_diag_13_hand.json.gz` | `ab5ca166a9edb2fa4fbf8caa752d73b5` | 1237 / 1 / 1237 | `p cnf 3064 29512` | 29512 | `e76e55be97382a32791f5b9b3ff010f3` | s UNSATISFIABLE | s VERIFIED |
| {1,4} {2,3} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(5,5); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(1,4) | `r13_diag_14_hand.json.gz` | `79ca6de93900f5ead6cd440d3b582b18` | 409 / 1 / 409 | `p cnf 2550 25600` | 25600 | `a796aee67ab0a93e6e495793eae4c06f` | s UNSATISFIABLE | s VERIFIED |
| {1,5} {2,5} {3,5} {4,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(1,5) | `r13_diag_15_hand.json.gz` | `566a2c3cecb6cb50f4430d439f4009e3` | 423 / 1 / 423 | `p cnf 2623 26052` | 26052 | `0fa72096a334d403cb81a3a2aac12252` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {3,4} = π{1,2}, π = 034125 with u ↔ v; {2,4} = π{1,3}, π = 021435; {2,3} = π{1,4}, π = 021435; {2,5} = π{1,5}, π = 021435; {3,5} = π{1,5}, π = 034125 with u ↔ v; {4,5} = π{1,5}, π = 043215 with u ↔ v.

### #15  `.1..11/1.11../.11.../.1.1../1...1./1....1`  (14 cells, |Stab(S)| = 16)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {2,3} {4,5} | D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(2,3) | `r15_diag_23_hand.json.gz` | `af2d42bad993228e648556be9ad84591` | 191 / 4 / 764 | `p cnf 1278 11371` | 11371 | `4758834c9a4af341054646f6586bc4b2` | s UNSATISFIABLE | s VERIFIED |
| {2,4} {2,5} {3,4} {3,5} | D(2,2) ≥ D(3,3); D(2,2) ≥ D(5,5); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(2,4) | `r15_diag_24_hand.json.gz` | `a4632a6e521c24079e09c67f95da5819` | 179 / 2 / 358 | `p cnf 1131 10164` | 10164 | `276734502d20cfadabbdfb65f3665214` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {4,5} = π{2,3}, π = 104523; {2,5} = π{2,4}, π = 012354; {3,4} = π{2,4}, π = 013245; {3,5} = π{2,4}, π = 013254.

### #16  `11.1../11..../1..1../..1.../.....1/....1.`  (10 cells, |Stab(S)| = 4)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {0,1} | none | T(1,0) + 52 grown nodes (App. A) | `r16_diag_grow_10_out.json.gz` | `e43e02ab6d50240fd0e5523df6a1bb2d` | 8739 / 1 / 8739 | `p cnf 20091 213340` | 213340 | `8b81da939d7c539c74100303764a2473` | s UNSATISFIABLE | s VERIFIED |

### #17  `.111../11..../1..1../1.1.../.....1/....1.`  (11 cells, |Stab(S)| = 8)

One instance without hypotheses (§2d); no cover and no symmetry is used.

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| all D | none | p covers a (1,1)-row in colour 0 + 49 grown nodes (App. A) | `r17_g1_110_free_out.json.gz` | `9741d215ca90a2fa9648ded8fd6b2555` | 4404 / 1 / 4404 | `p cnf 17414 188065` | 188065 | `29d2e9fe21c8b80d411c963d26396b2b` | s UNSATISFIABLE | s VERIFIED |

### #18  `.111../111.../1.1.../1..1../....1./.....1`  (12 cells, |Stab(S)| = 4)

Cover: scheme **sum** (§2b), regions = orbits of unordered pairs of colours ≠ 0 under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | contradictory: s_1 <= s_4 = 0 | none needed: the region is empty because D ≥ 1 on S | | | | | | | | |
| {1,3} {2,3} | contradictory: s_1 <= s_4 = 0 | none needed: the region is empty because D ≥ 1 on S | | | | | | | | |
| {1,4} {1,5} {2,4} {2,5} | contradictory: s_1 <= s_5 = 0 | none needed: the region is empty because D ≥ 1 on S | | | | | | | | |
| {3,4} {3,5} | contradictory: s_3 <= s_5 = 0 | none needed: the region is empty because D ≥ 1 on S | | | | | | | | |
| {4,5} | none | T(4,5) | `r18_sum_45_hand.json.gz` | `118fd0f9fb3dd061a9f1518f91e5d542` | 217 / 2 / 434 | `p cnf 2678 25889` | 25889 | `b1e5dfd2973a679f46e3f68d920263da` | s UNSATISFIABLE | s VERIFIED |

### #20  `11..1./1.11../.111../.1.1../1...1./.....1`  (14 cells, |Stab(S)| = 2)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {0,2} {0,3} | D(0,0) ≥ D(3,3); D(0,0) ≥ D(4,4); D(0,0) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(0,2) | `r20_diag_02_hand.json` | `51db7bdcf68c7bddf3b2b8568b367378` | 21 / 1 / 21 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {0,4} | D(0,0) ≥ D(2,2); D(0,0) ≥ D(3,3); D(0,0) ≥ D(5,5); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(0,4) | `r20_diag_04_hand.json` | `300ea826ea429432ef49a17753100fe9` | 21 / 2 / 42 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {0,5} | D(0,0) ≥ D(2,2); D(0,0) ≥ D(3,3); D(0,0) ≥ D(4,4); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(0,5) | `r20_diag_05_hand.json` | `b9754d03bfcb8a7bdafa342e075dc5d6` | 21 / 2 / 42 | — | — | — | one verified cut with EMPTY clause (root-only cut) | not needed |
| {2,3} | D(2,2) ≥ D(0,0); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5); D(3,3) ≥ D(0,0); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(2,3) | `r20_diag_23_hand.json` | `f20680658e68a578f0d2662353a8553d` | 21 / 1 / 21 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {2,4} {3,4} | D(2,2) ≥ D(0,0); D(2,2) ≥ D(3,3); D(2,2) ≥ D(5,5); D(4,4) ≥ D(0,0); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(2,4) | `r20_diag_24_hand.json` | `962885167687100d539eb42ffe98b0e3` | 21 / 1 / 21 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {2,5} {3,5} | D(2,2) ≥ D(0,0); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(5,5) ≥ D(0,0); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(2,5) | `r20_diag_25_hand.json.gz` | `0ff6a1a3254368d3b597befa9e9cbda0` | 311 / 1 / 311 | `p cnf 2664 25826` | 25826 | `8060ca5f364e57b6f77d895d1ab46368` | s UNSATISFIABLE | s VERIFIED |
| {4,5} | D(5,5) ≥ D(0,0); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(4,4) ≥ D(0,0); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3) | T(5,4) + 74 grown nodes (App. A) | `r20_diag_grow_54_out.json.gz` | `689233ab582bde5cf87cb7d217c22676` | 5417 / 1 / 5417 | `p cnf 33636 336496` | 336496 | `2299c2ba192bd37ef1b14ec209a6050c` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {0,3} = π{0,2}, π = 013245 with u ↔ v; {3,4} = π{2,4}, π = 013245 with u ↔ v; {3,5} = π{2,5}, π = 013245 with u ↔ v.

### #23  `.1.111/.11.../1.1.../1..1../1...1./1....1`  (14 cells, |Stab(S)| = 12)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r23_diag_12_hand.json.gz` | `d5c103b2e05e67a8a015ba17ab04e804` | 582 / 6 / 3492 | `p cnf 3846 36101` | 36101 | `c822bcb25f260649c0dc78393a7e179b` | s UNSATISFIABLE | s VERIFIED |
| {1,3} {1,4} {1,5} {2,3} {2,4} {2,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r23_diag_13_hand.json.gz` | `cdb49240fb3782e6257f2a658e5e1c9b` | 778 / 2 / 1556 | `p cnf 3460 31974` | 31974 | `ced4a586d805168d41aff02d551d49ba` | s UNSATISFIABLE | s VERIFIED |
| {3,4} {3,5} {4,5} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r23_diag_34_hand.json.gz` | `26f728f91037cc3372ba60df0d826112` | 132 / 2 / 264 | `p cnf 2362 24111` | 24111 | `a474e9422e08244f8b19523c3b7fd5a4` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {1,4} = π{1,3}, π = 012435; {1,5} = π{1,3}, π = 012534; {2,3} = π{1,3}, π = 021345 with u ↔ v; {2,4} = π{1,3}, π = 021435 with u ↔ v; {2,5} = π{1,3}, π = 021534 with u ↔ v; {3,5} = π{3,4}, π = 012354; {4,5} = π{3,4}, π = 012453.

### #24  `.1.111/111.../.11.../1..1../1...1./1....1`  (15 cells, |Stab(S)| = 12)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r24_diag_12_hand.json.gz` | `0d5cf86b3e37418f395edf4b31643d7d` | 1098 / 12 / 13176 | `p cnf 4182 47153` | 47153 | `d3ea5fddf8b2f6656d7187cd0ba33f61` | s UNSATISFIABLE | s VERIFIED |
| {1,3} {1,4} {1,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r24_diag_13_hand.json` | `1b086f698936526bf2db132adadc48fb` | 22 / 4 / 88 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {2,3} {2,4} {2,5} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5); D(3,3) ≥ D(1,1); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(2,3) | `r24_diag_23_hand.json.gz` | `f774009ae74203578d8b1442ee212e5b` | 517 / 4 / 2068 | `p cnf 3736 33736` | 33736 | `efde896da652e88fe206faebe2a10123` | s UNSATISFIABLE | s VERIFIED |
| {3,4} {3,5} {4,5} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r24_diag_34_hand.json.gz` | `eaa6dd79fda5708b70008901296f70f2` | 251 / 2 / 502 | `p cnf 3016 28030` | 28030 | `8aa7ed6b8edb69bd4cce026c32cc6399` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {1,4} = π{1,3}, π = 012435; {1,5} = π{1,3}, π = 012534; {2,4} = π{2,3}, π = 012435; {2,5} = π{2,3}, π = 012534; {3,5} = π{3,4}, π = 012354; {4,5} = π{3,4}, π = 012453.

### #25  `.1111./111.../111.../1..1../1...1./.....1`  (15 cells, |Stab(S)| = 8)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r25_diag_12_hand.json` | `db9992533782c8e08e5f6adfc1866ac2` | 22 / 4 / 88 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,3} {1,4} {2,3} {2,4} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r25_diag_13_hand.json` | `4f4fae29d651b925aeff09c24e62474c` | 22 / 2 / 44 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,5} {2,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(1,5) | `r25_diag_15_hand.json.gz` | `5e2775e5a391439c90d82993a7c243db` | 981 / 4 / 3924 | `p cnf 4062 37435` | 37435 | `b4feddc83a0d94ac68e976a4122f2e96` | s UNSATISFIABLE | s VERIFIED |
| {3,4} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r25_diag_34_hand.json` | `f9b03b558d876dab4c6a3253bdd55b03` | 22 / 4 / 88 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {3,5} {4,5} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(4,4) | T(3,5) | `r25_diag_35_hand.json.gz` | `2319d4edfcae64adb4d8fcc244deeb9c` | 202 / 4 / 808 | `p cnf 3160 29066` | 29066 | `a4ff6126da86f5e63462dd8587cad45a` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {1,4} = π{1,3}, π = 012435; {2,3} = π{1,3}, π = 021345; {2,4} = π{1,3}, π = 021435; {2,5} = π{1,5}, π = 021345; {4,5} = π{3,5}, π = 012435.

### #27  `.111.1/11..1./1.11../1.11../.1..1./1....1`  (17 cells, |Stab(S)| = 4)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} {1,3} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r27_diag_12_hand.json` | `a60c173f3b9be06de1f96fc29b088376` | 24 / 2 / 48 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,4} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(5,5); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(1,4) | `r27_diag_14_hand.json.gz` | `3b6835fd63c9f38739cc6d07b4d6e609` | 181 / 4 / 724 | `p cnf 3520 31283` | 31283 | `8f06b27f8ff16d342ce400360f808eac` | s UNSATISFIABLE | s VERIFIED |
| {1,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(1,5) | `r27_diag_15_hand.json` | `a6c3279b49c1924ff459d40b179a4012` | 24 / 4 / 96 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {2,3} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5); D(3,3) ≥ D(1,1); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(2,3) | `r27_diag_23_hand.json.gz` | `305177957665d2f2163624110666749f` | 154 / 2 / 308 | `p cnf 2679 25936` | 25936 | `37379f411ab0276daec69428093ce13b` | s UNSATISFIABLE | s VERIFIED |
| {2,4} {3,4} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(2,2) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(2,4) | `r27_diag_24_hand.json.gz` | `100195382255c278bc9d7d88cf2a5092` | 789 / 2 / 1578 | `p cnf 4066 35425` | 35425 | `16af99d0904214f62c755f8d1b348ebd` | s UNSATISFIABLE | s VERIFIED |
| {2,5} {3,5} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(2,5) | `r27_diag_25_hand.json.gz` | `71bef053d1d02bf1515c16dc14205e55` | 107 / 2 / 214 | `p cnf 2498 24788` | 24788 | `ffb44df9674f7dd5f3acf31236d45f64` | s UNSATISFIABLE | s VERIFIED |
| {4,5} | D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3) | T(5,4) + 75 grown nodes (App. A) | `r27_diag_grow_54_out.json.gz` | `7d7bc8921b32d7e904b14270a96a1f13` | 2598 / 2 / 5196 | `p cnf 34645 345540` | 345540 | `bae911566c28ce542f0019c87d89ba26` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {1,3} = π{1,2}, π = 013245; {3,4} = π{2,4}, π = 013245; {3,5} = π{2,5}, π = 013245.

### #32  `11..11/1.11../.11.../.1.1../1...1./1....1`  (15 cells, |Stab(S)| = 8)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {0,2} {0,3} | D(0,0) ≥ D(3,3); D(0,0) ≥ D(4,4); D(0,0) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(0,2) | `r32_diag_02_hand.json` | `08d86374d8e793a5ab806a3255147f13` | 22 / 4 / 88 | — | — | — | one verified cut with EMPTY clause (root-only cut) | not needed |
| {0,4} {0,5} | D(0,0) ≥ D(2,2); D(0,0) ≥ D(3,3); D(0,0) ≥ D(5,5); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(0,4) | `r32_diag_04_hand.json` | `1193d180f7929995c10f04a571f5a0e9` | 22 / 4 / 88 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {2,3} | D(2,2) ≥ D(0,0); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5); D(3,3) ≥ D(0,0); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(2,3) | `r32_diag_23_hand.json` | `0117095f18b9c7269c3cafbef17e5792` | 22 / 4 / 88 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {2,4} {2,5} {3,4} {3,5} | D(2,2) ≥ D(0,0); D(2,2) ≥ D(3,3); D(2,2) ≥ D(5,5); D(4,4) ≥ D(0,0); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(2,4) | `r32_diag_24_hand.json.gz` | `0cb384057880e0a55b1274c75b4caba8` | 208 / 2 / 416 | `p cnf 2708 26108` | 26108 | `457bbe51b377116ecda0933e243f81e8` | s UNSATISFIABLE | s VERIFIED |
| {4,5} | D(4,4) ≥ D(0,0); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(5,5) ≥ D(0,0); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3) | T(4,5) | `r32_diag_45_hand.json.gz` | `25d857398b670a23d09263b4060b75ef` | 631 / 4 / 2524 | `p cnf 4050 36109` | 36109 | `fe4b4d5077442963597c6327b42187ee` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {0,3} = π{0,2}, π = 013245; {0,5} = π{0,4}, π = 012354; {2,5} = π{2,4}, π = 012354; {3,4} = π{2,4}, π = 013245; {3,5} = π{2,4}, π = 013254.

### #33  `1111../11..../1..1../1.1.../.....1/....1.`  (12 cells, |Stab(S)| = 8)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {0,1} | none | T(1,0) + 55 grown nodes (App. A) | `r33_diag_grow_10_out.json.gz` | `f949127a608f9d2f7edc153a4ba65879` | 8117 / 1 / 8117 | `p cnf 21719 227292` | 227292 | `73cb94e0c7b3695e06bff8a55cce3ca6` | s UNSATISFIABLE | s VERIFIED |

### #35  `.1111./111.../1.1.../1..1../1...1./.....1`  (14 cells, |Stab(S)| = 4)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r35_diag_12_hand.json` | `ceaea3af7434e9012da4bb5bcb064ee5` | 21 / 2 / 42 | — | — | — | one verified cut with EMPTY clause (root-only cut) | not needed |
| {1,3} {1,4} {2,3} {2,4} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r35_diag_13_hand.json` | `3988f5421c34880a0c0c0a70dddcca9b` | 21 / 1 / 21 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,5} {2,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(1,5) | `r35_diag_15_hand.json.gz` | `070f8bac2f3baedec775738d4114eb14` | 1266 / 2 / 2532 | `p cnf 3864 35210` | 35210 | `68fe089720c61d67d7e9226705ec7f12` | s UNSATISFIABLE | s VERIFIED |
| {3,4} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r35_diag_34_hand.json` | `9b95ac4af06f1fd64501632a4b00cab2` | 21 / 2 / 42 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {3,5} {4,5} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(4,4) | T(3,5) | `r35_diag_35_hand.json.gz` | `c0d72b26beb499bc27fa0281aa1614c5` | 232 / 2 / 464 | `p cnf 3102 28585` | 28585 | `cf04aa764e41d0be528a34f8d4a04045` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {1,4} = π{1,3}, π = 012435; {2,3} = π{1,3}, π = 021345 with u ↔ v; {2,4} = π{1,3}, π = 021435 with u ↔ v; {2,5} = π{1,5}, π = 021345 with u ↔ v; {4,5} = π{3,5}, π = 012435.

### #40  `.1.111/111.../1.1.../1..1../1...1./1....1`  (15 cells, |Stab(S)| = 6)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r40_diag_12_hand.json.gz` | `a6f3c94a63fca27ae86cf0d7f1355457` | 553 / 6 / 3318 | `p cnf 4110 37481` | 37481 | `0ab67f3b4b466096cae72387e7725333` | s UNSATISFIABLE | s VERIFIED |
| {1,3} {1,4} {1,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r40_diag_13_hand.json` | `57b4f7558379edc33e7f2df02df4f0c6` | 22 / 2 / 44 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {2,3} {2,4} {2,5} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5); D(3,3) ≥ D(1,1); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(2,3) | `r40_diag_23_hand.json.gz` | `8691862539d81cf7e70bf0c3b7cd00fd` | 876 / 2 / 1752 | `p cnf 3948 35070` | 35070 | `52979ae22729046e96bb03c4e3ac7df0` | s UNSATISFIABLE | s VERIFIED |
| {3,4} {3,5} {4,5} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r40_diag_34_hand.json.gz` | `1dfd709e3c88e5e42a5726e17d953c31` | 319 / 1 / 319 | `p cnf 2979 27868` | 27868 | `e30687d75b67145e6ba2cae9549641eb` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {1,4} = π{1,3}, π = 012435; {1,5} = π{1,3}, π = 012534; {2,4} = π{2,3}, π = 012435; {2,5} = π{2,3}, π = 012534; {3,5} = π{3,4}, π = 012354; {4,5} = π{3,4}, π = 012453.

### #46  `.11111/111.../111.../1..1../1...1./1....1`  (17 cells, |Stab(S)| = 24)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r46_diag_12_hand.json.gz` | `5fc320d5e67029e521a9aa49bf11c746` | 423 / 12 / 5076 | `p cnf 4632 41880` | 41880 | `530629e688fe0ef89cc04643270ba900` | s UNSATISFIABLE | s VERIFIED |
| {1,3} {1,4} {1,5} {2,3} {2,4} {2,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r46_diag_13_hand.json.gz` | `6fbe47e132693603123f76d55a4be8fa` | 945 / 4 / 3780 | `p cnf 4388 39427` | 39427 | `79cac547082b21283cbcd13270ce4dbf` | s UNSATISFIABLE | s VERIFIED |
| {3,4} {3,5} {4,5} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r46_diag_34_hand.json.gz` | `5cfce883e7a9d5f66f6b512b3daf6c8b` | 211 / 4 / 844 | `p cnf 3482 31154` | 31154 | `971e6dc2c09137a71d75bf9e0f4fb188` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {1,4} = π{1,3}, π = 012435; {1,5} = π{1,3}, π = 012534; {2,3} = π{1,3}, π = 021345; {2,4} = π{1,3}, π = 021435; {2,5} = π{1,3}, π = 021534; {3,5} = π{3,4}, π = 012354; {4,5} = π{3,4}, π = 012453.

### #47  `.11111/11..1./1.11../1.11../11..1./1....1`  (19 cells, |Stab(S)| = 16)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} {1,3} {2,4} {3,4} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r47_diag_12_hand.json.gz` | `4158ca17c3abef8af562f1b2d8b68d94` | 822 / 2 / 1644 | `p cnf 4460 37977` | 37977 | `573e53ea8703c6f7186839da593b904e` | s UNSATISFIABLE | s VERIFIED |
| {1,4} {2,3} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(5,5); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(1,4) | `r47_diag_14_hand.json.gz` | `d8707b3f18100990d8e8480104f1be6a` | 195 / 4 / 780 | `p cnf 3374 30560` | 30560 | `280f9ce8502468017cfb0cc7a2dda240` | s UNSATISFIABLE | s VERIFIED |
| {1,5} {2,5} {3,5} {4,5} | D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4); D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4) | T(5,1) + 80 grown nodes (App. A) | `r47_diag_grow_51_out.json.gz` | `557339fc08d1d373b889d4aa076dd35f` | 18717 / 1 / 18717 | `p cnf 43671 423770` | 423770 | `e2628aef33c57da8ff8364111aee89a6` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {1,3} = π{1,2}, π = 013245; {2,4} = π{1,2}, π = 024135; {3,4} = π{1,2}, π = 034125; {2,3} = π{1,4}, π = 021435; {2,5} = π{5,1}, π = 021435; {3,5} = π{5,1}, π = 031425; {4,5} = π{5,1}, π = 042315.

### #48  `.1111./11..1./1.11../1..1../1...1./.....1`  (15 cells, |Stab(S)| = 4)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} {3,4} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r48_diag_12_hand.json` | `78102adb06da21c641233e44ff6f41eb` | 22 / 1 / 22 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,3} {2,4} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r48_diag_13_hand.json` | `1c68f4bfd6e3a2fc53f4db71272c5411` | 22 / 1 / 22 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,4} {2,3} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(5,5); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(1,4) | `r48_diag_14_hand.json` | `c9fbd5eb89e1c40f15eeaaa0fd5f5f73` | 22 / 1 / 22 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,5} {2,5} {3,5} {4,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(1,5) | `r48_diag_15_hand.json.gz` | `dc513a8581824f26026c8fce8d048603` | 307 / 1 / 307 | `p cnf 2958 27730` | 27730 | `f33530417edc9189424cafeb3e0ce782` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {3,4} = π{1,2}, π = 034125 with u ↔ v; {2,4} = π{1,3}, π = 021435; {2,3} = π{1,4}, π = 021435; {2,5} = π{1,5}, π = 021435; {3,5} = π{1,5}, π = 034125 with u ↔ v; {4,5} = π{1,5}, π = 043215 with u ↔ v.

### #49  `.111.1/11..1./1.11../1..1../1...1./1....1`  (16 cells, |Stab(S)| = 1)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r49_diag_12_hand.json` | `7e7b750d08b6f24b4e07d4409b6fce0e` | 23 / 1 / 23 | — | — | — | one verified cut with EMPTY clause (root-only cut) | not needed |
| {1,3} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r49_diag_13_hand.json` | `edbf2074a862c46cc30e33fc4f7711d0` | 23 / 1 / 23 | — | — | — | one verified cut with EMPTY clause (root-only cut) | not needed |
| {1,4} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(5,5); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(1,4) | `r49_diag_14_hand.json.gz` | `d50406a813c38e0e56e96215a6eeef6a` | 337 / 1 / 337 | `p cnf 3115 28846` | 28846 | `67bff2f9a4cfab3fd9d356695e145834` | s UNSATISFIABLE | s VERIFIED |
| {1,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(1,5) | `r49_diag_15_hand.json` | `3954ea2164296fb789105e73a714c7b7` | 23 / 1 / 23 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {2,3} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5); D(3,3) ≥ D(1,1); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(2,3) | `r49_diag_23_hand.json.gz` | `270d67a90d50e8e7f30efa33d1e97fe7` | 330 / 1 / 330 | `p cnf 2999 28143` | 28143 | `3740f0be00f7db25baef8c84fb919cd2` | s UNSATISFIABLE | s VERIFIED |
| {2,4} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(2,2) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(2,4) | `r49_diag_24_hand.json.gz` | `dac2f1fea1a53f072afbbb2bce78826a` | 1338 / 1 / 1338 | `p cnf 3855 34287` | 34287 | `16533c038ccd86dfac83573c95c07c9c` | s UNSATISFIABLE | s VERIFIED |
| {2,5} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(2,5) | `r49_diag_25_hand.json.gz` | `34efbc7753576f11ecd9fa692317edd2` | 275 / 1 / 275 | `p cnf 2919 27608` | 27608 | `5b5f37d318200dea1cb493d115c41faf` | s UNSATISFIABLE | s VERIFIED |
| {3,4} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r49_diag_34_hand.json.gz` | `f726443e5fdb84d95ff9c2a581ed5f99` | 1352 / 1 / 1352 | `p cnf 3853 34289` | 34289 | `d2d90fca69145a8f30f9fba8d50515ce` | s UNSATISFIABLE | s VERIFIED |
| {3,5} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(4,4) | T(3,5) | `r49_diag_35_hand.json.gz` | `f3a228eb0b449cbcd4e8e6ebd2b3974a` | 281 / 1 / 281 | `p cnf 2958 27848` | 27848 | `344d279aaae0150e4c7bdfad7d17c3b1` | s UNSATISFIABLE | s VERIFIED |
| {4,5} | D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3) | T(4,5) | `r49_diag_45_hand.json.gz` | `6bfe4da3cd0552d615035f563f166dbd` | 316 / 1 / 316 | `p cnf 3104 28759` | 28759 | `53aa34a72d95c1e718e60d4d20c0b54b` | s UNSATISFIABLE | s VERIFIED |

### #50  `.11111/11.1../1.1.1./.1.1../1...1./1....1`  (17 cells, |Stab(S)| = 1)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r50_diag_12_hand.json` | `d58176431add8395a512e93b1fecb8b0` | 24 / 1 / 24 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,3} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r50_diag_13_hand.json.gz` | `f6b3496b12eecab6b483acd64d9f8e71` | 317 / 1 / 317 | `p cnf 3117 28814` | 28814 | `ddbfeccdff3249c7200c3320b0cf3479` | s UNSATISFIABLE | s VERIFIED |
| {1,4} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(5,5); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(1,4) | `r50_diag_14_hand.json` | `be4be54057958e1817fec0e6a1ac4193` | 24 / 1 / 24 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(1,5) | `r50_diag_15_hand.json` | `1d8a41a696f09afee401f9fa8b1f7f83` | 24 / 1 / 24 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {2,3} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5); D(3,3) ≥ D(1,1); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(2,3) | `r50_diag_23_hand.json.gz` | `2c0807b409300a67f5b55e62bf463497` | 1274 / 1 / 1274 | `p cnf 4000 35069` | 35069 | `82b1acf21e789aded55a9f730219e5cb` | s UNSATISFIABLE | s VERIFIED |
| {2,4} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(2,2) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(2,4) | `r50_diag_24_hand.json.gz` | `1d0798f53968fff0aaeca225da9a5c7d` | 416 / 1 / 416 | `p cnf 3223 29549` | 29549 | `de714d059d474df839f6b52716c79e74` | s UNSATISFIABLE | s VERIFIED |
| {2,5} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(2,5) | `r50_diag_25_hand.json.gz` | `a35d3f42c2eaab69f0d65cd17d840946` | 177 / 1 / 177 | `p cnf 2795 26742` | 26742 | `c4f8de5814972bf5854be8d10e53ea13` | s UNSATISFIABLE | s VERIFIED |
| {3,4} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r50_diag_34_hand.json.gz` | `034ad61cac4d8b95521ae09878e9a4fd` | 1249 / 1 / 1249 | `p cnf 4003 35062` | 35062 | `eb876d966ee0178f5b65d433522bab14` | s UNSATISFIABLE | s VERIFIED |
| {3,5} | D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(4,4); D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4) | T(5,3) + 83 grown nodes (App. A) | `r50_diag_grow_53_out.json.gz` | `d70502cdb2a4d13dde9ee73ba01291c2` | 9500 / 1 / 9500 | `p cnf 39984 397477` | 397477 | `dec7440139716a4cd049c84fe9daaebf` | s UNSATISFIABLE | s VERIFIED |
| {4,5} | D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3) | T(4,5) | `r50_diag_45_hand.json.gz` | `16b57e874b3e2abe9541ae8508e322e6` | 180 / 1 / 180 | `p cnf 2780 26655` | 26655 | `ba2b0a020db7a3ab6be73b61917b194f` | s UNSATISFIABLE | s VERIFIED |

### #51  `.11111/111.../1.1.../1..1../1...1./1....1`  (16 cells, |Stab(S)| = 12)

Cover: scheme **sum** (§2b), regions = orbits of unordered pairs of colours ≠ 0 under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(0,3) + D(3,0) ≥ D(0,1) + D(1,0); D(0,4) + D(4,0) ≥ D(0,1) + D(1,0); D(0,5) + D(5,0) ≥ D(0,1) + D(1,0); D(0,3) + D(3,0) ≥ D(0,2) + D(2,0); D(0,4) + D(4,0) ≥ D(0,2) + D(2,0); D(0,5) + D(5,0) ≥ D(0,2) + D(2,0) | T(1,2) | `r51_sum_12_hand.json.gz` | `0dd1865db279456493639901b1316685` | 718 / 6 / 4308 | `p cnf 4284 39490` | 39490 | `22bfe4bfcd794fffda4f414f3f7cc252` | s UNSATISFIABLE | s VERIFIED |
| {1,3} {1,4} {1,5} {2,3} {2,4} {2,5} | D(0,2) + D(2,0) ≥ D(0,3) + D(3,0); D(0,4) + D(4,0) ≥ D(0,3) + D(3,0); D(0,5) + D(5,0) ≥ D(0,3) + D(3,0); D(0,2) + D(2,0) ≥ D(0,1) + D(1,0); D(0,4) + D(4,0) ≥ D(0,1) + D(1,0); D(0,5) + D(5,0) ≥ D(0,1) + D(1,0) | T(3,1) | `r51_sum_31_hand.json.gz` | `c1db90aa563e94b62290caf11c889c60` | 1359 / 2 / 2718 | `p cnf 4268 37937` | 37937 | `25e22daea941e5068ceaa6e1e8e3f813` | s UNSATISFIABLE | s VERIFIED |
| {3,4} {3,5} {4,5} | D(0,1) + D(1,0) ≥ D(0,3) + D(3,0); D(0,2) + D(2,0) ≥ D(0,3) + D(3,0); D(0,5) + D(5,0) ≥ D(0,3) + D(3,0); D(0,1) + D(1,0) ≥ D(0,4) + D(4,0); D(0,2) + D(2,0) ≥ D(0,4) + D(4,0); D(0,5) + D(5,0) ≥ D(0,4) + D(4,0) | T(3,4) | `r51_sum_34_hand.json.gz` | `5a7e42d791b071961d884cfc4793b921` | 178 / 2 / 356 | `p cnf 3054 28308` | 28308 | `a6fe0c03b47bdbdff64abff772298f06` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {1,4} = π{3,1}, π = 012435; {1,5} = π{3,1}, π = 012534; {2,3} = π{3,1}, π = 021345 with u ↔ v; {2,4} = π{3,1}, π = 021435 with u ↔ v; {2,5} = π{3,1}, π = 021534 with u ↔ v; {3,5} = π{3,4}, π = 012354; {4,5} = π{3,4}, π = 012453.

### #52  `.11111/111.../111.../1..11./1...1./1....1`  (18 cells, |Stab(S)| = 4)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r52_diag_12_hand.json.gz` | `ff0c48f390e975163a0662a14c3daff4` | 189 / 2 / 378 | `p cnf 3186 29235` | 29235 | `50076f76e76c84b9e9d6c10c6a7c3241` | s UNSATISFIABLE | s VERIFIED |
| {1,3} {1,4} {2,3} {2,4} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r52_diag_13_hand.json.gz` | `c4652a46cefcecb38458e46c8a7c0ff8` | 1360 / 1 / 1360 | `p cnf 4277 36793` | 36793 | `6e755a5b81ea3562bfd268a16ee66304` | s UNSATISFIABLE | s VERIFIED |
| {1,5} {2,5} | D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4); D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4) | T(5,1) + 91 grown nodes (App. A) | `r52_diag_grow_51_out.json.gz` | `4f15f1cda61111d814d467baa0c731b9` | 14719 / 1 / 14719 | `p cnf 50626 479852` | 479852 | `24ed4cdb28b2a43fb5c4284744e66c20` | s UNSATISFIABLE | s VERIFIED |
| {3,4} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r52_diag_34_hand.json.gz` | `302a20f6725991d93acf7cdab6eca1ad` | 250 / 2 / 500 | `p cnf 3388 30557` | 30557 | `b860f4f0b713b5d799f0ae893cbf2192` | s UNSATISFIABLE | s VERIFIED |
| {3,5} {4,5} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(4,4) | T(3,5) | `r52_diag_35_hand.json.gz` | `ac3d0f4623e81e08d33658397a557a62` | 154 / 2 / 308 | `p cnf 3240 29481` | 29481 | `166cf73515974a8d9e139daa8c1996a1` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {1,4} = π{1,3}, π = 012435 with u ↔ v; {2,3} = π{1,3}, π = 021345; {2,4} = π{1,3}, π = 021435 with u ↔ v; {2,5} = π{5,1}, π = 021345; {4,5} = π{3,5}, π = 012435 with u ↔ v.

### #53  `.11111/11..1./1.11../1..1../1...1./1....1`  (17 cells, |Stab(S)| = 4)

Cover: scheme **sum** (§2b), regions = orbits of unordered pairs of colours ≠ 0 under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} {3,4} | D(0,3) + D(3,0) ≥ D(0,1) + D(1,0); D(0,4) + D(4,0) ≥ D(0,1) + D(1,0); D(0,5) + D(5,0) ≥ D(0,1) + D(1,0); D(0,3) + D(3,0) ≥ D(0,2) + D(2,0); D(0,4) + D(4,0) ≥ D(0,2) + D(2,0); D(0,5) + D(5,0) ≥ D(0,2) + D(2,0) | T(1,2) | `r53_sum_12_hand.json.gz` | `23627fee07c4460e1d92c94d36c788fb` | 1403 / 1 / 1403 | `p cnf 4154 36122` | 36122 | `18434c27914ace8d2e7e1af27273f35d` | s UNSATISFIABLE | s VERIFIED |
| {1,3} {2,4} | D(0,2) + D(2,0) ≥ D(0,1) + D(1,0); D(0,4) + D(4,0) ≥ D(0,1) + D(1,0); D(0,5) + D(5,0) ≥ D(0,1) + D(1,0); D(0,2) + D(2,0) ≥ D(0,3) + D(3,0); D(0,4) + D(4,0) ≥ D(0,3) + D(3,0); D(0,5) + D(5,0) ≥ D(0,3) + D(3,0) | T(1,3) | `r53_sum_13_hand.json.gz` | `8493c1c9b3dd94319f199c0e597dfb0a` | 1389 / 1 / 1389 | `p cnf 4116 35880` | 35880 | `776b5a5371a431eefb22869f16ed49eb` | s UNSATISFIABLE | s VERIFIED |
| {1,4} {2,3} | D(0,2) + D(2,0) ≥ D(0,1) + D(1,0); D(0,3) + D(3,0) ≥ D(0,1) + D(1,0); D(0,5) + D(5,0) ≥ D(0,1) + D(1,0); D(0,2) + D(2,0) ≥ D(0,4) + D(4,0); D(0,3) + D(3,0) ≥ D(0,4) + D(4,0); D(0,5) + D(5,0) ≥ D(0,4) + D(4,0) | T(1,4) | `r53_sum_14_hand.json.gz` | `db623d97080b10264d78bfde87e25169` | 448 / 1 / 448 | `p cnf 3430 30823` | 30823 | `f65e1f7be21bb03af43fc8c5a56da6f0` | s UNSATISFIABLE | s VERIFIED |
| {1,5} {2,5} {3,5} {4,5} | D(0,2) + D(2,0) ≥ D(0,1) + D(1,0); D(0,3) + D(3,0) ≥ D(0,1) + D(1,0); D(0,4) + D(4,0) ≥ D(0,1) + D(1,0); D(0,2) + D(2,0) ≥ D(0,5) + D(5,0); D(0,3) + D(3,0) ≥ D(0,5) + D(5,0); D(0,4) + D(4,0) ≥ D(0,5) + D(5,0) | T(1,5) | `r53_sum_15_hand.json.gz` | `27512cb12fdd9161ea5ff449e2256657` | 333 / 1 / 333 | `p cnf 3311 29994` | 29994 | `51f215a0ff3864354c05730097f5562d` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {3,4} = π{1,2}, π = 034125 with u ↔ v; {2,4} = π{1,3}, π = 021435; {2,3} = π{1,4}, π = 021435; {2,5} = π{1,5}, π = 021435; {3,5} = π{1,5}, π = 034125 with u ↔ v; {4,5} = π{1,5}, π = 043215 with u ↔ v.

## 4b. The 21 supports that L-QH killed by nested lemmas (QPROOF §9.2), re-certified with the coupled engine

L-QH indices: 0, 5, 6, 8, 11, 14, 21, 26, 28, 29, 30, 31, 34, 36, 37, 38, 39, 41, 42, 43, 44 (all have five diagonal cells). Their N2 certificates are "certified, encoder unrefereed". The same method as in §4 was run on them: diag cover, hand tree T(d,c2) for every region (cap 240 s per orientation), then one growth run (one orientation, cap 1,100 s) for each region where the hand tree is feasible. **Re-certified here (20 of 21): 0, 5, 6, 11, 14, 21, 26, 28, 29, 30, 31, 34, 36, 37, 38, 39, 41, 42, 43, 44.** Not re-certified: 8 (for these the class (a) count still rests on L-QH's N2 certificates; for #8 the regions other than {4,5} are certified by hand trees and the growth runs on {4,5} reached the cap undecided). The certification standard is that of §3 (same verifier). The word-level runs of §5 were NOT repeated for this group.

### #0  `1..1../.11.../..11../11..../....1./.....1`  (10 cells, |Stab(S)| = 4)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {0,1} {0,2} | D(0,0) ≥ D(2,2); D(0,0) ≥ D(4,4); D(0,0) ≥ D(5,5); D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5) | T(0,1) | `r0_diag_01_hand.json` | `12b6f165b4bb5e5ed3038e1fdb92f693` | 17 / 2 / 34 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {0,4} {0,5} | D(0,0) ≥ D(1,1); D(0,0) ≥ D(2,2); D(0,0) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(0,4) | `r0_diag_04_hand.json` | `4c993a5c56af56a8a3e0409975e18531` | 17 / 2 / 34 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,2} | D(1,1) ≥ D(0,0); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(0,0); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r0_diag_12_hand.json` | `90ac5076aea42fa9dbca985109d55d53` | 17 / 2 / 34 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,4} {1,5} {2,4} {2,5} | D(1,1) ≥ D(0,0); D(1,1) ≥ D(2,2); D(1,1) ≥ D(5,5); D(4,4) ≥ D(0,0); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(1,4) | `r0_diag_14_hand.json` | `22ee3292a7a85a6abe5c98050d451283` | 17 / 1 / 17 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {4,5} | D(4,4) ≥ D(0,0); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(5,5) ≥ D(0,0); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2) | T(4,5) | `r0_diag_45_hand.json.gz` | `657611a31247283de0f72a703dd59386` | 219 / 2 / 438 | `p cnf 2086 22392` | 22392 | `cd38d7534dd37f5b00617725212c60a1` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {0,2} = π{0,1}, π = 021345 with u ↔ v; {0,5} = π{0,4}, π = 012354; {1,5} = π{1,4}, π = 012354; {2,4} = π{1,4}, π = 021345 with u ↔ v; {2,5} = π{1,4}, π = 021354 with u ↔ v.

### #5  `.1.11./.11.../1.1.../1..1../1...1./.....1`  (12 cells, |Stab(S)| = 4)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r5_diag_12_hand.json` | `57342a0338948d863c8a339fb6ed8ecd` | 19 / 2 / 38 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,3} {1,4} {2,3} {2,4} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r5_diag_13_hand.json` | `23a62addebab501b2020e0e011b38bd0` | 19 / 1 / 19 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,5} {2,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(1,5) | `r5_diag_15_hand.json.gz` | `240bb295fb3b0cd4bdb9c9c001a45eb2` | 822 / 2 / 1644 | `p cnf 3214 30464` | 30464 | `1f6607caee3e0b93bdbae2ef4697cf49` | s UNSATISFIABLE | s VERIFIED |
| {3,4} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r5_diag_34_hand.json` | `b1a290e8a70190aa314316afa46b0810` | 19 / 2 / 38 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {3,5} {4,5} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(4,4) | T(3,5) | `r5_diag_35_hand.json.gz` | `cd081bddd0f391181c4dc91e146024cf` | 187 / 2 / 374 | `p cnf 2352 24044` | 24044 | `36dd4e3b7574eb4a95018aca70c88fcf` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {1,4} = π{1,3}, π = 012435; {2,3} = π{1,3}, π = 021345 with u ↔ v; {2,4} = π{1,3}, π = 021435 with u ↔ v; {2,5} = π{1,5}, π = 021345 with u ↔ v; {4,5} = π{3,5}, π = 012435.

### #6  `.111../11..../.11.../1..1../....1./.....1`  (11 cells, |Stab(S)| = 2)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r6_diag_12_hand.json` | `cadd0c36e561a1d0934d0b92b026c2f3` | 18 / 2 / 36 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,3} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r6_diag_13_hand.json` | `dacece141578ff319dcb5fe998c22452` | 18 / 2 / 36 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,4} {1,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(5,5); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(1,4) | `r6_diag_14_hand.json` | `7b7b076d02c6fcb1d72ae74a43f79a21` | 18 / 1 / 18 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {2,3} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5); D(3,3) ≥ D(1,1); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(2,3) | `r6_diag_23_hand.json` | `80385bfc55413953a9ebedee9db3112b` | 18 / 2 / 36 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {2,4} {2,5} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(2,2) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(2,4) | `r6_diag_24_hand.json` | `040a4582fba8971fbf4ee456732a40f1` | 18 / 1 / 18 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {3,4} {3,5} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r6_diag_34_hand.json` | `25e843460723ad9dce12988b191af3f3` | 18 / 1 / 18 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {4,5} | D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3) | T(4,5) | `r6_diag_45_hand.json.gz` | `a8df97e3cb6b1e3e1852ade05ea0393c` | 457 / 1 / 457 | `p cnf 2363 24070` | 24070 | `a21d454ccb829203d8931751f401e1da` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {1,5} = π{1,4}, π = 012354; {2,5} = π{2,4}, π = 012354; {3,5} = π{3,4}, π = 012354.

### #11  `111.../111.../11.1../...11./..1.1./.....1`  (14 cells, |Stab(S)| = 4)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {0,1} | D(0,0) ≥ D(3,3); D(0,0) ≥ D(4,4); D(0,0) ≥ D(5,5); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5) | T(0,1) | `r11_diag_01_hand.json` | `3cbe930435ab99365a3ed49b32d2a87f` | 21 / 2 / 42 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {0,3} {0,4} {1,3} {1,4} | D(0,0) ≥ D(1,1); D(0,0) ≥ D(4,4); D(0,0) ≥ D(5,5); D(3,3) ≥ D(1,1); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(0,3) | `r11_diag_03_hand.json` | `a3cae5dc9c892eb297442ca53501ee22` | 21 / 1 / 21 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {0,5} {1,5} | D(5,5) ≥ D(1,1); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4); D(0,0) ≥ D(1,1); D(0,0) ≥ D(3,3); D(0,0) ≥ D(4,4) | T(5,0) + 71 grown nodes (App. A) | `r11_diag_grow_50_out.json.gz` | `1d4358c74f21e600f93e31576b9b7b79` | 2339 / 1 / 2339 | `p cnf 27603 294238` | 294238 | `178e938a985abfe802e91b6e88adb065` | s UNSATISFIABLE | s VERIFIED |
| {3,4} | D(3,3) ≥ D(0,0); D(3,3) ≥ D(1,1); D(3,3) ≥ D(5,5); D(4,4) ≥ D(0,0); D(4,4) ≥ D(1,1); D(4,4) ≥ D(5,5) | T(3,4) | `r11_diag_34_hand.json` | `4faba6145fbb674f01f237b65b7eee6e` | 21 / 2 / 42 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {3,5} {4,5} | D(3,3) ≥ D(0,0); D(3,3) ≥ D(1,1); D(3,3) ≥ D(4,4); D(5,5) ≥ D(0,0); D(5,5) ≥ D(1,1); D(5,5) ≥ D(4,4) | T(3,5) | `r11_diag_35_hand.json.gz` | `ec6706aed63ec9f20a12d525e233d4dd` | 239 / 2 / 478 | `p cnf 2960 27903` | 27903 | `24cee0b887d49b0c21542259fa8a0424` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {0,4} = π{0,3}, π = 012435 with u ↔ v; {1,3} = π{0,3}, π = 102345; {1,4} = π{0,3}, π = 102435 with u ↔ v; {1,5} = π{5,0}, π = 102345; {4,5} = π{3,5}, π = 012435 with u ↔ v.

### #14  `1..11./.111../.111../111.../1...1./.....1`  (15 cells, |Stab(S)| = 4)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {0,1} {0,2} | D(0,0) ≥ D(2,2); D(0,0) ≥ D(4,4); D(0,0) ≥ D(5,5); D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5) | T(0,1) | `r14_diag_01_hand.json` | `ef3b5ca7b6434cf0859bc1ea4d377e19` | 22 / 2 / 44 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {0,4} | D(0,0) ≥ D(1,1); D(0,0) ≥ D(2,2); D(0,0) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(0,4) | `r14_diag_04_hand.json` | `b0de3eed2486319b9c89f43eb2a52d91` | 22 / 4 / 88 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {0,5} | D(0,0) ≥ D(1,1); D(0,0) ≥ D(2,2); D(0,0) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(4,4) | T(0,5) | `r14_diag_05_hand.json` | `cafaf776642e041281042c1cb6b5126c` | 22 / 4 / 88 | — | — | — | one verified cut with EMPTY clause (root-only cut) | not needed |
| {1,2} | D(1,1) ≥ D(0,0); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(0,0); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r14_diag_12_hand.json` | `bcbafbd9630dc2258fb67144ced1c353` | 22 / 2 / 44 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,4} {2,4} | D(1,1) ≥ D(0,0); D(1,1) ≥ D(2,2); D(1,1) ≥ D(5,5); D(4,4) ≥ D(0,0); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(1,4) | `r14_diag_14_hand.json` | `afa5ebbb88f09410120160f3e0a64af2` | 22 / 2 / 44 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,5} {2,5} | D(1,1) ≥ D(0,0); D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(5,5) ≥ D(0,0); D(5,5) ≥ D(2,2); D(5,5) ≥ D(4,4) | T(1,5) | `r14_diag_15_hand.json.gz` | `8b09651b424f6a404e977ef5f0268f03` | 317 / 2 / 634 | `p cnf 2698 26207` | 26207 | `139c78ac032a5e359e811a68251523f7` | s UNSATISFIABLE | s VERIFIED |
| {4,5} | D(5,5) ≥ D(0,0); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(4,4) ≥ D(0,0); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2) | T(5,4) + 77 grown nodes (App. A) | `r14_diag_grow_54_out.json.gz` | `17c792dcf543c7e732f474abb4743acb` | 2896 / 2 / 5792 | `p cnf 34248 345105` | 345105 | `0d13a3c813a8b73b75654539c906b809` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {0,2} = π{0,1}, π = 021345; {2,4} = π{1,4}, π = 021345; {2,5} = π{1,5}, π = 021345.

### #21  `.1.11./111.../1.1.../1..1../1...1./.....1`  (13 cells, |Stab(S)| = 2)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r21_diag_12_hand.json` | `df18138bf5cc719ef0fa72d3c7f247a1` | 20 / 2 / 40 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,3} {1,4} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r21_diag_13_hand.json` | `58bc3d16c250d4bb328cb5751852c817` | 20 / 1 / 20 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(1,5) | `r21_diag_15_hand.json` | `9bc2065675e3511fd93ea7f5924579fc` | 20 / 2 / 40 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {2,3} {2,4} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5); D(3,3) ≥ D(1,1); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(2,3) | `r21_diag_23_hand.json` | `ed4cbad93134b66e88cafd04aa306dae` | 20 / 1 / 20 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {2,5} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(2,5) | `r21_diag_25_hand.json.gz` | `08adca79baa040e4c3651b8a90368527` | 701 / 2 / 1402 | `p cnf 3454 31644` | 31644 | `09cab3eef850805f81aec1d4a3ebceca` | s UNSATISFIABLE | s VERIFIED |
| {3,4} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r21_diag_34_hand.json` | `609d4ff550caf207de3f9c7ea00a0ab9` | 20 / 1 / 20 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {3,5} {4,5} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(4,4) | T(3,5) | `r21_diag_35_hand.json.gz` | `8bc8a37ba6ea6d0a4651b5a95bc31a7a` | 292 / 1 / 292 | `p cnf 2582 25339` | 25339 | `2ce4c1814c388c27d78d42119f4b9d13` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {1,4} = π{1,3}, π = 012435; {2,4} = π{2,3}, π = 012435; {4,5} = π{3,5}, π = 012435.

### #26  `.111.1/111.../111.../...11./1...1./1....1`  (16 cells, |Stab(S)| = 4)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r26_diag_12_hand.json.gz` | `2ca36706eee5dd77effdcbba15349cdf` | 165 / 2 / 330 | `p cnf 2764 26707` | 26707 | `b1f80d28085a58cbdc30761551e659ba` | s UNSATISFIABLE | s VERIFIED |
| {1,3} {1,4} {2,3} {2,4} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r26_diag_13_hand.json.gz` | `16a07f7f4d62e86e7fe8411445aedb7a` | 1055 / 1 / 1055 | `p cnf 3808 33722` | 33722 | `7f688b5cef7627995996b9a8128a0f84` | s UNSATISFIABLE | s VERIFIED |
| {1,5} {2,5} | D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4); D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4) | T(5,1) + 81 grown nodes (App. A) | `r26_diag_grow_51_out.json` | `8d5f438a0014ce818978465207a67927` | 1316 / 2 / 2632 | `p cnf 31654 337241` | 337241 | `8f691939b83022e5da1434ad37a3bc0f` | s UNSATISFIABLE | s VERIFIED |
| {3,4} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r26_diag_34_hand.json.gz` | `75ec2e96309779189419ffcb8d775e29` | 296 / 2 / 592 | `p cnf 3396 30748` | 30748 | `763167a66f146149522a4d78e65c30e3` | s UNSATISFIABLE | s VERIFIED |
| {3,5} {4,5} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(4,4) | T(3,5) | `r26_diag_35_hand.json.gz` | `824fd819e746948ff760d9a3cd8f5491` | 223 / 2 / 446 | `p cnf 3114 28915` | 28915 | `95f8fadf9bc246a0ef794098e3db6314` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {1,4} = π{1,3}, π = 012435 with u ↔ v; {2,3} = π{1,3}, π = 021345; {2,4} = π{1,3}, π = 021435 with u ↔ v; {2,5} = π{5,1}, π = 021345; {4,5} = π{3,5}, π = 012435 with u ↔ v.

### #28  `..1111/111.../.11.../1..1../1...1./1....1`  (15 cells, |Stab(S)| = 12)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r28_diag_12_hand.json.gz` | `04c878bab710d8a32fdf746a769ba159` | 514 / 6 / 3084 | `p cnf 4116 37296` | 37296 | `962f694033ddcfab04fdbe1e7f6b933b` | s UNSATISFIABLE | s VERIFIED |
| {1,3} {1,4} {1,5} {2,3} {2,4} {2,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r28_diag_13_hand.json.gz` | `0d58fd54ccf6d4369d068a910ddc80a3` | 860 / 2 / 1720 | `p cnf 3818 34263` | 34263 | `9f26a605a7ef9010f8f50b30c6e4d186` | s UNSATISFIABLE | s VERIFIED |
| {3,4} {3,5} {4,5} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r28_diag_34_hand.json.gz` | `12029de56d6886b61bfec74832cefb39` | 147 / 2 / 294 | `p cnf 2452 24651` | 24651 | `201347bf22a97f737f16059da0ec8c82` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {1,4} = π{1,3}, π = 012435; {1,5} = π{1,3}, π = 012534; {2,3} = π{1,3}, π = 021345 with u ↔ v; {2,4} = π{1,3}, π = 021435 with u ↔ v; {2,5} = π{1,3}, π = 021534 with u ↔ v; {3,5} = π{3,4}, π = 012354; {4,5} = π{3,4}, π = 012453.

### #29  `.11.11/111.../111.../1..11./...11./1....1`  (17 cells, |Stab(S)| = 4)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r29_diag_12_hand.json.gz` | `f39ea9ce920c80edf624b33c8f41d823` | 174 / 2 / 348 | `p cnf 2730 26489` | 26489 | `b4a0acc39de2b678ed65ca052f0dac65` | s UNSATISFIABLE | s VERIFIED |
| {1,3} {1,4} {2,3} {2,4} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r29_diag_13_hand.json.gz` | `ffb1f48090f22514f599e265ebf979ca` | 957 / 1 / 957 | `p cnf 3911 34218` | 34218 | `d2dacd90581f24b93b4077a317b03193` | s UNSATISFIABLE | s VERIFIED |
| {1,5} {2,5} | D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4); D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4) | T(5,1) + 76 grown nodes (App. A) | `r29_diag_grow_51_out.json.gz` | `99c6cb15d384c787f37c468d34d06a9b` | 3110 / 1 / 3110 | `p cnf 29602 317133` | 317133 | `352d8b38cec8130cce997bb06c109896` | s UNSATISFIABLE | s VERIFIED |
| {3,4} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r29_diag_34_hand.json.gz` | `805387f892dc159a5002d84152852613` | 221 / 2 / 442 | `p cnf 3476 31057` | 31057 | `da156aa3780dab9dde371e054f78040d` | s UNSATISFIABLE | s VERIFIED |
| {3,5} {4,5} | D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(4,4); D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4) | T(5,3) + 74 grown nodes (App. A) | `r29_diag_grow_53_out.json.gz` | `cd606dcd663b97582afa68da3949d070` | 14807 / 1 / 14807 | `p cnf 37282 371578` | 371578 | `6ead278f8f7b18abe1783608a5900461` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {1,4} = π{1,3}, π = 012435 with u ↔ v; {2,3} = π{1,3}, π = 021345; {2,4} = π{1,3}, π = 021435 with u ↔ v; {2,5} = π{5,1}, π = 021345; {4,5} = π{5,3}, π = 012435 with u ↔ v.

### #30  `.111../111.../1.1.../...11./1...1./.....1`  (13 cells, |Stab(S)| = 2)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r30_diag_12_hand.json` | `ebc05a4121d27108d1b0382dc88b52fa` | 20 / 1 / 20 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,3} {2,4} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r30_diag_13_hand.json` | `adda1b0741bd382de4918187462cf26a` | 20 / 1 / 20 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,4} {2,3} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(5,5); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(1,4) | `r30_diag_14_hand.json` | `ab1dca8fab88cf45aab0c28b5bfc3cd2` | 20 / 1 / 20 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,5} {2,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(1,5) | `r30_diag_15_hand.json.gz` | `ce52c1c1e5bd6ff4fd3258181a4c281e` | 221 / 1 / 221 | `p cnf 2323 23882` | 23882 | `33f1fbe1349ae8df0cbcd08343356b6f` | s UNSATISFIABLE | s VERIFIED |
| {3,4} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r30_diag_34_hand.json` | `9ee8be47741d3444a2b882253c01fbed` | 20 / 1 / 20 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {3,5} {4,5} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(4,4) | T(3,5) | `r30_diag_35_hand.json.gz` | `b9635752fe81b8770455a71471d97bec` | 337 / 1 / 337 | `p cnf 2714 26344` | 26344 | `90fef7ec8445ad2773b8d3531e128f4e` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {2,4} = π{1,3}, π = 021435 with u ↔ v; {2,3} = π{1,4}, π = 021435 with u ↔ v; {2,5} = π{1,5}, π = 021435 with u ↔ v; {4,5} = π{3,5}, π = 021435 with u ↔ v.

### #31  `.11..1/11..1./..11../1..1../1...1./1....1`  (14 cells, |Stab(S)| = 1)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r31_diag_12_hand.json` | `51bb40c19530db8c9a3eb517b2d61da0` | 21 / 1 / 21 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,3} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r31_diag_13_hand.json` | `735beb7078ef42a5c525067d7437b20a` | 21 / 1 / 21 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,4} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(5,5); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(1,4) | `r31_diag_14_hand.json.gz` | `4963acf4ede297ff2a924be7cafe0be2` | 266 / 1 / 266 | `p cnf 2465 24923` | 24923 | `1b16d4ce83e7b281070726418116935d` | s UNSATISFIABLE | s VERIFIED |
| {1,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(1,5) | `r31_diag_15_hand.json` | `5c83ebf02833bcefdd49914f48289a7f` | 21 / 1 / 21 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {2,3} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5); D(3,3) ≥ D(1,1); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(2,3) | `r31_diag_23_hand.json.gz` | `0589a143b5c414bf3b5e386903d1b86f` | 324 / 1 / 324 | `p cnf 2762 26763` | 26763 | `8dbaf2e1988d4d991b58d042a8ff350f` | s UNSATISFIABLE | s VERIFIED |
| {2,4} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(2,2) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(2,4) | `r31_diag_24_hand.json.gz` | `aeb75f1af7520e4a34516d7dfbb59004` | 1095 / 1 / 1095 | `p cnf 3276 30618` | 30618 | `2424698eaec504d7765d0cf1888d8c45` | s UNSATISFIABLE | s VERIFIED |
| {2,5} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(2,5) | `r31_diag_25_hand.json.gz` | `78a7882b48cd8530a3f775d124902eeb` | 345 / 1 / 345 | `p cnf 2818 27120` | 27120 | `3340a252141ceae9b4b177e4a97ed21c` | s UNSATISFIABLE | s VERIFIED |
| {3,4} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r31_diag_34_hand.json.gz` | `b70e094aa7ec65450d1127a2a75cff90` | 987 / 1 / 987 | `p cnf 3304 30678` | 30678 | `bea74de29b7f488d45f0ba5138cef586` | s UNSATISFIABLE | s VERIFIED |
| {3,5} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(4,4) | T(3,5) | `r31_diag_35_hand.json.gz` | `9541188c5f3d20c35dc153f223e7f62d` | 416 / 1 / 416 | `p cnf 2792 27035` | 27035 | `1d3977aa70de307b82d48813342e3b6d` | s UNSATISFIABLE | s VERIFIED |
| {4,5} | D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3) | T(4,5) | `r31_diag_45_hand.json.gz` | `a8e1179ce85a2a9abdc9057d09c8413d` | 256 / 1 / 256 | `p cnf 2555 25453` | 25453 | `56f60a96d675f684570986bae2d0c6b1` | s UNSATISFIABLE | s VERIFIED |

### #34  `.111../11..1./1.11../1..1../1...1./.....1`  (14 cells, |Stab(S)| = 1)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r34_diag_12_hand.json` | `cca581a1e63675b9b717e66c89b05553` | 21 / 1 / 21 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,3} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r34_diag_13_hand.json` | `e4a5beb2ab138353024f7567e04b36c6` | 21 / 1 / 21 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,4} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(5,5); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(1,4) | `r34_diag_14_hand.json` | `27e46090f7fc39c14629ada54d16d686` | 21 / 1 / 21 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(1,5) | `r34_diag_15_hand.json` | `a91716a1dc638c3ae41d82ac03124b53` | 21 / 1 / 21 | — | — | — | one verified cut with EMPTY clause (root-only cut) | not needed |
| {2,3} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5); D(3,3) ≥ D(1,1); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(2,3) | `r34_diag_23_hand.json` | `03e903b60e7f88c389b457418d6ebbe6` | 21 / 1 / 21 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {2,4} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(2,2) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(2,4) | `r34_diag_24_hand.json` | `1b558dd8fd9d2f6ad5cdab0c92a07526` | 21 / 1 / 21 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {2,5} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(2,5) | `r34_diag_25_hand.json.gz` | `f8e15d26f78cae60ceb974c12c163e42` | 279 / 1 / 279 | `p cnf 2646 25854` | 25854 | `b572b70c304fc110c85231c476139298` | s UNSATISFIABLE | s VERIFIED |
| {3,4} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r34_diag_34_hand.json` | `d69bed10b65daea3d9e8dcbe94a2aeae` | 21 / 1 / 21 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {3,5} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(4,4) | T(3,5) | `r34_diag_35_hand.json.gz` | `2f0bc5528bbb9c935039fd9883aefc09` | 253 / 1 / 253 | `p cnf 2467 24754` | 24754 | `af067cd279237a84cd57c159b31760f7` | s UNSATISFIABLE | s VERIFIED |
| {4,5} | D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3) | T(4,5) | `r34_diag_45_hand.json.gz` | `1c712203b7f3957bef91b1687b908aef` | 305 / 1 / 305 | `p cnf 2772 26636` | 26636 | `4c361a3f8c03772414ecf8ee2c768811` | s UNSATISFIABLE | s VERIFIED |

### #36  `.111.1/111.../1.1.../...11./1...1./1....1`  (15 cells, |Stab(S)| = 2)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r36_diag_12_hand.json.gz` | `61965174d3117faaf00e3ae798b61a3c` | 314 / 1 / 314 | `p cnf 2647 26039` | 26039 | `573f2cea263f99a8dc6d14bdd566870b` | s UNSATISFIABLE | s VERIFIED |
| {1,3} {2,4} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r36_diag_13_hand.json.gz` | `84fae6fb56c72b5f231667575627fc01` | 1394 / 1 / 1394 | `p cnf 3634 33041` | 33041 | `daf77c2e9ea5860f266c0cf9937f0f95` | s UNSATISFIABLE | s VERIFIED |
| {1,4} {2,3} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(5,5); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(1,4) | `r36_diag_14_hand.json.gz` | `ff192ec21468ed5a950ec224230d8dae` | 1128 / 1 / 1128 | `p cnf 3575 32421` | 32421 | `9f783269f1c1a51e3f3019eb9b050b29` | s UNSATISFIABLE | s VERIFIED |
| {1,5} {2,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(1,5) | `r36_diag_15_hand.json.gz` | `6d79eb69c9e954a69d21e15f763d2445` | 228 / 1 / 228 | `p cnf 2574 25515` | 25515 | `187b99a77fae21063904bad74846cad0` | s UNSATISFIABLE | s VERIFIED |
| {3,4} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r36_diag_34_hand.json.gz` | `48c60d69e03ff71e45f8b111517abdd6` | 420 / 1 / 420 | `p cnf 3110 28923` | 28923 | `a917c8f398b9f75d5a0f98306cc92d4b` | s UNSATISFIABLE | s VERIFIED |
| {3,5} {4,5} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(4,4) | T(3,5) | `r36_diag_35_hand.json.gz` | `6cda47c909dd8c2bf781e81d7cc398f1` | 459 / 1 / 459 | `p cnf 3181 29388` | 29388 | `368fc90dd2f461857ea086abfad58ab0` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {2,4} = π{1,3}, π = 021435 with u ↔ v; {2,3} = π{1,4}, π = 021435 with u ↔ v; {2,5} = π{1,5}, π = 021435 with u ↔ v; {4,5} = π{3,5}, π = 021435 with u ↔ v.

### #37  `.111.1/11..1./1.11../1..1../.1..1./1....1`  (16 cells, |Stab(S)| = 2)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} {1,3} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r37_diag_12_hand.json` | `f10e4755581fa6ab9f7ec4946ec9635c` | 23 / 1 / 23 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,4} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(5,5); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(1,4) | `r37_diag_14_hand.json.gz` | `c855966d0068b68c011899f76f440ff4` | 217 / 2 / 434 | `p cnf 3390 30396` | 30396 | `ea4a5b5dd80d06bf06b5b9f1bb3233d8` | s UNSATISFIABLE | s VERIFIED |
| {1,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(1,5) | `r37_diag_15_hand.json` | `d0db074efb31618d05764e917aceeda0` | 23 / 2 / 46 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {2,3} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5); D(3,3) ≥ D(1,1); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(2,3) | `r37_diag_23_hand.json.gz` | `cda2f6579a7501b63e630103112cd1af` | 273 / 1 / 273 | `p cnf 2929 27498` | 27498 | `6e9d41a95d99a9b7860e3bc4ef054031` | s UNSATISFIABLE | s VERIFIED |
| {2,4} {3,4} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(2,2) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(2,4) | `r37_diag_24_hand.json.gz` | `fffd25d7893c126b64f1ae8e7c66dbac` | 1334 / 1 / 1334 | `p cnf 3883 34283` | 34283 | `cb6a2103f4f9afbd2c89690b0ab64a4e` | s UNSATISFIABLE | s VERIFIED |
| {2,5} {3,5} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(2,5) | `r37_diag_25_hand.json.gz` | `cc084e79a7a385f9ef3b5609f7d35be9` | 114 / 1 / 114 | `p cnf 2186 22881` | 22881 | `187c085307dca99533d67c85c6e6259e` | s UNSATISFIABLE | s VERIFIED |
| {4,5} | D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3) | T(5,4) + 80 grown nodes (App. A) | `r37_diag_grow_54_out.json.gz` | `b5322b2269ff779b83e78c8b3f442e0f` | 6670 / 1 / 6670 | `p cnf 37500 372681` | 372681 | `1eb39a707853577a85c3141fb7a09bcf` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {1,3} = π{1,2}, π = 013245 with u ↔ v; {3,4} = π{2,4}, π = 013245 with u ↔ v; {3,5} = π{2,5}, π = 013245 with u ↔ v.

### #38  `..1111/11.1../1.1.1./.1.1../1...1./1....1`  (16 cells, |Stab(S)| = 2)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} {3,4} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r38_diag_12_hand.json.gz` | `d1cc16046ad0ea190e2bf3b03032e881` | 1000 / 1 / 1000 | `p cnf 3709 33073` | 33073 | `850283f03ac7d3d97399030b950525a8` | s UNSATISFIABLE | s VERIFIED |
| {1,3} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r38_diag_13_hand.json.gz` | `16c8d1639bb23f4de139e44f32cc5615` | 389 / 1 / 389 | `p cnf 3266 29804` | 29804 | `392947dbdcf6ac4ce0c96aff885e66fe` | s UNSATISFIABLE | s VERIFIED |
| {1,4} {2,3} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(5,5); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(1,4) | `r38_diag_14_hand.json.gz` | `885b81b1faab65ae009e09a7c1cc82e0` | 915 / 1 / 915 | `p cnf 3673 32772` | 32772 | `ed8e522abd6af65b2afb644c92d2710b` | s UNSATISFIABLE | s VERIFIED |
| {1,5} {3,5} | D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4); D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4) | T(5,1) + 80 grown nodes (App. A) | `r38_diag_grow_51_out.json.gz` | `54c7043f7ce0fa9c22155c5266031413` | 16981 / 1 / 16981 | `p cnf 42687 416202` | 416202 | `98344cb820bffe18763181d5540e79a5` | s UNSATISFIABLE | s VERIFIED |
| {2,4} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(2,2) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(2,4) | `r38_diag_24_hand.json.gz` | `ebe5ee4e7ad83bcd4c95304b63715adf` | 323 / 1 / 323 | `p cnf 2713 26420` | 26420 | `77e4e395d7d1eff80ef27cb1ea9d2c5a` | s UNSATISFIABLE | s VERIFIED |
| {2,5} {4,5} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(2,5) | `r38_diag_25_hand.json.gz` | `ea3f30e5c33ddc441bb885bf9e68447d` | 187 / 1 / 187 | `p cnf 2563 25384` | 25384 | `3201d4d48051ac3c5abd2230bfde5c97` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {3,4} = π{1,2}, π = 034125 with u ↔ v; {2,3} = π{1,4}, π = 034125 with u ↔ v; {3,5} = π{5,1}, π = 034125 with u ↔ v; {4,5} = π{2,5}, π = 034125 with u ↔ v.

### #39  `.11..1/11..1./1.11../1..1../1...1./1....1`  (15 cells, |Stab(S)| = 2)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r39_diag_12_hand.json` | `4d24a6ccaf36036b945f876877d39131` | 22 / 1 / 22 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,3} {2,4} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r39_diag_13_hand.json` | `98e68169c904c5bd351195876ba444d9` | 22 / 1 / 22 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,4} {2,3} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(5,5); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(1,4) | `r39_diag_14_hand.json.gz` | `54c6ac9f3f8955aec32c717b9233b141` | 254 / 1 / 254 | `p cnf 2828 27065` | 27065 | `6cd88c5b77476a49a6c09dab6dc4cc3f` | s UNSATISFIABLE | s VERIFIED |
| {1,5} {2,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(1,5) | `r39_diag_15_hand.json` | `81e8f6eef65ee52206151a4833a67f93` | 22 / 1 / 22 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {3,4} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r39_diag_34_hand.json.gz` | `2362e665b58cf582c0524be2e37e849e` | 1253 / 1 / 1253 | `p cnf 3643 32954` | 32954 | `6a2b5c48fa6a075a67a279ca8df7ac5b` | s UNSATISFIABLE | s VERIFIED |
| {3,5} {4,5} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(4,4) | T(3,5) | `r39_diag_35_hand.json.gz` | `54bef68f46b4e0aa53c1d0dc6e41c781` | 260 / 1 / 260 | `p cnf 2691 26249` | 26249 | `db37edb9190876db66c7e9308bb4fcfb` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {2,4} = π{1,3}, π = 021435; {2,3} = π{1,4}, π = 021435; {2,5} = π{1,5}, π = 021435; {4,5} = π{3,5}, π = 021435.

### #41  `.111.1/11..1./1.1.../..11../1...1./1....1`  (15 cells, |Stab(S)| = 2)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r41_diag_12_hand.json` | `d078cc0a7a91dd782fceb6735b2b79fc` | 22 / 1 / 22 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,3} {2,4} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r41_diag_13_hand.json` | `ed27966a49ceea014fee636dc4300360` | 22 / 1 / 22 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,4} {2,3} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(5,5); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(1,4) | `r41_diag_14_hand.json.gz` | `657748f8139dc892b84b466d1148b756` | 277 / 1 / 277 | `p cnf 2889 27454` | 27454 | `91bb33bd9f319b12bacc982f4e2eb555` | s UNSATISFIABLE | s VERIFIED |
| {1,5} {2,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(1,5) | `r41_diag_15_hand.json` | `4de203dd47a696cf49c3356b3283c4a1` | 22 / 1 / 22 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {3,4} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r41_diag_34_hand.json.gz` | `2301b0bf2b8331bb9bef449c17bfec20` | 1334 / 1 / 1334 | `p cnf 3605 32807` | 32807 | `61d475cc1bba878c8235a413baaeb20c` | s UNSATISFIABLE | s VERIFIED |
| {3,5} {4,5} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(4,4) | T(3,5) | `r41_diag_35_hand.json.gz` | `73114efed7ef6b359b68a8c303b17588` | 265 / 1 / 265 | `p cnf 2729 26482` | 26482 | `b1a35927d206c55f879e0fc7e0c2a12a` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {2,4} = π{1,3}, π = 021435 with u ↔ v; {2,3} = π{1,4}, π = 021435 with u ↔ v; {2,5} = π{1,5}, π = 021435 with u ↔ v; {4,5} = π{3,5}, π = 021435 with u ↔ v.

### #42  `.111.1/111.../111.../1..11./1...1./1....1`  (17 cells, |Stab(S)| = 2)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r42_diag_12_hand.json.gz` | `f57f6db0a7cf2b029949ab55b27f3fd8` | 332 / 1 / 332 | `p cnf 3137 28949` | 28949 | `ec70022079ef1654ff558dda7de0e044` | s UNSATISFIABLE | s VERIFIED |
| {1,3} {2,3} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r42_diag_13_hand.json` | `728cefe43955d2446a1c4a8463df70a7` | 24 / 1 / 24 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,4} {2,4} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(5,5); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(1,4) | `r42_diag_14_hand.json.gz` | `1885dc4430189a70963cc1ad7d0e5d4d` | 1227 / 1 / 1227 | `p cnf 4017 35124` | 35124 | `07a3edd5e7d8f674d5ca9964a3104a3f` | s UNSATISFIABLE | s VERIFIED |
| {1,5} {2,5} | D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4); D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4) | T(5,1) + 86 grown nodes (App. A) | `r42_diag_grow_51_out.json.gz` | `479f08f5219ce5de372efe54d8a2cd45` | 6826 / 1 / 6826 | `p cnf 40093 400455` | 400455 | `660aba664e70bdbdd5fb2771fdf57246` | s UNSATISFIABLE | s VERIFIED |
| {3,4} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r42_diag_34_hand.json.gz` | `29072b0b0d265722439a13882873fafa` | 204 / 2 / 408 | `p cnf 3304 29989` | 29989 | `423d31fe0cf610a0a19dcdcbbd5f0527` | s UNSATISFIABLE | s VERIFIED |
| {3,5} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(4,4) | T(3,5) | `r42_diag_35_hand.json` | `3043e49707893dc64a75018a0d997576` | 24 / 2 / 48 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {4,5} | D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3) | T(4,5) | `r42_diag_45_hand.json.gz` | `513501786e0e13f671a166ebbadc8323` | 154 / 2 / 308 | `p cnf 3112 28739` | 28739 | `c868027fe05424007841c98a81a27795` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {2,3} = π{1,3}, π = 021345; {2,4} = π{1,4}, π = 021345; {2,5} = π{5,1}, π = 021345.

### #43  `.11111/111.../.11.../1..1../1...1./1....1`  (16 cells, |Stab(S)| = 6)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r43_diag_12_hand.json.gz` | `2dcb19d622b89353d3ae44e2be73d576` | 510 / 6 / 3060 | `p cnf 4278 38223` | 38223 | `6f99e776becf7d7b27d934553d5a2219` | s UNSATISFIABLE | s VERIFIED |
| {1,3} {1,4} {1,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(3,3) ≥ D(2,2); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(1,3) | `r43_diag_13_hand.json` | `f0eb751ea6154c66c85577a93d51e6d7` | 23 / 2 / 46 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {2,3} {2,4} {2,5} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5); D(3,3) ≥ D(1,1); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(2,3) | `r43_diag_23_hand.json.gz` | `f02c54dca1dc36174892e1627492c878` | 806 / 2 / 1612 | `p cnf 4056 35566` | 35566 | `ad19751ed036a5706cf09695ed57ee94` | s UNSATISFIABLE | s VERIFIED |
| {3,4} {3,5} {4,5} | D(3,3) ≥ D(1,1); D(3,3) ≥ D(2,2); D(3,3) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(5,5) | T(3,4) | `r43_diag_34_hand.json.gz` | `e3b2c23d0cd92257112439c17019e86f` | 332 / 1 / 332 | `p cnf 3051 28289` | 28289 | `6b09cfd4e6b537148797a011ca24afb5` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {1,4} = π{1,3}, π = 012435; {1,5} = π{1,3}, π = 012534; {2,4} = π{2,3}, π = 012435; {2,5} = π{2,3}, π = 012534; {3,5} = π{3,4}, π = 012354; {4,5} = π{3,4}, π = 012453.

### #44  `.11111/11..1./1.11../1.11../.1..1./1....1`  (18 cells, |Stab(S)| = 2)

Cover: scheme **diag** (§2a), regions = orbits of unordered pairs of diagonal colours under Stab(S).

| region | hypotheses (from the certificate) | instance | certificate | md5 (uncompressed) | stored cuts / automorphisms / cuts verified | CNF header | clauses in file | CNF md5 | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|---|---|---|
| {1,2} {1,3} | D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(1,1) ≥ D(5,5); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5) | T(1,2) | `r44_diag_12_hand.json` | `a20ac38b6396ac88f3f2902b613b11ff` | 25 / 1 / 25 | — | — | — | one verified cut with EMPTY clause (cut on nodes [1]) | not needed |
| {1,4} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(5,5); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(1,4) | `r44_diag_14_hand.json.gz` | `b8f5798fe56621d33d1902353dadf429` | 224 / 2 / 448 | `p cnf 3272 29811` | 29811 | `083eecafdf480c78adce90a34b121d9d` | s UNSATISFIABLE | s VERIFIED |
| {1,5} | D(1,1) ≥ D(2,2); D(1,1) ≥ D(3,3); D(1,1) ≥ D(4,4); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4) | T(1,5) | `r44_diag_15_hand.json` | `a4054fa50db2a089139f48b1d302ca1a` | 25 / 2 / 50 | — | — | — | one verified cut with EMPTY clause (root-only cut) | not needed |
| {2,3} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(4,4); D(2,2) ≥ D(5,5); D(3,3) ≥ D(1,1); D(3,3) ≥ D(4,4); D(3,3) ≥ D(5,5) | T(2,3) | `r44_diag_23_hand.json.gz` | `022417ed1c5323ad6b0edd01d1dc6515` | 387 / 1 / 387 | `p cnf 3288 29886` | 29886 | `058c0ff0f2043e61edefb88eded5ed0e` | s UNSATISFIABLE | s VERIFIED |
| {2,4} {3,4} | D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(2,2) ≥ D(5,5); D(4,4) ≥ D(1,1); D(4,4) ≥ D(3,3); D(4,4) ≥ D(5,5) | T(2,4) | `r44_diag_24_hand.json.gz` | `f95edcb5ab6cedbada78e7afc9c064bb` | 1164 / 1 / 1164 | `p cnf 4218 36243` | 36243 | `fb487676028421b6238642774000cb9d` | s UNSATISFIABLE | s VERIFIED |
| {2,5} {3,5} | D(5,5) ≥ D(1,1); D(5,5) ≥ D(3,3); D(5,5) ≥ D(4,4); D(2,2) ≥ D(1,1); D(2,2) ≥ D(3,3); D(2,2) ≥ D(4,4) | T(5,2) + 78 grown nodes (App. A) | `r44_diag_grow_52_out.json.gz` | `263388a3b1bef1383b9e3140a0bca186` | 5639 / 1 / 5639 | `p cnf 35996 361334` | 361334 | `84583c62ebbdf54df39366a502595265` | s UNSATISFIABLE | s VERIFIED |
| {4,5} | D(5,5) ≥ D(1,1); D(5,5) ≥ D(2,2); D(5,5) ≥ D(3,3); D(4,4) ≥ D(1,1); D(4,4) ≥ D(2,2); D(4,4) ≥ D(3,3) | T(5,4) + 77 grown nodes (App. A) | `r44_diag_grow_54_out.json.gz` | `ab39d1e8a4621fa6891465621ab9e108` | 9211 / 1 / 9211 | `p cnf 38356 377400` | 377400 | `6bd68c98a98276cfe016c54951c085ed` | s UNSATISFIABLE | s VERIFIED |

Symmetries used (π written as the string π(0)…π(5)): {1,3} = π{1,2}, π = 013245; {3,4} = π{2,4}, π = 013245; {3,5} = π{5,2}, π = 013245.

## 5. Validation (all Evidence unless stated)

### 5a. Word level, hypothesis-satisfying D, N ≥ 30 (`rwl.py`, `rval.py`)

Own encoder (actual words; u, v fixed from D; RF and the rule inside nodes; conditional coverage). For each certificate: the smallest k ≥ 5 admitting an integer D with support S and the hypotheses, then k, k+1, k+2 and one larger size, up to two random D per size. Expected: UNSAT.

| certificate | instances | N range | UNSAT | SAT | other |
|---|---|---|---|---|---|
| `r18_sum_45_hand.json` | 16 | 30–72 | 16 | 0 | 0 |
| `r51_sum_34_hand.json` | 14 | 36–72 | 14 | 0 | 0 |
| `r51_sum_12_hand.json` | 12 | 54–72 | 12 | 0 | 0 |
| `r51_sum_31_hand.json` | 12 | 48–72 | 12 | 0 | 0 |
| `r9_diag_45_hand.json` | 8 | 30–60 | 8 | 0 | 0 |
| `r13_diag_12_hand.json` | 7 | 30–60 | 7 | 0 | 0 |
| `r13_diag_13_hand.json` | 7 | 30–60 | 7 | 0 | 0 |
| `r13_diag_14_hand.json` | 8 | 30–60 | 8 | 0 | 0 |
| `r13_diag_15_hand.json` | 8 | 30–60 | 8 | 0 | 0 |
| `r15_diag_23_hand.json` | 8 | 30–60 | 8 | 0 | 0 |
| `r15_diag_24_hand.json` | 8 | 30–60 | 8 | 0 | 0 |
| `r20_diag_25_hand.json` | 8 | 30–60 | 8 | 0 | 0 |
| `r23_diag_12_hand.json` | 8 | 30–60 | 8 | 0 | 0 |
| `r23_diag_13_hand.json` | 8 | 30–60 | 8 | 0 | 0 |
| `r23_diag_34_hand.json` | 8 | 30–60 | 8 | 0 | 0 |
| `r24_diag_12_hand.json` | 7 | 42–60 | 7 | 0 | 0 |
| `r24_diag_23_hand.json` | 8 | 30–60 | 8 | 0 | 0 |
| `r24_diag_34_hand.json` | 8 | 30–60 | 8 | 0 | 0 |
| `r25_diag_15_hand.json` | 7 | 36–60 | 7 | 0 | 0 |
| `r25_diag_35_hand.json` | 8 | 30–60 | 8 | 0 | 0 |
| `r27_diag_14_hand.json` | 8 | 30–60 | 8 | 0 | 0 |
| `r27_diag_23_hand.json` | 8 | 30–60 | 8 | 0 | 0 |
| `r27_diag_24_hand.json` | 8 | 30–60 | 8 | 0 | 0 |
| `r27_diag_25_hand.json` | 8 | 30–60 | 8 | 0 | 0 |
| `r32_diag_24_hand.json` | 8 | 30–60 | 8 | 0 | 0 |
| `r32_diag_45_hand.json` | 8 | 30–60 | 8 | 0 | 0 |
| `r35_diag_15_hand.json` | 7 | 42–60 | 7 | 0 | 0 |
| `r35_diag_35_hand.json` | 7 | 30–60 | 7 | 0 | 0 |
| `r40_diag_12_hand.json` | 5 | 48–60 | 5 | 0 | 0 |
| `r40_diag_23_hand.json` | 7 | 30–60 | 7 | 0 | 0 |
| `r40_diag_34_hand.json` | 7 | 30–60 | 7 | 0 | 0 |
| `r46_diag_12_hand.json` | 5 | 48–60 | 5 | 0 | 0 |
| `r46_diag_13_hand.json` | 7 | 42–60 | 7 | 0 | 0 |
| `r46_diag_34_hand.json` | 8 | 30–60 | 8 | 0 | 0 |
| `r47_diag_12_hand.json` | 7 | 36–60 | 7 | 0 | 0 |
| `r47_diag_14_hand.json` | 8 | 36–60 | 8 | 0 | 0 |
| `r48_diag_15_hand.json` | 7 | 36–60 | 7 | 0 | 0 |
| `r49_diag_14_hand.json` | 7 | 42–60 | 7 | 0 | 0 |
| `r49_diag_23_hand.json` | 5 | 48–60 | 5 | 0 | 0 |
| `r49_diag_24_hand.json` | 7 | 42–60 | 7 | 0 | 0 |
| `r49_diag_25_hand.json` | 7 | 42–60 | 7 | 0 | 0 |
| `r49_diag_34_hand.json` | 7 | 42–60 | 7 | 0 | 0 |
| `r49_diag_35_hand.json` | 7 | 42–60 | 7 | 0 | 0 |
| `r49_diag_45_hand.json` | 7 | 36–60 | 7 | 0 | 0 |
| `r50_diag_13_hand.json` | 5 | 54–66 | 5 | 0 | 0 |
| `r50_diag_23_hand.json` | 7 | 42–60 | 7 | 0 | 0 |
| `r50_diag_24_hand.json` | 8 | 42–60 | 8 | 0 | 0 |
| `r50_diag_25_hand.json` | 8 | 36–60 | 8 | 0 | 0 |
| `r50_diag_34_hand.json` | 7 | 42–60 | 7 | 0 | 0 |
| `r50_diag_45_hand.json` | 8 | 36–60 | 8 | 0 | 0 |
| `r52_diag_12_hand.json` | 7 | 42–60 | 7 | 0 | 0 |
| `r52_diag_13_hand.json` | 7 | 42–60 | 7 | 0 | 0 |
| `r52_diag_34_hand.json` | 8 | 42–60 | 8 | 0 | 0 |
| `r52_diag_35_hand.json` | 8 | 36–60 | 8 | 0 | 0 |
| `r53_sum_12_hand.json` | 5 | 48–60 | 5 | 0 | 0 |
| `r53_sum_13_hand.json` | 5 | 48–60 | 5 | 0 | 0 |
| `r53_sum_14_hand.json` | 5 | 48–60 | 5 | 0 | 0 |
| `r53_sum_15_hand.json` | 7 | 42–60 | 7 | 0 | 0 |

Total: 443 instances, 443 UNSAT, 0 SAT, 0 undecided. These sizes are small; see 5b for the meaningful test.

### 5b. Boundary test at word level (`rnearq.py`)

For one certificate per support (8-node instances): the engine is run on the same tree WITHOUT the hypotheses. If that is feasible with matrix D* (scaled to integers, line sum k ≤ 20; "exact" = D* is the exact LP solution, otherwise the nearest balanced integer matrix to 20·D*), then (i) the integer matrix D nearest to D* in L1 that satisfies the hypotheses is tested at word level (expected UNSAT) and (ii) D* itself, hypotheses dropped (SAT expected when D* is exact and realisable at this size; every SAT model is decoded with `--modelalllits=1`, checked against the CNF and brute-forced). "free: INFEASIBLE" means that the tree is infeasible even without its hypotheses, so there is no boundary to test.

| certificate | tree without hypotheses | N | D* exact | L1(D, D*) | word level at D (hyp. hold) | word level at D* (hyp. dropped) | brute force | existing nodes |
|---|---|---|---|---|---|---|---|---|
| `r9_diag_45_hand.json` | INFEASIBLE | | | | | | | |
| `r13_diag_13_hand.json` | INFEASIBLE | | | | | | | |
| `r15_diag_23_hand.json` | INFEASIBLE | | | | | | | |
| `r18_sum_45_hand.json` | INFEASIBLE | | | | | | | |
| `r20_diag_25_hand.json` | FEASIBLE | 120 | False | 62 | UNSAT (5 s) | SAT (2 s) | OK | 8 |
| `r23_diag_13_hand.json` | INFEASIBLE | | | | | | | |
| `r24_diag_12_hand.json` | FEASIBLE | 66 | True | 36 | UNSAT (4 s) | SAT (6 s) | OK | 8 |
| `r25_diag_15_hand.json` | FEASIBLE | 84 | True | 24 | UNSAT (5 s) | SAT (4 s) | OK | 2 |
| `r27_diag_24_hand.json` | INFEASIBLE | | | | | | | |
| `r32_diag_45_hand.json` | INFEASIBLE | | | | | | | |
| `r35_diag_15_hand.json` | FEASIBLE | 120 | False | 66 | UNSAT (34 s) | SAT (60 s) | OK | 8 |
| `r40_diag_23_hand.json` | INFEASIBLE | | | | | | | |
| `r46_diag_13_hand.json` | FEASIBLE | 120 | True | 32 | UNSAT (11 s) | SAT (8 s) | OK | 2 |
| `r47_diag_12_hand.json` | INFEASIBLE | | | | | | | |
| `r48_diag_15_hand.json` | FEASIBLE | 120 | False | 44 | UNSAT (8 s) | SAT (20 s) | OK | 8 |
| `r49_diag_34_hand.json` | INFEASIBLE | | | | | | | |
| `r50_diag_23_hand.json` | INFEASIBLE | | | | | | | |
| `r51_sum_31_hand.json` | FEASIBLE | 120 | False | 60 | UNSAT (8 s) | SAT (56 s) | OK | 8 |
| `r52_diag_13_hand.json` | UNKNOWN | | | | | | | |
| `r53_sum_12_hand.json` | UNKNOWN | | | | | | | |
| `r51_sum_12_hand.json` (first test) | FEASIBLE | 138 | True | 54 | UNSAT (39 s) | SAT (separate run, `rwl.jsonl`) | OK | 8 |

### 5c. Kill tests on real covering RF families (`rkill.py`, `rkillg.py`)

Family: the split family F_B, B = {0,1,2} (covering, RF, all pairs sc, so the rule of record holds for every pair and every configuration of every instance exists in it). Random pairs (u,v) of F_B; every instance whose hypotheses hold for D_uv must be FEASIBLE.

| test | N | scheme | instances | FEASIBLE | INFEASIBLE | other |
|---|---|---|---|---|---|---|
| hand trees T(d,c2) | 12 | sum | 18 | 18 | 0 | 0 |
| hand trees T(d,c2) | 18 | diag | 24 | 24 | 0 | 0 |
| growth loop from T(d,c2) | 12 | diag | 1 | UNKNOWN 1 | 0 | |
| growth loop from T(d,c2) | 18 | diag | 4 | UNKNOWN 4 | 0 | |

**Cut-level kill test of grown instances (`rkillc.py`).** Split family at N = 18; for a pair (u,v) the tree T(d,c2) is grown for one round as in `rgrow.py`, and every word of the instance is realised by a family word chosen as in Lemma 1.1 (a conditional node whose type is absent does not exist). Every cut produced by the engine within the cap is then evaluated on the true configuration. Result: 5 pairs, 10 instances (4 nodes, 72 nodes, 8 nodes, 52 nodes, 4 nodes, 55 nodes, 8 nodes, 70 nodes, 8 nodes, 70 nodes), **8485 cuts evaluated, 0 false**. Negative control (the same cuts on a configuration where p is replaced by a random balanced word outside the family): 45 false cuts, so the test can fail. Verdicts of the engine on these real configurations: FEASIBLE 7, UNKNOWN 3; never INFEASIBLE.


### 5d. Grown certificates at word level (`rgrowval.py`)

For a grown certificate: the engine is run on its base tree (level 1 and the hand level 2) WITH the hypotheses; this is feasible (that is why the tree was grown), with matrix D inside the region. At that D (scaled, or nearest integer matrix in the region with line sum 20) the base tree and the full grown tree are both encoded at word level. Expected: grown tree UNSAT; base tree SAT when D is an exact LP solution realisable at this size.

| certificate | nodes | N | D exact | base tree | brute force | grown tree |
|---|---|---|---|---|---|---|
| `r17_g1_110_free_out.json` | 51 | 36 | True | SAT (0 s) | OK | UNSAT (4 s) |
| `r16_diag_grow_10_out.json` | 54 | 36 | True | SAT (0 s) | OK | UNSAT (3 s) |
| `r33_diag_grow_10_out.json` | 57 | 48 | True | SAT (0 s) | OK | UNSAT (13 s) |
| `r1_diag_grow_30_out.json` | 48 | 42 | True | SAT (0 s) | OK | UNSAT (3 s) |
| `r27_diag_grow_54_out.json` | 83 | 72 | True | SAT (1 s) | OK | UNSAT (8 s) |
| `r20_diag_grow_54_out.json` | 82 | 90 | True | SAT (4 s) | OK | UNSAT (11 s) |
| `r12_diag_grow_30_out.json` | 66 | 48 | True | SAT (0 s) | OK | UNSAT (5 s) |

## 6. Supports that are not settled (Open), with the feasible data (Evidence)

"FEASIBLE" is a statement about the relaxation of ONE tree inside ONE region; it does not say that a family exists. D is the LP solution of the engine in units of λ (rows = colour of u).

### #4  `...111/.11.../.11.../1..1../1...1./1....1`

- region {1,2}: **open**.
  - hand tree T(1,2): FEASIBLE in 201.6 s, 6 conditional nodes active; D = . . . 0.368 0.211 0.421 / . 0.842 0.158 . . . / . 0.158 0.842 . . . / 0.368 . . 0.632 . . / 0.211 . . . 0.789 . / 0.421 . . . . 0.579
  - hand tree T(2,1): FEASIBLE in 47.6 s, 6 conditional nodes active; D = . . . 0.457 0.314 0.229 / . 0.800 0.200 . . . / . 0.200 0.800 . . . / 0.457 . . 0.543 . . / 0.314 . . . 0.686 . / 0.229 . . . . 0.771
- region {1,3} {1,4} {1,5} {2,3} {2,4} {2,5}: settled (T(1,3) INFEASIBLE).
- region {3,4} {3,5} {4,5}: **open**.
  - hand tree T(3,4): FEASIBLE in 16.6 s, 6 conditional nodes active; D = . . . 0.333 0.333 0.333 / . 0.667 0.333 . . . / . 0.333 0.667 . . . / 0.333 . . 0.667 . . / 0.333 . . . 0.667 . / 0.333 . . . . 0.667
  - hand tree T(4,3): FEASIBLE in 17.1 s, 6 conditional nodes active; D = . . . 0.333 0.333 0.333 / . 0.667 0.333 . . . / . 0.333 0.667 . . . / 0.333 . . 0.667 . . / 0.333 . . . 0.667 . / 0.333 . . . . 0.667

### #10  `111.../111.../11...1/...11./...11./..1..1`

- region {0,1}: **open**.
  - hand tree T(0,1): FEASIBLE in 5.5 s, 6 conditional nodes active; D = 0.500 0.167 0.333 . . . / 0.167 0.667 0.167 . . . / 0.333 0.167 . . . 0.500 / . . . 0.500 0.500 . / . . . 0.500 0.500 . / . . 0.500 . . 0.500
  - hand tree T(1,0): FEASIBLE in 4.9 s, 6 conditional nodes active; D = 0.667 0.167 0.167 . . . / 0.167 0.500 0.333 . . . / 0.167 0.333 . . . 0.500 / . . . 0.500 0.500 . / . . . 0.500 0.500 . / . . 0.500 . . 0.500
- region {0,3} {0,4} {1,3} {1,4}: settled (T(0,3) INFEASIBLE).
- region {0,5} {1,5}: settled ().
- region {3,4}: settled (T(3,4) INFEASIBLE).
- region {3,5} {4,5}: **open**.
  - hand tree T(3,5): FEASIBLE in 0.3 s, 0 conditional nodes active; D = 0.167 0.167 0.667 . . . / 0.667 0.167 0.167 . . . / 0.167 0.667 . . . 0.167 / . . . 0.500 0.500 . / . . . 0.500 0.500 . / . . 0.167 . . 0.833
  - hand tree T(5,3): FEASIBLE in 0.1 s, 0 conditional nodes active; D = 0.125 0.125 0.750 . . . / 0.750 0.125 0.125 . . . / 0.125 0.750 . . . 0.125 / . . . 0.500 0.500 . / . . . 0.500 0.500 . / . . 0.125 . . 0.875

### #19  `.11..1/111.../1.1.../...11./...11./1....1`

- region {1,2}: **open**.
  - hand tree T(1,2): FEASIBLE in 7.1 s, 6 conditional nodes active; D = . 0.400 0.200 . . 0.400 / 0.200 0.600 0.200 . . . / 0.400 . 0.600 . . . / . . . 0.600 0.400 . / . . . 0.400 0.600 . / 0.400 . . . . 0.600
  - hand tree T(2,1): FEASIBLE in 7.3 s, 6 conditional nodes active; D = . 0.400 0.200 . . 0.400 / 0.200 0.600 0.200 . . . / 0.400 . 0.600 . . . / . . . 0.600 0.400 . / . . . 0.400 0.600 . / 0.400 . . . . 0.600
  - growth from T(2,1): UNKNOWN; rounds (nodes, verdict, seconds): (8, FEASIBLE, 9), (78, UNKNOWN, 1101)
- region {1,3} {1,4} {2,3} {2,4}: settled (T(3,1) INFEASIBLE).
- region {1,5} {2,5}: settled (T(1,5) INFEASIBLE).
- region {3,4}: settled (T(3,4) INFEASIBLE).
- region {3,5} {4,5}: **open**.
  - hand tree T(3,5): FEASIBLE in 0.5 s, 0 conditional nodes active; D = . 0.818 0.091 . . 0.091 / 0.091 0.182 0.727 . . . / 0.818 . 0.182 . . . / . . . 0.182 0.818 . / . . . 0.818 0.182 . / 0.091 . . . . 0.909
  - hand tree T(5,3): FEASIBLE in 0.4 s, 0 conditional nodes active; D = . 0.684 0.211 . . 0.105 / 0.105 0.316 0.579 . . . / 0.789 . 0.211 . . . / . . . 0.421 0.579 . / . . . 0.579 0.421 . / 0.105 . . . . 0.895
  - growth from T(5,3): UNKNOWN; rounds (nodes, verdict, seconds): (8, FEASIBLE, 0), (82, UNKNOWN, 1100)


### 6b. Partial results and leads on the open supports

- **#10, region {0,5} {1,5}: Certified** by a split (§2e) on D(3,4) vs D(3,3), although #10 as a whole stays open.
  - half D(3,4) ≤ D(3,3): hand tree T(5,0); certificate `r10_diag_grow_50_out_34le33.json.gz`, md5 (uncompressed)
    `f57228008ca4ac59f2233584f6856534`; 1,897 stored cuts, all verified; `p cnf 3538 32632` = file; CNF md5
    `bfe4803bea1040b741a6b31b41ca27f2`; UNSATISFIABLE; drat-trim VERIFIED.
  - half D(3,3) ≤ D(3,4): T(5,0) + 68 grown nodes (76 nodes, 77 words); certificate `r10_diag_grow_50_out_33le34.json.gz`,
    md5 (uncompressed) `da84e9bad0a06d626a2cdb739a6b7381`; 62,852 stored cuts, all verified; `p cnf 41485 431293` = file;
    CNF md5 `f147f2c32dc463786704222ae9ba4e59`; UNSATISFIABLE; drat-trim VERIFIED.
- **#10, regions {0,1} and {3,5} {4,5}: Open.** {0,1}: the hand tree is feasible with all six conditional nodes active; a growth
  run was interrupted (machine limits) and not repeated. {3,5}: four single-inequality splits were probed
  (D(2,1) ≤ D(1,1), D(1,0) ≤ D(0,0), D(0,2) ≤ D(0,0), D(3,4) ≤ D(3,3)); the hand tree stays feasible within 1 s in each.
- **#19, region {3,5} {4,5}: Open, with a lead (Evidence).** With the extra hypothesis D(0,1) ≤ D(1,1) the hand tree T(5,3) was not
  found feasible in 25 s (1,158 cuts), while with D(1,1) ≤ D(0,1) it is feasible in < 1 s. This is the pattern of #7 and #10
  (hand tree on one half, grown tree on the other); the two runs were started and then stopped when the lane was limited to
  one process. Region {1,2}: growth from T(2,1) reached the cap (1,100 s, 78 nodes) undecided.
- **#4: Open.** Both regions are feasible for the hand tree with all six conditional nodes active (D is not near-sc there:
  n = (1/3, 1/3, 1/3), D(1,2) = D(2,1) = 1/3 in units of λ for T(3,4)). No growth run was made.
- In all the growth successes the feasible D of the hand tree was "near-sc": almost all the mass of D on one sc mask, with small
  defect cells (for instance #7: cells (0,4), (4,1), (1,0), (2,3), (3,2), (5,5) carry 0.78–0.89 each and the defect cells
  (0,5), (5,0) carry 0.11). The supports still open are the ones where a feasible D of the hand tree is of a different kind
  (#4, #10 {0,1}, #19 {1,2}) or where the cap was reached.

## 7. What a referee should check

1. **Lemma 2.1–2.3** (renaming and cover). The cover is "take the two largest diagonal cells" (resp. the two smallest sums);
   the only symmetry used is the stabiliser of S acting on unordered pairs of colours. `rtree.stab` and `rsum.pair_orbits`
   are 15 lines; the orbit lists are printed in §4.
2. **The hypotheses in each certificate are the ones claimed.** The verifier prints them (`instance` field); the table of
   §4 is generated from the certificate files (`rreport.py`), not from the engine's logs.
3. **Grown instances.** The node list of a grown certificate is part of the statement. Every node is "cov(parent, σ, c)"
   with one new word; the verifier refuses a node that is unconditional without being entitled to it.
4. **Empty clauses.** Rows marked "one verified cut with EMPTY clause": the cut rule applied to that cut says that some
   type with g > 0 is present, and there is none. The cut involves the root alone ("root-only cut": the hypotheses
   contradict balance and D ≥ 1 on S) or the root and the unconditional node p. `rempty.py` confirms by a float LP on D
   alone that each of these regions is empty (Evidence; the exact statement is the cut).
5. **Trust base.** `rverify.py` (exact integers), drat-trim, and the refereed statements listed in §0. Not trusted: the
   engine, the growth loop, CaDiCaL, floating point.
6. **What is NOT claimed.** Nothing about pairs that are not of minimum agreement among the non-sc pairs. Nothing about the
   supports of §6. The word-level runs of §5 are Evidence at the sizes stated, not proofs.

## 8. Reproduction

```
cd prover/lanes/LQR
python3 rverify.py certs/<name>.json <outdir> --log=<file.jsonl>     # one certificate: cuts, images, CNF, CaDiCaL, drat-trim
python3 rsum.py <idx> orbits                                          # orbits of colour pairs (sum scheme; rsum.pair_orbits(S, m, 'diag') for diag)
python3 rsum.py <idx> <d> <c2> <sec> scheme=diag export               # engine on the hand tree T(d,c2)
python3 rgrowsum.py <idx> <d> <c2> <sec> scheme=diag                  # growth loop from T(d,c2)
python3 rgrow1.py 17 1,1,0 - <sec>                                    # #17: growth from "p covers a (1,1)-row in colour 0", no hypothesis
python3 rwl.py certs/<name>.json <k> <count> <timeout> hyp            # word level at N = 6k
python3 rfinal.py                                                     # rebuild this file from the logs
```

Files: `rlist.py` (the 32 supports), `rtree.py` (trees, stabiliser), `rsum.py` (schemes, hypotheses, orbits), `rgrow.py`
(growth loop, checkpoint/resume), `rsumq.py` / `rgrowq.py` (queues), `rverify.py` (verifier), `rvq.py` (verification
queue), `rwl.py` (word-level encoder and brute-force checker), `rval.py` / `rnearq.py` / `rgrowval.py` (validation),
`rkill.py` / `rkillg.py` (kill tests), `rempty.py`, `rreport.py` / `rfinal.py` (this document), `dq.py` (engine, L-QD's
with one line patched), `dq_lqd_ff5e5f1f.py` (L-QD's engine as copied), `dqverify.py` (L-QD's verifier, used only as a
cross-check on three certificates), `certs/` (certificates).

## 9. Trade-offs, caps, and things not done

- **Time caps.** Hand trees were capped at 240–400 s per orientation, growth runs at 1,100 s per invocation (one or two
  resumed invocations where stated). "UNKNOWN" in §6 means the cap was reached, not that the instance is feasible.
- **One orientation.** For a region certified in the orientation (d,c2) the other orientation was not run. For the
  growth runs on #2, #10, #19 only the orientation (larger colour first) was tried.
- **Splits.** Only single-inequality splits found by quick probes (20–40 s) were used (#7). No systematic search for
  splits was made on #4, #10, #19.
- **Verifier cross-check.** L-QD's `dqverify.py` (md5 9aeef528eb8b1854402a98e4fd914064 at the time of copy) was run on three certificates
  only (`r15_diag_23_hand`, `r18_sum_45_hand`, `r46_diag_34_hand`): same variable counts, UNSAT, DRAT VERIFIED.
- **Word level.** Sampled, not exhaustive, and at N ≤ 144. The kill tests use one real family (the split family).
- **The 21 N2 supports** (§4b): hand trees with cap 240 s, one growth run per remaining region; no word-level validation for this group.
- **Process.** The lane was limited to one heavy process from 03:20 UTC; before that two were allowed. By mistakes in my job chaining, two or three of my jobs overlapped for parts of the session (see the lane report).
- **Engine patch.** `dq.py` line 495: `max(...)` over the nodes of a cut is taken over `[...] or [0]` (a cut with no node
  crashed the bookkeeping of symmetric images). No effect on any certificate: only integers are read from the engine.

## Appendix A. Node lists of the grown instances

Notation `abc>x`: the node "IF a row of (u,v,p)-type (a,b,c) exists, a word q covers one such row in colour x" (unconditional when (a,b,c) is the requirement type of p). The first nodes of each instance are p and the hand level 2; the grown nodes follow. The authoritative list is the `nodes` field of the certificate.

- `r1_diag_grow_10_out.json.gz`: p covers a (1,1)-row in colour 0; hand nodes: 222>3 333>2; grown nodes (51): 542>0 542>1 542>3 451>0 451>2 451>3 215>0 215>3 215>4 124>0 124>3 124>5 033>1 033>2 033>4 033>5 303>1 303>2 303>4 303>5 330>1 330>2 330>4 330>5 220>1 220>3 220>4 220>5 110>2 110>3 110>4 110>5 000>1 000>2 000>3 000>4 000>5 304>1 304>2 304>5 035>1 035>2 035>4 030>1 030>2 030>4 030>5 300>1 300>2 300>4 300>5
- `r1_diag_grow_30_out.json.gz`: p covers a (3,3)-row in colour 0; hand nodes: 111>2 222>1; grown nodes (44): 542>0 542>1 542>3 451>0 451>2 451>3 215>0 215>3 215>4 124>0 124>3 124>5 303>1 303>2 303>4 303>5 030>1 030>2 030>4 030>5 003>1 003>2 003>4 003>5 334>0 334>1 334>2 334>5 330>1 330>2 330>4 330>5 220>1 220>3 220>4 220>5 110>2 110>3 110>4 110>5 335>0 335>1 335>2 335>4
- `r2_diag_grow_20_out.json.gz`: p covers a (2,2)-row in colour 0; hand nodes: 111>3 111>4 333>1 333>4 444>1 444>3; grown nodes (64): 422>0 422>1 422>3 422>5 244>0 244>1 244>3 244>5 133>0 133>2 133>4 133>5 351>0 351>2 351>4 515>0 515>2 515>3 515>4 000>1 000>2 000>3 000>4 000>5 511>0 511>2 511>3 511>4 500>1 500>2 500>3 500>4 440>1 440>2 440>3 440>5 353>0 353>1 353>2 353>4 335>0 335>1 335>2 335>4 220>1 220>3 220>4 220>5 115>0 115>2 115>3 115>4 055>1 055>2 055>3 055>4 004>1 004>2 004>3 004>5 002>1 002>3 002>4 002>5
- `r7_diag_grow_52_out_44le04.json.gz`: p covers a (5,5)-row in colour 2; hand nodes: 111>3 111>4 333>1 333>4 444>1 444>3; grown nodes (69): 101>2 101>3 101>4 101>5 555>0 555>1 555>2 555>3 555>4 044>1 044>2 044>3 044>5 410>2 410>3 410>5 233>0 233>1 233>4 233>5 323>0 323>1 323>4 323>5 332>0 332>1 332>4 332>5 440>1 440>2 440>3 440>5 225>0 225>1 225>3 225>4 224>0 224>1 224>3 224>5 552>0 552>1 552>3 552>4 502>1 502>3 502>4 412>0 412>3 412>5 110>2 110>3 110>4 110>5 052>1 052>3 052>4 011>2 011>3 011>4 011>5 232>0 232>1 232>4 232>5 322>0 322>1 322>4 322>5
- `r10_diag_grow_50_out_33le34.json.gz`: p covers a (5,5)-row in colour 0; hand nodes: 111>3 111>4 333>1 333>4 444>1 444>3; grown nodes (68): 341>0 341>2 341>5 430>1 430>2 430>5 103>2 103>4 103>5 014>2 014>3 014>5 525>0 525>1 525>3 525>4 255>0 255>1 255>3 255>4 522>0 522>1 522>3 522>4 252>0 252>1 252>3 252>4 551>0 551>2 551>3 551>4 550>1 550>2 550>3 550>4 442>0 442>1 442>3 442>5 332>0 332>1 332>4 332>5 203>1 203>4 203>5 115>0 115>2 115>3 115>4 024>1 024>3 024>5 000>1 000>2 000>3 000>4 000>5 432>0 432>1 432>5 214>0 214>3 214>5 123>0 123>4 123>5
- `r12_diag_grow_30_out.json.gz`: p covers a (3,3)-row in colour 0; hand nodes: 111>2 222>1; grown nodes (62): 542>0 542>1 542>3 451>0 451>2 451>3 215>0 215>3 215>4 124>0 124>3 124>5 300>1 300>2 300>4 300>5 030>1 030>2 030>4 030>5 333>0 333>1 333>2 333>4 333>5 223>0 223>1 223>4 223>5 000>1 000>2 000>3 000>4 000>5 303>1 303>2 303>4 303>5 033>1 033>2 033>4 033>5 330>1 330>2 330>4 330>5 304>1 304>2 304>5 113>0 113>2 113>4 113>5 104>2 104>3 104>5 035>1 035>2 035>4 015>2 015>3 015>4
- `r12_diag_grow_32_out.json.gz`: p covers a (3,3)-row in colour 2; hand nodes: 000>1 111>0; grown nodes (114): 450>1 450>2 450>3 305>1 305>2 305>4 034>1 034>2 034>5 543>0 543>1 543>2 212>0 212>3 212>4 212>5 121>0 121>3 121>4 121>5 541>0 541>2 541>3 223>0 223>1 223>4 223>5 332>0 332>1 332>4 332>5 115>0 115>2 115>3 115>4 114>0 114>2 114>3 114>5 105>2 105>3 105>4 014>2 014>3 014>5 002>1 002>3 002>4 002>5 451>0 451>2 451>3 215>0 215>3 215>4 124>0 124>3 124>5 542>0 542>1 542>3 333>0 333>1 333>2 333>4 333>5 540>1 540>2 540>3 030>1 030>2 030>4 030>5 300>1 300>2 300>4 300>5 222>0 222>1 222>3 222>4 222>5 303>1 303>2 303>4 303>5 033>1 033>2 033>4 033>5 015>2 015>3 015>4 004>1 004>2 004>3 004>5 104>2 104>3 104>5 005>1 005>2 005>3 005>4 113>0 113>2 113>4 113>5 103>2 103>4 103>5 013>2 013>4 013>5
- `r16_diag_grow_10_out.json.gz`: p covers a (1,1)-row in colour 0; hand nodes: none; grown nodes (52): 543>0 543>1 543>2 325>0 325>1 325>4 452>0 452>1 452>3 234>0 234>1 234>5 111>0 111>2 111>3 111>4 111>5 450>1 450>2 450>3 202>1 202>3 202>4 202>5 034>1 034>2 034>5 110>2 110>3 110>4 110>5 011>2 011>3 011>4 011>5 000>1 000>2 000>3 000>4 000>5 001>2 001>3 001>4 001>5 101>2 101>3 101>4 101>5 100>2 100>3 100>4 100>5
- `r17_g1_110_free_out.json.gz`: p covers a (1,1)-row in colour 0; hand nodes: none; grown nodes (49): 452>0 452>1 452>3 543>0 543>1 543>2 325>0 325>1 325>4 234>0 234>1 234>5 110>2 110>3 110>4 110>5 305>1 305>2 305>4 204>1 204>3 204>5 101>2 101>3 101>4 101>5 020>1 020>3 020>4 020>5 011>2 011>3 011>4 011>5 111>0 111>2 111>3 111>4 111>5 540>1 540>2 540>3 033>1 033>2 033>4 033>5 031>2 031>4 031>5
- `r20_diag_grow_54_out.json.gz`: p covers a (5,5)-row in colour 4; hand nodes: 000>2 000>3 222>0 222>3 333>0 333>2; grown nodes (74): 555>0 555>1 555>2 555>3 555>4 313>0 313>2 313>4 313>5 122>0 122>3 122>4 122>5 400>1 400>2 400>3 400>5 040>1 040>2 040>3 040>5 231>0 231>4 231>5 442>0 442>1 442>3 442>5 331>0 331>2 331>4 331>5 221>0 221>3 221>4 221>5 133>0 133>2 133>4 133>5 004>1 004>2 004>3 004>5 104>2 104>3 104>5 224>0 224>1 224>3 224>5 554>0 554>1 554>2 554>3 445>0 445>1 445>2 445>3 212>0 212>3 212>4 212>5 014>2 014>3 014>5 404>1 404>2 404>3 404>5 044>1 044>2 044>3 044>5
- `r27_diag_grow_54_out.json.gz`: p covers a (5,5)-row in colour 4; hand nodes: 111>2 111>3 222>1 222>3 333>1 333>2; grown nodes (75): 555>0 555>1 555>2 555>3 555>4 320>1 320>4 320>5 202>1 202>3 202>4 202>5 033>1 033>2 033>4 033>5 411>0 411>2 411>3 411>5 141>0 141>2 141>3 141>5 114>0 114>2 114>3 114>5 442>0 442>1 442>3 442>5 445>0 445>1 445>2 445>3 443>0 443>1 443>2 443>5 330>1 330>2 330>4 330>5 224>0 224>1 224>3 224>5 504>1 504>2 504>3 230>1 230>4 230>5 554>0 554>1 554>2 554>3 303>1 303>2 303>4 303>5 054>1 054>2 054>3 022>1 022>3 022>4 022>5 014>2 014>3 014>5 104>2 104>3 104>5
- `r33_diag_grow_10_out.json.gz`: p covers a (1,1)-row in colour 0; hand nodes: none; grown nodes (55): 452>0 452>1 452>3 543>0 543>1 543>2 325>0 325>1 325>4 234>0 234>1 234>5 111>0 111>2 111>3 111>4 111>5 110>2 110>3 110>4 110>5 540>1 540>2 540>3 305>1 305>2 305>4 204>1 204>3 204>5 101>2 101>3 101>4 101>5 033>1 033>2 033>4 033>5 020>1 020>3 020>4 020>5 011>2 011>3 011>4 011>5 001>2 001>3 001>4 001>5 000>1 000>2 000>3 000>4 000>5
- `r47_diag_grow_51_out.json.gz`: p covers a (5,5)-row in colour 1; hand nodes: 222>3 222>4 333>2 333>4 444>2 444>3; grown nodes (80): 555>0 555>1 555>2 555>3 555>4 033>1 033>2 033>4 033>5 320>1 320>4 320>5 202>1 202>3 202>4 202>5 414>0 414>2 414>3 414>5 144>0 144>2 144>3 144>5 441>0 441>2 441>3 441>5 112>0 112>3 112>4 112>5 220>1 220>3 220>4 220>5 303>1 303>2 303>4 303>5 115>0 115>2 115>3 115>4 331>0 331>2 331>4 331>5 231>0 231>4 231>5 551>0 551>2 551>3 551>4 401>2 401>3 401>5 102>3 102>4 102>5 041>2 041>3 041>5 022>1 022>3 022>4 022>5 013>2 013>4 013>5 501>2 501>3 501>4 230>1 230>4 230>5 051>2 051>3 051>4
- `r50_diag_grow_53_out.json.gz`: p covers a (5,5)-row in colour 3; hand nodes: 111>2 111>4 222>1 222>4 444>1 444>2; grown nodes (83): 555>0 555>1 555>2 555>3 555>4 404>1 404>2 404>3 404>5 022>1 022>3 022>4 022>5 240>1 240>3 240>5 311>0 311>2 311>4 311>5 131>0 131>2 131>4 131>5 113>0 113>2 113>4 113>5 332>0 332>1 332>4 332>5 440>1 440>2 440>3 440>5 220>1 220>3 220>4 220>5 044>1 044>2 044>3 044>5 223>0 223>1 223>4 223>5 103>2 103>4 103>5 335>0 335>1 335>2 335>4 313>0 313>2 313>4 313>5 133>0 133>2 133>4 133>5 503>1 503>2 503>4 053>1 053>2 053>4 553>0 553>1 553>2 553>4 202>1 202>3 202>4 202>5 032>1 032>4 032>5 013>2 013>4 013>5
- `r52_diag_grow_51_out.json.gz`: p covers a (5,5)-row in colour 1; hand nodes: 222>3 222>4 333>2 333>4 444>2 444>3; grown nodes (91): 555>0 555>1 555>2 555>3 555>4 404>1 404>2 404>3 404>5 033>1 033>2 033>4 033>5 340>1 340>2 340>5 212>0 212>3 212>4 212>5 122>0 122>3 122>4 122>5 221>0 221>3 221>4 221>5 440>1 440>2 440>3 440>5 330>1 330>2 330>4 330>5 044>1 044>2 044>3 044>5 113>0 113>2 113>4 113>5 331>0 331>2 331>4 331>5 115>0 115>2 115>3 115>4 551>0 551>2 551>3 551>4 501>2 501>3 501>4 303>1 303>2 303>4 303>5 211>0 211>3 211>4 211>5 201>3 201>4 201>5 121>0 121>3 121>4 121>5 111>0 111>2 111>3 111>4 111>5 103>2 103>4 103>5 051>2 051>3 051>4 021>3 021>4 021>5 013>2 013>4 013>5
- `r11_diag_grow_50_out.json.gz`: p covers a (5,5)-row in colour 0; hand nodes: 111>3 111>4 333>1 333>4 444>1 444>3; grown nodes (71): 555>0 555>1 555>2 555>3 555>4 424>0 424>1 424>3 424>5 233>0 233>1 233>4 233>5 342>0 342>1 342>5 101>2 101>3 101>4 101>5 011>2 011>3 011>4 011>5 110>2 110>3 110>4 110>5 442>0 442>1 442>3 442>5 340>1 340>2 340>5 332>0 332>1 332>4 332>5 004>1 004>2 004>3 004>5 550>1 550>2 550>3 550>4 120>3 120>4 120>5 023>1 023>4 023>5 005>1 005>2 005>3 005>4 210>3 210>4 210>5 203>1 203>4 203>5 100>2 100>3 100>4 100>5 010>2 010>3 010>4 010>5
- `r14_diag_grow_54_out.json.gz`: p covers a (5,5)-row in colour 4; hand nodes: 000>1 000>2 111>0 111>2 222>0 222>1; grown nodes (77): 555>0 555>1 555>2 555>3 555>4 232>0 232>1 232>4 232>5 311>0 311>2 311>4 311>5 123>0 123>4 123>5 040>1 040>2 040>3 040>5 400>1 400>2 400>3 400>5 441>0 441>2 441>3 441>5 322>0 322>1 322>4 322>5 004>1 004>2 004>3 004>5 114>0 114>2 114>3 114>5 554>0 554>1 554>2 554>3 445>0 445>1 445>2 445>3 223>0 223>1 223>4 223>5 213>0 213>4 213>5 131>0 131>2 131>4 131>5 034>1 034>2 034>5 304>1 304>2 304>5 113>0 113>2 113>4 113>5 404>1 404>2 404>3 404>5 044>1 044>2 044>3 044>5
- `r26_diag_grow_51_out.json`: p covers a (5,5)-row in colour 1; hand nodes: 222>3 222>4 333>2 333>4 444>2 444>3; grown nodes (81): 555>0 555>1 555>2 555>3 555>4 404>1 404>2 404>3 404>5 033>1 033>2 033>4 033>5 340>1 340>2 340>5 212>0 212>3 212>4 212>5 122>0 122>3 122>4 122>5 221>0 221>3 221>4 221>5 440>1 440>2 440>3 440>5 341>0 341>2 341>5 330>1 330>2 330>4 330>5 115>0 115>2 115>3 115>4 114>0 114>2 114>3 114>5 113>0 113>2 113>4 113>5 501>2 501>3 501>4 021>3 021>4 021>5 551>0 551>2 551>3 551>4 201>3 201>4 201>5 103>2 103>4 103>5 051>2 051>3 051>4 014>2 014>3 014>5 211>0 211>3 211>4 211>5 121>0 121>3 121>4 121>5
- `r29_diag_grow_51_out.json.gz`: p covers a (5,5)-row in colour 1; hand nodes: 222>3 222>4 333>2 333>4 444>2 444>3; grown nodes (76): 555>0 555>1 555>2 555>3 555>4 303>1 303>2 303>4 303>5 044>1 044>2 044>3 044>5 430>1 430>2 430>5 212>0 212>3 212>4 212>5 122>0 122>3 122>4 122>5 221>0 221>3 221>4 221>5 431>0 431>2 431>5 113>0 113>2 113>4 113>5 115>0 115>2 115>3 115>4 440>1 440>2 440>3 440>5 330>1 330>2 330>4 330>5 551>0 551>2 551>3 551>4 340>1 340>2 340>5 201>3 201>4 201>5 051>2 051>3 051>4 021>3 021>4 021>5 014>2 014>3 014>5 501>2 501>3 501>4 114>0 114>2 114>3 114>5 104>2 104>3 104>5
- `r29_diag_grow_53_out.json.gz`: p covers a (5,5)-row in colour 3; hand nodes: 111>2 111>4 222>1 222>4 444>1 444>2; grown nodes (74): 555>0 555>1 555>2 555>3 555>4 101>2 101>3 101>4 101>5 022>1 022>3 022>4 022>5 434>0 434>1 434>2 434>5 210>3 210>4 210>5 443>0 443>1 443>2 443>5 344>0 344>1 344>2 344>5 332>0 332>1 332>4 332>5 220>1 220>3 220>4 220>5 011>2 011>3 011>4 011>5 213>0 213>4 213>5 120>3 120>4 120>5 335>0 335>1 335>2 335>4 503>1 503>2 503>4 553>0 553>1 553>2 553>4 202>1 202>3 202>4 202>5 110>2 110>3 110>4 110>5 053>1 053>2 053>4 301>2 301>4 301>5 043>1 043>2 043>5
- `r37_diag_grow_54_out.json.gz`: p covers a (5,5)-row in colour 4; hand nodes: 111>2 111>3 222>1 222>3 333>1 333>2; grown nodes (80): 555>0 555>1 555>2 555>3 555>4 303>1 303>2 303>4 303>5 022>1 022>3 022>4 022>5 230>1 230>4 230>5 411>0 411>2 411>3 411>5 141>0 141>2 141>3 141>5 114>0 114>2 114>3 114>5 442>0 442>1 442>3 442>5 033>1 033>2 033>4 033>5 330>1 330>2 330>4 330>5 220>1 220>3 220>4 220>5 224>0 224>1 224>3 224>5 445>0 445>1 445>2 445>3 144>0 144>2 144>3 144>5 554>0 554>1 554>2 554>3 202>1 202>3 202>4 202>5 054>1 054>2 054>3 014>2 014>3 014>5 504>1 504>2 504>3 414>0 414>2 414>3 414>5 104>2 104>3 104>5
- `r38_diag_grow_51_out.json.gz`: p covers a (5,5)-row in colour 1; hand nodes: 222>3 222>4 333>2 333>4 444>2 444>3; grown nodes (80): 555>0 555>1 555>2 555>3 555>4 022>1 022>3 022>4 022>5 404>1 404>2 404>3 404>5 240>1 240>3 240>5 313>0 313>2 313>4 313>5 133>0 133>2 133>4 133>5 331>0 331>2 331>4 331>5 440>1 440>2 440>3 440>5 220>1 220>3 220>4 220>5 202>1 202>3 202>4 202>5 114>0 114>2 114>3 114>5 441>0 441>2 441>3 441>5 115>0 115>2 115>3 115>4 311>0 311>2 311>4 311>5 551>0 551>2 551>3 551>4 051>2 051>3 051>4 044>1 044>2 044>3 044>5 031>2 031>4 031>5 501>2 501>3 501>4 104>2 104>3 104>5 131>0 131>2 131>4 131>5
- `r42_diag_grow_51_out.json.gz`: p covers a (5,5)-row in colour 1; hand nodes: 222>3 222>4 333>2 333>4 444>2 444>3; grown nodes (86): 555>0 555>1 555>2 555>3 555>4 033>1 033>2 033>4 033>5 404>1 404>2 404>3 404>5 340>1 340>2 340>5 122>0 122>3 122>4 122>5 212>0 212>3 212>4 212>5 221>0 221>3 221>4 221>5 441>0 441>2 441>3 441>5 330>1 330>2 330>4 330>5 113>0 113>2 113>4 113>5 115>0 115>2 115>3 115>4 114>0 114>2 114>3 114>5 551>0 551>2 551>3 551>4 303>1 303>2 303>4 303>5 201>3 201>4 201>5 051>2 051>3 051>4 501>2 501>3 501>4 440>1 440>2 440>3 440>5 104>2 104>3 104>5 021>3 021>4 021>5 014>2 014>3 014>5 211>0 211>3 211>4 211>5 121>0 121>3 121>4 121>5
- `r44_diag_grow_52_out.json.gz`: p covers a (5,5)-row in colour 2; hand nodes: 111>3 111>4 333>1 333>4 444>1 444>3; grown nodes (78): 555>0 555>1 555>2 555>3 555>4 410>2 410>3 410>5 101>2 101>3 101>4 101>5 044>1 044>2 044>3 044>5 323>0 323>1 323>4 323>5 233>0 233>1 233>4 233>5 332>0 332>1 332>4 332>5 221>0 221>3 221>4 221>5 224>0 224>1 224>3 224>5 225>0 225>1 225>3 225>4 442>0 442>1 442>3 442>5 142>0 142>3 142>5 200>1 200>3 200>4 200>5 552>0 552>1 552>3 552>4 502>1 502>3 502>4 302>1 302>4 302>5 112>0 112>3 112>4 112>5 052>1 052>3 052>4 032>1 032>4 032>5 024>1 024>3 024>5 010>2 010>3 010>4 010>5
- `r44_diag_grow_54_out.json.gz`: p covers a (5,5)-row in colour 4; hand nodes: 111>2 111>3 222>1 222>3 333>1 333>2; grown nodes (77): 555>0 555>1 555>2 555>3 555>4 022>1 022>3 022>4 022>5 230>1 230>4 230>5 411>0 411>2 411>3 411>5 303>1 303>2 303>4 303>5 141>0 141>2 141>3 141>5 114>0 114>2 114>3 114>5 443>0 443>1 443>2 443>5 330>1 330>2 330>4 330>5 202>1 202>3 202>4 202>5 104>2 104>3 104>5 445>0 445>1 445>2 445>3 324>0 324>1 324>5 554>0 554>1 554>2 554>3 504>1 504>2 504>3 320>1 320>4 320>5 054>1 054>2 054>3 043>1 043>2 043>5 033>1 033>2 033>4 033>5 014>2 014>3 014>5 224>0 224>1 224>3 224>5
