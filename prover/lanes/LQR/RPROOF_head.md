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
