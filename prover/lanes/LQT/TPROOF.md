# L-QT: soundness of the triangle rule inside the measure-coupled engine

Status: written by the lane (28 Nov 2026), **unrefereed**. Labels: Proved (hand proof written out here) / Certified (standard of
§5, resting on the proofs of this file and of `LQD/DPROOF.md`) / Evidence / Open.
Files: engine `dq.py` (copy of L-QD's engine with mixed rows), independent verifier `tqverify.py` (copy of L-QD's verifier with
mixed rows), bundle verifier `tqbundle.py`, cover verifier `tqcover.py`, certificates `certs/`, records `results_qt.jsonl`.

## 0. Setting, and what is taken from elsewhere

- Words are balanced maps w : [N] → [6], N = 6k, λ := k. A family Π is **RF** if there are no rows x, y, z and words p, q, s ∈ Π
  with {p(x), p(y), q(y), q(z), s(z), s(x)} = [6] (a rainbow hexagon). Π is **covering** if for every row x and colour c some
  w ∈ Π has w(x) = c.
- D_pq(a,b) = #{x : p(x) = a, q(x) = b}; agr(p,q) = Σ_a D_pq(a,a). A pair is **sc** if supp D_pq lies in one of the 20 masks
  B×B ∪ Bᶜ×Bᶜ, B×Bᶜ ∪ Bᶜ×B (|B| = 3).
- **Rule of record.** (u, v) is a non-sc pair of Π of minimum agreement among the non-sc pairs. Then any two words p, q ∈ Π
  satisfy sc(p,q) or agr(p,q) ≥ agr(u,v). S := supp D_uv, D := D_uv.
- A **cell** is an element s = (a,b) of S; its **row class** is {x : u(x) = a, v(x) = b}, which has D(s) ≥ 1 rows. For a set T of
  cells, "the rows of T" are the rows of these classes, and D(T) := Σ_{s ∈ T} D(s) is their number.

Taken from `LQD/DPROOF.md` (its §1–§3; the cut rule and Lemma 3.1 were refereed by REF_28 for the star instance):
instances and nodes (§1), Lemma 1.1 (the configuration exists in every covering family), facts F1–F5, the cut rule (§2),
images under automorphisms (§2b), the CNF and Lemma 3.1 / Theorem 3.2 (§3). This file extends them; nothing in them is
changed.

## 1. The triangle rule

Throughout, (g₁, c₁, g₂, c₂, g₃, c₃) is an ordering of the six colours and the **target** of the index i is
tgt(1) = 3, tgt(3) = 2, tgt(2) = 1.

**Lemma 1.1 (Lemma T of `LEAD_STAR/NOTE2.md`, re-derived).** Let Π be RF, x₁, x₂, x₃ rows and w₁, w₂, w₃ ∈ Π with
w_i(x_i) = c_i (i = 1, 2, 3) and w₁(x₃) = g₃, w₃(x₂) = g₂, w₂(x₁) = g₁. Then Π has a rainbow hexagon; so no such
rows and words exist.
*Proof.* Take (x, y, z) = (x₃, x₁, x₂) and (p, q, s) = (w₁, w₂, w₃) in the definition:
p(x) = w₁(x₃) = g₃, p(y) = w₁(x₁) = c₁, q(y) = w₂(x₁) = g₁, q(z) = w₂(x₂) = c₂, s(z) = w₃(x₂) = g₂, s(x) = w₃(x₃) = c₃.
These are the six colours. (Nothing has to be assumed about distinctness: x₁ = x₃ would give c₁ = w₁(x₁) = g₃, x₁ = x₂ would
give g₁ = c₂, x₂ = x₃ would give g₂ = c₃; w₁ = w₂ would give c₁ = g₁ at x₁, w₂ = w₃ gives c₂ = g₂ at x₂, w₁ = w₃ gives
g₃ = c₃ at x₃. All are impossible, so the hypotheses force three distinct rows and three distinct words.) ∎

**Lemma 1.2 (averaged form).** Let Π be RF, T₁, T₂, T₃ non-empty sets of rows (they need not be disjoint), and for
i = 1, 2, 3 let W_i : T_i → Π be any map with W_i(x)(x) = c_i. Put, with j = tgt(i),

    ε_i(x) := #{y ∈ T_j : W_i(x)(y) ≠ g_j} / |T_j|        (x ∈ T_i).

Then avg_{T₁} ε₁ + avg_{T₂} ε₂ + avg_{T₃} ε₃ ≥ 1.
*Proof.* Choose (x₁, x₂, x₃) uniformly in T₁ × T₂ × T₃. By Lemma 1.1 at least one of the events
E₁ = [W₁(x₁)(x₃) ≠ g₃], E₃ = [W₃(x₃)(x₂) ≠ g₂], E₂ = [W₂(x₂)(x₁) ≠ g₁] occurs. E₁ depends on (x₁, x₃) only, which is uniform on
T₁ × T₃, so P(E₁) = avg_{x₁ ∈ T₁} ε₁(x₁); likewise P(E₃) = avg ε₃, P(E₂) = avg ε₂. The union bound gives the claim. ∎

**Corollary 1.3 (threshold form; the triangle rule).** Let Π be RF, T₁, T₂, T₃ non-empty sets of rows such that every row of
T_i is covered in colour c_i (some word of Π shows c_i there), and let **α₁, α₂, α₃ > 0** be reals with **α₁ + α₂ + α₃ ≤ 1**.
Then there are an index i and a row x ∈ T_i such that **every** word w ∈ Π with w(x) = c_i satisfies

    #{y ∈ T_j : w(y) ≠ g_j} ≥ α_i · |T_j|,        j = tgt(i).

*Proof.* Otherwise for every i and every x ∈ T_i there is W_i(x) ∈ Π with W_i(x)(x) = c_i and ε_i(x) < α_i (such a word exists:
either no word covers (x, c_i), which is excluded, or one of the covering words violates the inequality). Then
avg ε_i < α_i for each i (T_i is non-empty), and the sum of the three averages is < α₁ + α₂ + α₃ ≤ 1, against Lemma 1.2. ∎

**Remarks (answers to the questions of the task).**
1. *The weights must have sum ≤ 1.* The proof gives nothing for sum > 1, and the statement is then false for some weight
   vectors: on covering split families (`val_sem.py`, `val_wrong_vectors.out`) the conclusion fails for (0.51, 0.51, 0.51)
   in 184 of 18 000 trials, for (0.7, 0.7, 0.7) in 589 and for (1, 1, 1) in 4 114. The inequality of Lemma 1.2 is tight
   (smallest sum exactly 1.000000 in 80 640 evaluations). For vectors with sum between 1 and 1.5 no counterexample was
   found in split families (there the minima m_i(x) are almost always 0, 1/2 or 1), and no proof exists either, so they
   are not admitted. The task statement calls a weight vector "with sum < 1" wrong; it is the other way round: sum < 1 is
   valid but weaker than sum = 1, sum > 1 is not justified. `tqbundle.py` rejects every sum > 1.
2. *Overlapping or equal classes* are allowed in Lemma 1.2 and Corollary 1.3: the proof never uses disjointness. If a row
   y lies in T_i ∩ T_j (j = tgt(i)) then W_i(y)(y) = c_i ≠ g_j, so that pair counts as a failure in ε_i(y); this only makes
   ε_i larger and the rule weaker there, never unsound.
3. *c_i may be the colour that u or v shows on T_i.* Then u (or v) itself is one of the covering words; the statement is
   still true. The instance of §3 must then admit w = u (or w = v), and it does: a coverage node introduces a word that is
   not assumed distinct from any other word (DPROOF §1); for w = u the pair (u, w) has a diagonal support (sc), the pair
   (v, w) has agr(v, w) = agr(u, v), and no RF clause on (u, v, w) can fail because supp D_uw has no off-diagonal cell.
   `val_wu.py` checks this on the engine: instances that only w = u (resp. w = v) can satisfy come out FEASIBLE.
4. *Weights are positive* (correction of REF_30 to NOTE3, adopted here). With α_i = 0 the conclusion is true for the index i
   whatever the family is ("every word differs on at least 0 rows"), so the statement carries no information, and the sharper
   reading "some i with α_i > 0 has such a row" is false in general. In the certificates of §3 all three instances must be
   refuted, so a zero weight could only be used if the instance "w covers a row of T_i in colour c_i" were infeasible by
   itself, which is an ordinary certificate of DPROOF and needs no triangle. `tqbundle.py` rejects a zero weight.
5. Covering is used only for the cells (x, c_i), x ∈ T_i. RF is used only through Lemma 1.1.
6. The rule is a statement about all rows of three classes. It is not a configuration with a bounded number of covered
   rows, so the padding lemma (L-QB) does not apply to it.

## 2. Mixed rows: instances, the extended cut rule, and what UNSAT proves

### 2.1 Instances with mixed rows
An instance in the sense of DPROOF §1 may carry in addition a list of **mixed rows**. A mixed row is r = (n_r, a_r, b_r):
a node n_r ≠ root, integers a_r(τ) for the types τ ∈ [6]^{W_n} of that node with (τ_u, τ_v) ∈ S, and integers b_r(s), s ∈ S.
It stands for the statement

    M_r :    Σ_τ a_r(τ) · μ_{n_r}(τ)  −  Σ_{s ∈ S} b_r(s) · D(s)   ≥   0 .

M_r is a **hypothesis of the instance**, exactly like the linear hypotheses on D: it is an assumption about the words of
the node n_r (through their joint row-type measure) and is part of the statement that an UNSAT answer proves (Theorem 2.3).
It is homogeneous in (μ, D), so it does not involve N.

### 2.2 The extended cut rule
Let X be a set of nodes. A cut has the multipliers of DPROOF §2 and, in addition, an integer **θ_r ≥ 0** for every mixed row.
Let X⁺ := X ∪ {n_r : θ_r > 0}. Define g_n(τ), g_0(s), c_λ, Z as in DPROOF §2 with two additional terms:

    g_n(τ)  gets   + Σ_{r : n_r = n} θ_r · a_r(τ),            g_0(s)  gets   − Σ_r θ_r · b_r(s).

(g_n is defined for the root, the nodes of X⁺ and the parents of nodes of X.) Side conditions unchanged:
c_λ ≥ 0; Z > 0 or c_λ > 0; g_0(s) ≤ 0 for every s ∈ S.

> **Extended cut rule.** Assume that all nodes of X⁺ and their ancestors exist, that the hypotheses on D with η_h > 0 hold, that
> agr(i,j) ≥ agr(u,v) for every pair with ω_{n,ij} > 0, and that M_r holds for every mixed row with θ_r > 0. Then there are a
> node n ≠ root and a type τ with (τ_u, τ_v) ∈ S, g_n(τ) > 0 and μ_n(τ) > 0.

*Proof.* Let Σ := Σ_n Σ_τ μ_n(τ) g_n(τ), over the root, X⁺ and the parents of nodes of X. Expand as in DPROOF §2: the α-terms
cancel by F1, the β, γ, y terms give λ c_λ by F2, the ζ, z terms are ≥ Z by F3, the ω-terms are ≥ 0, the η-terms are
≥ λ Σ η_h κ_h (inside c_λ). The new terms contribute

    Σ_r θ_r · ( Σ_τ a_r(τ) μ_{n_r}(τ) − Σ_s b_r(s) D(s) )  ≥  0

because θ_r ≥ 0 and M_r holds when θ_r > 0 (the first sum is the part placed in g_{n_r}, the second the part placed in g_0;
D vanishes outside S). Hence Σ ≥ λ c_λ + Z > 0. The root contributes Σ_s D(s) g_0(s) ≤ 0. So some n ≠ root and τ have
μ_n(τ) g_n(τ) > 0, and μ_n(τ) > 0 forces (τ_u, τ_v) ∈ S. ∎

**Clause.** As in DPROOF §2, with the trigger literals of X⁺:

    ⋁_{n ≠ root, g_n(τ) > 0, (τ_u,τ_v) ∈ S} A_n(τ)  ∨  ⋁_{ω > 0} ¬G_ij  ∨  ⋁_{m ∈ anc(X⁺), m conditional} ¬Trig_m  ∨  ⋁_{η_i > 0, i guarded} ¬H_i .

There is no literal for a mixed row: it is an unguarded hypothesis.

**Images under automorphisms.** An automorphism h of an instance with mixed rows must, in addition to DPROOF §2b, permute
the mixed rows: the row with node nm(n_r), coefficients a_r∘h⁻¹ on types and b_r∘h⁻¹ on cells is again a mixed row, of
index rm(r). The image of a cut carries θ′_{rm(r)} = θ_r, and then g′_{nm(n)}(hτ) = g_n(τ) as before. As in DPROOF the verifier
does not rely on this: it checks that h is such an automorphism, relabels the multipliers and verifies every image as an
ordinary cut.

### 2.3 What an UNSAT answer proves
The CNF is the one of DPROOF §3 (clauses 1–6); only the cut clauses change (rule above).

**Lemma 2.2.** Let a configuration of words be chosen in a covering RF family as in Lemma 1.1 of DPROOF, and suppose that M_r
holds for every mixed row whose node n_r exists. Then the truth assignment of DPROOF §3 satisfies every clause.
*Proof.* Clauses 1–4 and 6 do not involve mixed rows (DPROOF Lemma 3.1). Cut clauses: if all nodes of anc(X⁺) exist, then
every mixed row with θ_r > 0 has an existing node, so M_r holds and the extended cut rule gives a true literal A_n(τ), unless
a guard with ω > 0 is false (then ¬G_ij is true) or a guarded fact with η_i > 0 fails (then ¬H_i is true). If some node of
anc(X⁺) does not exist, a minimal non-existing one is conditional with a false trigger, and its literal ¬Trig is in the
clause. ∎

**Theorem 2.3.** If the CNF of an instance (S, minagr = on, hyps, nodes, mixed rows) is unsatisfiable, then for every N the
following is impossible: a covering RF family Π of balanced N-words, a pair (u, v) ∈ Π with supp D_uv = S that satisfies
the rule of record and whose matrix D_uv satisfies the hypotheses, and a choice of the words of the configuration, made as
in Lemma 1.1 of DPROOF (each coverage word covering a row of its base type in its colour, words of one row group on one
row), for which every mixed row of an existing node holds.
*Proof.* Lemma 2.2 would give a satisfying assignment. ∎

Lemma 1.1 of DPROOF leaves the choice of the row z of a coverage node cov(P, σ, c) and of the word covering (z, c) free.
Theorem 2.3 therefore says: *in a family as above, for every admissible choice of rows and words, some mixed row of an
existing node fails.* This is the form used in §3.

## 3. Triangle certificates

**Definition.** A **triangle certificate** for a support S and a region R of D-space (given by linear hypotheses on D, the
`hyps` of the instances) consists of
- three classes T₁, T₂, T₃, each a non-empty set of cells of S;
- an ordering (g₁, c₁, g₂, c₂, g₃, c₃) of the six colours;
- integers **a₁, a₂, a₃ ≥ 1** and q > 0 with **a₁ + a₂ + a₃ ≤ q** (weights α_i = a_i / q, positive, sum ≤ 1);
- for every i ∈ {1, 2, 3} and every cell s ∈ T_i one instance I_{i,s} with support S, minagr = on, hypotheses R, whose node 1
  is the unconditional coverage node cov(root, s, c_i) (its new word is called w), whose only mixed row is

      M_{i} :    q · Σ_{τ = (a,b,x) : (a,b) ∈ T_j, x ≠ g_j} μ_1(τ)   −   a_i · Σ_{t ∈ T_j} D(t)   ≥   0,        j = tgt(i),

  and whose other nodes are arbitrary legal nodes (DPROOF §1), together with an UNSAT certificate of its CNF.

μ_1 is the measure of the node (u, v, w), so the first sum is the number of rows of T_j on which w ≠ g_j, and M_i says
"w differs from g_j on at least α_i · D(T_j) rows of T_j".

**Theorem 3.1 (what a triangle certificate proves).** If all instances of a triangle certificate are unsatisfiable, then for
every N there is no covering RF family Π of balanced N-words with a pair (u, v) such that supp D_uv = S, (u, v) satisfies the
rule of record, and D_uv lies in R.
*Proof.* Suppose Π, (u, v) exist. Let T_i also denote the set of rows of the classes of T_i; it is non-empty because D ≥ 1 on
S, and every row is covered in every colour. By Corollary 1.3 with α_i = a_i/q (sum ≤ 1) there are i and a row x ∈ T_i such
that every w ∈ Π with w(x) = c_i differs from g_j on at least α_i |T_j| rows of T_j, j = tgt(i). Let s ∈ T_i be the cell of x
and consider I_{i,s}. Choose its configuration as in Lemma 1.1 of DPROOF, taking for node 1 the row z := x (a row of type s)
and any word w ∈ Π with w(x) = c_i; if node 1 belongs to a row group of a join node, the other words of the group are
chosen on the same row x, as Lemma 1.1 prescribes; all other choices are arbitrary. Node 1 is unconditional, so it exists,
and for the chosen w

    Σ_{(a,b) ∈ T_j, x′ ≠ g_j} μ_1(a,b,x′) = #{y ∈ T_j : w(y) ≠ g_j} ≥ (a_i/q) |T_j| = (a_i/q) Σ_{t ∈ T_j} D(t),

which is M_i. So the configuration satisfies every mixed row, D_uv satisfies the hypotheses, and Theorem 2.3 is
contradicted. ∎

What is used of Π: covering of the cells (x, c_i) for the rows of the three classes (Corollary 1.3) and of the cells named by
the coverage nodes of the three or more instances; RF through Lemma 1.1 (on triples of words covering rows of the three
classes) and on triples of words inside one node; the rule of record on pairs of words inside one node.

**Region covers.** Let Stab(S) be the set of (π, sw), π ∈ S_6, sw ∈ {0, 1}, that map S to itself (cells transposed if sw = 1).
By Lemma 2.1 of `LQR/RPROOF_head.md` (renaming all words by π and exchanging the names u, v if sw = 1 gives a covering RF
family with a minimum-agreement non-sc pair of the same support and matrix D∘(π, sw)⁻¹), the following holds.

**Proposition 3.2.** Let R₁, …, R_m be regions of D-space, each excluded by a verified triangle certificate (Theorem 3.1) or
by a verified ordinary certificate with hypotheses R_l (Theorem 3.2 of DPROOF). If for every matrix D with support S and
line sums λ some image of D under Stab(S) lies in some R_l, then for every N no covering RF family has a minimum-agreement
non-sc pair (u, v) with supp D_uv = S. ∎

The covering statement "every D has an image in some R_l" is a hand argument for each support; it is written out with the
results (§6).

## 4. Why the rule is not affected by padding, and why hanging nodes under w is legitimate
- The mixed row compares a count over *all* rows of T_j with D(T_j). Padding a bounded configuration with pinned rows
  changes D(T_j) and not the count, so a padded adversary does not satisfy M_i with a fixed α_i > 0 unless its word differs
  from g_j on a positive fraction of the class. This is the reason the rule can exclude what bounded configurations cannot.
- Corollary 1.3 speaks about *every* word covering (x, c_i). In I_{i,s} the word w is one such word, chosen freely; any
  further coverage node below w (conditional on the presence of a (u,v,w)-type) is chosen after w as in Lemma 1.1 of DPROOF.
  Nothing more is needed.

## 5. Verification (`tqverify.py`, `tqbundle.py`, `tqcover.py`)

`tqverify.py` is L-QD's `dqverify.py` (no code shared with the engine) with these additions:
1. the mixed rows of the certificate are read and checked to be well formed (node ≠ root; types of that node over cells of
   S; cells of S; integers);
2. every cut may carry `theta` = [[r, θ_r]]; θ_r ≥ 0 is asserted; θ_r·a_r(τ) is added to g_{n_r}(τ) on all types,
   θ_r·b_r(s) is subtracted from g_0(s) before the test g_0 ≤ 0 on S; the nodes n_r with θ_r > 0 are added to the set of
   used nodes, so that the trigger literals of their conditional ancestors enter the clause;
3. every listed automorphism must permute the mixed rows (`rm`), checked on coefficients; images of cuts carry the
   relabelled θ and are verified from their integers like any other cut.
Everything else is unchanged: legality of the node list, RF / min-agreement / presence / requirement clauses rebuilt from
the definitions, every cut and every image re-derived in exact integer arithmetic, DIMACS, CaDiCaL with a DRAT proof,
drat-trim.

`tqbundle.py` verifies a triangle certificate (a JSON bundle naming the three or more instance certificates):
the colours are the six colours; a_i ≥ 1, q > 0, a₁ + a₂ + a₃ ≤ q; the classes are non-empty sets of cells of S; there is
exactly one instance for every (i, cell of T_i); each instance has the support, minagr = on and exactly the hypotheses of
the bundle, node 1 = cov(root, cell, c_i) unconditional, and its list of mixed rows is exactly the row M_i **recomputed from
the bundle data** (so a certificate with a weaker or different row is rejected); each instance passes `tqverify`.

**Certified** (for a triangle certificate) means: `tqbundle.py` prints `TRIANGLE CERTIFIED`, i.e. for each instance every cut
and every image is re-derived from integer multipliers, CaDiCaL prints `s UNSATISFIABLE`, drat-trim prints `s VERIFIED`, and
the clause count of the file equals the header; md5 of bundle, instance certificates and CNFs are recorded in
`results_qt.jsonl`. The trust base is: this file and DPROOF, `tqverify.py`, `tqbundle.py`, Python integers, drat-trim.
The engine and CaDiCaL are not trusted.

`tqcover.py` checks the bookkeeping of a cover (§6): every listed region has a certified bundle or certificate whose
hypotheses are exactly the region's hypotheses. It does not check that the regions cover D-space; that is the hand
argument of §6.

## 6. Instances used, covers, and exact statements

All certificates are in `certs/`; the records (md5 of bundle, instance certificates and CNFs, headers, clause counts, verdicts)
are in `results_qt.jsonl`, the last record of a file being the one of record. A statement below is **Certified** when
`tqbundle.py` (for a cover: `tqcover.py`) reports every instance `s UNSATISFIABLE` / `s VERIFIED` with header = clause count.

### 6.1 Designs of the one-word instances
- **`one`**: root and node 1 = (u, v, w) only. RF on (u, v, w); rule of record on (u, w) and (v, w).
- **`sub`**: `one` plus conditional words below w. If node 1 is cov(root, (g,g), c): for every colour g′ ∉ {g, c} with
  (g′,g′) ∈ S and every colour c₃ ∉ {g′, g, c}, the node cov(node 1, (g′,g′,g′), c₃) with trigger "a row of (u,v,w)-type
  (g′,g′,g′) exists" (a word q covering one such row in colour c₃). RF on every triple inside a node, rule of record on every
  pair inside a node. For the 4-leaf star with centre this is root + w + 12 conditional nodes. (L-QD's star design is the
  subset g′, c₃ ∈ {1..5}.)
In both designs the mixed row is on node 1 and all three classes are agreement classes A_g = cell (g, g).

### 6.2 The 4-leaf star with centre
S = {(0,0), (5,5)} ∪ {(l,l), (0,l), (l,0) : l = 1..4}. The line sums of D give D(l,0) = D(0,l) =: n_l, D(l,l) = λ − n_l,
D(5,5) = λ, D(0,0) = λ − n with n := n₁ + n₂ + n₃ + n₄, so D-space is {(n₁,…,n₄) : n_l ≥ 1, n < λ}.

*Symmetry used.* Every permutation π of the colours with π(0) = 0, π(5) = 5 maps S to S, so (π, 0) ∈ Stab(S). By Lemma 2.1
of `LQR/RPROOF_head.md` the family π∘Π is covering and RF, (π∘u, π∘v) is its minimum-agreement non-sc pair, its support is S
and its matrix has n′_{π(l)} = n_l. Choosing π so that the leaves are sorted, we may assume **n₁ ≤ n₂ ≤ n₃ ≤ n₄**; n is
unchanged. The hypotheses of the certificates are written for D(0,·) and, redundantly, for D(·,0).

*Regions.* R(lo, hi): n₁ ≤ n₂ ≤ n₃ ≤ n₄ and lo·λ ≤ 100·n ≤ hi·λ. "bal" adds 2n₁ ≥ n₄, "skew" adds n₄ ≥ 2n₁.

| region | colours (g₁,c₁,g₂,c₂,g₃,c₃) | classes | weights | designs of links 1, 2, 3 | bundle |
|---|---|---|---|---|---|
| R(0, 30) | (1,0,5,4,2,3) | A₁, A₅, A₂ | (70, 60, 70)/200 | one, one, one | `S4c_one_n00_30` |
| R(30, 33) | same | same | (71, 59, 70)/200 | one, one, one | `S4c_one_n30_33` |
| R(33, 34) | same | same | (71, 59, 70)/200 | one, one, one | `S4c_one_n33_34` |
| R(34, 35) | same | same | (71, 59, 70)/200 | one, one, one | `S4c_one_n34_35` |
| R(35, 50) | (4,0,5,1,2,3) | A₄, A₅, A₂ | (11, 5, 4)/20 | one, sub, sub | `S4c_sub_n35_50` |
| R(50, 60) | same | same | (13, 4, 3)/20 | one, sub, sub | `S4c_sub_n50_60` |
| R(60, 65) bal | same | same | (26, 9, 5)/40 | one, sub, sub | `S4c_sub_n60_65_bal` |
| R(60, 65) skew | same | same | (28, 7, 5)/40 | one, sub, sub | `S4c_sub_n60_65_skew` |

With colours (4,0,5,1,2,3) the three links are: link 1, a word covering an A₄-row in colour 0 against the class A₂ (colour 2);
link 3, a word covering an A₂-row in colour 3 against A₅; link 2, a word covering an A₅-row in colour 1 against A₄.

**Proposition 6.1 (Certified).** For every N, no covering RF family of balanced N-words has a minimum-agreement non-sc pair
(u, v) whose support is the 4-leaf star with centre (up to a renaming of the colours) and whose matrix has
**n ≤ 0.65 λ**, i.e. D(0,0) ≥ 0.35 λ, i.e. at most 1.3 λ = 13N/60 rows on which u and v differ.
*Proof.* Rename the leaves so that n₁ ≤ … ≤ n₄. The number 100 n / λ lies in (0, 65], hence in one of the closed intervals
[0,30], [30,33], [33,34], [34,35], [35,50], [50,60], [60,65]; in the last case 2n₁ ≥ n₄ or n₄ ≥ 2n₁. So D lies in one of
the eight regions, each excluded by Theorem 3.1. (Proposition 3.2 with these regions.) ∎

**Not covered: n > 0.65 λ.** The attempt on R(65, 70) failed on link 2 (the word covering an A₅-row in colour 1, design
`sub`): the instance is feasible for the engine at the symmetric point n_l = 0.175 λ with weight 0.20 (bal) and at
n = (0.128, 0.133, 0.184, 0.255) λ with weight 0.125 (skew), while link 1 alone needs weight 0.69 resp. 0.77 there.
REF_29's explicit words (N = 156, n = 25λ/26) realise the S4 design; that point lies in none of the eight regions
(`val_ref29.py`).

### 6.3 Near regions of other supports (design `one`, no renaming)
For a full-diagonal support S and θ = P/100 let R_S(P) := {D with support S : Σ_{a ≠ b} D(a,b) ≤ θ λ} (at most θλ rows where
u ≠ v). This region is defined without reference to a labelling, the certificate is for the support exactly as written,
and no symmetry is used. Each bundle has classes A_{g₁}, A_{g₂}, A_{g₃} and design `one` on all three links.
Supports are written as six rows of the 6 × 6 pattern (row = colour of u, column = colour of v).

| name | support S | P (θ = P/100) | colours (g₁,c₁,g₂,c₂,g₃,c₃) | weights | bundle |
|---|---|---|---|---|---|
| s8 | `11.1../111.../.11.../1..1../....1./.....1` | 55 | (0,1,2,3,4,5) | (72,97,71)/240 | `near_s8_d55` |
| s23 | `1111../111.../1.1.../1..1../....1./.....1` | 65 | (0,1,3,2,4,5) | (81,118,41)/240 | `near_s23_d65` |
| s55 | `11.11./111.../.11.../1..1../1...1./.....1` | 55 | (0,1,2,3,5,4) | (72,97,71)/240 | `near_s55_d55` |
| J3J3_03_30 | `1111../111.../111.../1..111/...111/...111` | 50 | (0,1,2,3,4,5) | (80,80,80)/240 | `near_J3J3_03_30_d50` |
| s27 | `1.11../.111../.11.../1..1../....11/....11` | 120 | (0,3,1,2,4,5) | (72,96,72)/240 | `near_s27_d120` |
| s34 | `1111../1111../1111../1..1../....11/....11` | 115 | (1,2,4,5,3,0) | (99,71,70)/240 | `near_s34_d115` |
| s30 | `11...1/11..1./..11../..11../.1..1./1....1` | 105 | (2,3,4,1,5,0) | (66,87,87)/240 | `near_s30_d105` |

(s8, s23, s55, s27, s34, s30 are the supports number 8, 23, 55, 27, 34, 30 of `LQD/classb_sample200.json`.) The same data
are in the `statement` field of each bundle. The validation bundle `np4_16_100` (NOTE3 §2 Step 5: the star with
n ≤ 0.16 λ and n₁, n₂ ≤ n₃, n₄; classes A₅, A₁, A₂; colours (5,4,1,3,2,0); weights (340,324,336)/1000) is certified as well.

**Proposition 6.2 (Certified, one statement per listed bundle).** For every N, no covering RF family of balanced N-words has a
minimum-agreement non-sc pair (u, v) with supp D_uv = S (exactly as written) and at most θλ = θN/6 rows on which u ≠ v.
*Proof.* Theorem 3.1 with R = R_S(P). ∎

### 6.4 Controls belonging to this file (details in the lane report)
- `val_sem.py`: Lemma 1.2 on real RF families (covering split families; L-QB's 100 non-covering families restricted to
  covered classes): no violation, minimum exactly 1.
- `cutsem_lp.py`: every tested cut clause, including those with θ_r > 0, is re-proved by an LP that does not use the
  multipliers; without the mixed row most of those clauses become invalid (the row is really used).
- `val_real.py`, `val_ref29.py`: configurations realised by explicit words stay FEASIBLE when a true mixed row is added,
  and every cut produced is true on the words (111 of them use the mixed row in the REF_29 run).
- `val_wu.py`: the instances admit w = u and w = v.
- `val_verifier.py`, `val_wrong_s4c.py`: bundles with weights of sum > 1, with a zero weight, with a mixed row that differs
  from the one recomputed from the bundle, or with tampered multipliers are rejected.

# Round 2 (28 Nov 2026, after REF_30 and the lead's round-2 request). Unrefereed.

## 7. Triangle certificates with thresholds linear in D

In §3 the threshold of link i is α_i · D(T_j) with a constant α_i. On a region of D-space this is wasteful: the constant must
exceed the worst case of the link over the whole region. The averaged inequality is a statement about one family, hence
about one matrix D, so the weights may depend on D.

**Definition.** A **linear-threshold triangle certificate** for (S, region R given by linear hypotheses) has classes, colours and
q > 0 as in §3, and for every link i ∈ {1, 2, 3} (j = tgt(i)) one of
- type C: an integer a_i ≥ 1; the form is L_i(D) := a_i · D(T_j);
- type L: integers ℓ_i(s), s ∈ S, with L_i(D) := Σ_s ℓ_i(s) D(s); integers m_i, M_i ≥ 1; a cell p_i ∈ S;
together with, for every i and every cell s of T_i, an UNSAT instance I_{i,s} as in §3 whose only mixed row is

    q · Σ_{τ = (a,b,x) : (a,b) ∈ T_j, x ≠ g_j} μ_1(τ)  −  L_i(D)  ≥  0 ,

and such that for **every real matrix D ≥ 0 on S with all line sums λ that satisfies the hypotheses of R**:
- (P) L_i(D) ≥ D(p_i) for every link of type L;
- (B) M_i · D(T_j) ≥ m_i · λ for every link of type L;
- (S) Σ_{i of type L} (M_i / m_i) · L_i(D) ≤ (q − Σ_{i of type C} a_i) · λ.

**Theorem 7.1.** If all instances of a linear-threshold triangle certificate are unsatisfiable, then for every N there is no
covering RF family with a pair (u, v) satisfying the rule of record, supp D_uv = S and D_uv ∈ R.
*Proof.* Let Π, (u, v) be such a family and D = D_uv; D is a positive integer matrix on S with line sums λ in R. Put
α_i := L_i(D) / (q · D(T_j)). For type C, α_i = a_i/q > 0. For type L, (P) gives L_i(D) ≥ D(p_i) ≥ 1, so α_i > 0, and (B) gives
α_i ≤ M_i L_i(D) / (q m_i λ). By (S), α₁ + α₂ + α₃ ≤ Σ_C a_i/q + (q − Σ_C a_i)/q = 1. Corollary 1.3 with these three numbers
gives i and a row x ∈ T_i such that every word w ∈ Π with w(x) = c_i differs from g_j on at least α_i · |T_j| = L_i(D)/q rows
of T_j; that is the mixed row of I_{i,s} for the cell s of x. The rest is the proof of Theorem 3.1. ∎

The certificates of §3 are the case "all three links of type C" (then (S) reads a₁ + a₂ + a₃ ≤ q).

**Exact check of (P), (B), (S)** (`tqbundle.check_linear`, `polyv.py`). With λ = 1 the set K of matrices D ≥ 0 on S with line sums 1
that satisfy the hypotheses is a bounded polytope (0 ≤ D ≤ 1), and (P), (B), (S) are linear inequalities in D. A linear
inequality holds on a bounded polytope iff it holds at its vertices. `polyv.vertices` enumerates the vertices exactly: every
vertex is the unique solution of the line-sum equalities together with d of the inequalities (D(s) ≥ 0, hypotheses) made
tight, d = |S| − rank of the equalities; all choices of d inequalities are tried and solved by Gaussian elimination over the
rationals, and the solutions that satisfy all inequalities are kept. The verifier evaluates (P), (B), (S) at every vertex in
rational arithmetic and rejects the bundle if one fails or if K has no vertex. (Real matrices of families have D ≥ 1 on S and
lie in the interior part of K; checking on all of K is stronger than needed.)

Implemented: verifier and one demonstration (`s4c_linear.py`): the star with centre, region n₁ ≤ … ≤ n₄, n ≤ 0.30 λ, thresholds
k_i · n / 100 rows with k = (100, 84, 100) (n = total leaf mass), bundle `S4c_linear_n00_30`, Certified; the same data with
n ≤ 0.33 λ is rejected by the vertex check of (S). With thresholds proportional to n the region is not larger than with
constant weights; a gain needs forms with different coefficients on different cells. That search was not done.

## 8. Existing-style certificates on the regions "two largest active diagonal cells"

This is L-QR's scheme "diag" (`LQR/RPROOF_head.md` §2a, Lemma 2.2, Proposition 2.3) applied to full-diagonal supports. No
mixed row and no triangle is involved; the instances are instances of DPROOF and are verified by `tqverify.py`.

Let S be a support with all six diagonal cells. A colour g is **pinned** if (g,g) is the only cell of S in row g and in column
g (then D(g,g) = λ for every D); otherwise g is **active**. Let Δ be the set of active colours; assume |Δ| ≥ 2. For an ordered
pair (d, c₂) of active colours:

> **H(d,c₂):** D(d,d) ≥ D(g,g) and D(c₂,c₂) ≥ D(g,g) for every g ∈ Δ ∖ {d, c₂}.
> **T(d,c₂):** p covers a row of class A_d in colour c₂ (node 1, unconditional); for every colour g ∉ {d, c₂} and every colour
> c₃ ∉ {d, c₂, g}: if a row with u = v = p = g exists, a word q covers one such row in colour c₃ (12 conditional nodes);
> possibly further conditional nodes cov(node 1, σ, c₃) added by `grow.py` (each is a legal conditional node of DPROOF §1).

**Lemma 8.1.** Every (π, sw) ∈ Stab(S) maps active colours to active colours.
*Proof.* (π, sw) maps the cells of S in row g and column g onto the cells of S in row π(g) and column π(g) (rows and columns
exchanged if sw = 1), so g is pinned iff π(g) is. ∎

**Proposition 8.2.** Suppose that for every orbit O of unordered pairs of active colours under Stab(S) there are {d, c₂} ∈ O and
an orientation (d, c₂) such that the CNF of T(d,c₂) with hypotheses H(d,c₂) is unsatisfiable (this includes the case of a
verified cut with empty clause, e.g. when H(d,c₂) contradicts the line sums). Then for every N no covering RF family has a
minimum-agreement non-sc pair (u, v) with supp D_uv = S.
*Proof.* Let Π, (u, v) be a counterexample and D = D_uv. Choose active colours d′, c₂′ carrying the two largest values of
D(g,g), g ∈ Δ (ties arbitrary); then H(d′,c₂′) holds, and it is symmetric in d′, c₂′. The orbit of {d′, c₂′} contains a certified
pair {d, c₂} = {π d′, π c₂′}, (π, sw) ∈ Stab(S). By Lemma 2.1 of RPROOF the family π∘Π has the minimum-agreement non-sc pair
(π∘u, π∘v) (exchanged if sw = 1) with support S and matrix D′, D′(πg, πg) = D(g,g). By Lemma 8.1, π permutes Δ, so D′
satisfies H(d,c₂) in either orientation. Theorem 3.2 of DPROOF for T(d,c₂) is contradicted. ∎

Pinned colours are left out of the comparison on purpose: their diagonal cells are always the largest, and a design based on
them is weak (for support 8 a word covering an A₄-row in colour 5 can be u with two rows exchanged).

Results: §9.

## 9. Supports excluded entirely by existing-style certificates (round 2)

All certificates of this section are plain instances of DPROOF (coverage nodes only, no mixed row, minimum-agreement rule on):
node 1 is unconditional (it exists by the covering condition), the other 12 nodes are conditional nodes cov(node 1, (g,g,g), c₃)
("if a row with u = v = p = g exists, some word has colour c₃ on one such row", again the covering condition). The statement
certified by each is Theorem 3.2 of DPROOF: *for every N, no covering RF family has a minimum-agreement non-sc pair (u, v) whose
matrix D = D_uv has support S and satisfies the hypotheses of the certificate.* Each file was checked by `tqverify.py` through
`tqcover.py` (CaDiCaL `s UNSATISFIABLE`, drat-trim `s VERIFIED`, number of clauses in the file = header) and a second time by
L-QR's verifier `rverify.py`, which shares no code with the engine or with `tqverify.py` (§9.4).

Notation for a support whose off-diagonal cells form a symmetric tree: if (a,b) ∈ S ⇔ (b,a) ∈ S and the graph of off-diagonal
cells is a forest, then D(a,b) = D(b,a) for every D with line sums λ (peel a leaf a with neighbour b: row a gives
D(a,a) + D(a,b) = λ, column a gives D(a,a) + D(b,a) = λ; remove a and repeat).

### 9.1 Support 8

S₈ = diagonal ∪ {(0,1),(1,0),(0,3),(3,0),(1,2),(2,1)} (off-diagonal graph: the path 2–1–0–3; colours 4, 5 pinned). Write
a = D(1,2) = D(2,1), b = D(0,3) = D(3,0), c = D(0,1) = D(1,0); then D(0,0) = λ−b−c, D(1,1) = λ−a−c, D(2,2) = λ−a,
D(3,3) = λ−b, and a, b, c > 0, b + c < λ, a + c < λ.

| region | hypotheses in the file | instance | file | md5 of the file | CNF header | md5 of the CNF | cuts |
|---|---|---|---|---|---|---|---|
| X | D(3,3) ≥ D(1,1) and D(2,2) ≥ D(0,0) | T(3,2) | `certs/s8_X_grow_32.json` | a3690afc298de32b8186c1829bd9cd58 | p cnf 6825 71043 | 2e8f7e646d4eefdcac121154dff240a9 | 2963 |
| Y | D(1,1) ≥ D(3,3) | T(2,1) | `certs/s8_Y_grow_21.json` | 2a920e1c9ecf671f78b3c0bcb1aac0f9 | p cnf 6927 76586 | ec7b07e8912d5e5cc40185044bb1134e | 4234 |

(T(d,c₂) as in §8: node 1 = "p covers a row of A_d in colour c₂", and the 12 conditional nodes. No node was added by growth.)
A second, independent and simpler certificate of the same proposition, with 4 nodes, no hypotheses and no cover argument, is in §9.6.
Cover file: `certs/s8_all.cover.json`; `tqcover.py` verdict ALL REGIONS CERTIFIED.

**Proposition 9.1 (Certified).** For every N, no covering RF family has a minimum-agreement non-sc pair (u, v) with
supp D_uv = S₈.

*Proof.* Let Π, (u, v) be such a family and pair, D = D_uv. Put Z = {D(0,0) ≥ D(2,2)}.
(i) X ∪ Y ∪ Z contains every D: if D ∉ Y and D ∉ Z then D(3,3) > D(1,1) and D(2,2) > D(0,0), so D ∈ X.
(ii) D ∈ X contradicts the certificate of X, D ∈ Y the certificate of Y (Theorem 3.2 of DPROOF).
(iii) D ∈ Z: let π = (0 1)(2 3) (π fixes 4 and 5). π maps S₈ onto itself: (0,1) ↔ (1,0), (0,3) ↔ (1,2), (3,0) ↔ (2,1), and the
diagonal onto itself; so (π, sw = 0) ∈ Stab(S₈). By Lemma 2.1 of RPROOF (renaming the colours of all words by π), the family
π∘Π is covering and RF, and (π∘u, π∘v) is a minimum-agreement non-sc pair of it, with matrix D′(πa, πb) = D(a,b), support
π(S₈) = S₈. Then D′(1,1) = D(0,0) ≥ D(2,2) = D′(3,3), i.e. D′ ∈ Y, which contradicts the certificate of Y. ∎

The symmetry used is the renaming of colours by π = (0 1)(2 3) only (no exchange of u and v); it is applied to the whole
family, so the hypothesis "global minimum-agreement non-sc pair" is preserved (Lemma 2.1 of RPROOF).

In the coordinates a, b, c: Y = {a + c ≤ b}, Z = {b + c ≤ a}, X = {|a − b| ≤ c}.

### 9.2 Support 23

S₂₃ = diagonal ∪ {(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(1,2)} (colours 4, 5 pinned; active colours 0, 1, 2, 3). The line sums
give D(0,1) = D(1,0) + D(1,2), D(2,0) = D(0,2) + D(1,2), D(3,0) = D(0,3), and D(0,0) = λ − D(0,1) − D(0,2) − D(0,3),
D(1,1) = λ − D(0,1), D(2,2) = λ − D(2,0), D(3,3) = λ − D(0,3).
Stab(S₂₃) = {id, (4 5)} × {id, ((1 2), sw = 1)} (computed by `diag_cover.stab`; ((1 2), sw = 1) means: rename by the
transposition (1 2) and exchange u and v). Orbits of unordered pairs of active colours: {0,1} ~ {0,2}; {0,3}; {1,2}; {1,3} ~ {2,3}.

| orbit | hypotheses H(d,c₂) | instance | file | md5 of the file | CNF header | md5 of the CNF | cuts | check |
|---|---|---|---|---|---|---|---|---|
| {0,1} ~ {0,2} | D(1,1), D(0,0) ≥ D(2,2), D(3,3) | T(1,0) | `certs/s23_diag_10.json` | b4b866299cacd34ce9cd2cff6112d991 | p cnf 2256 33443 | 127333fc3e480c94ead9f98de24693ec | 20 | empty clause from a verified cut |
| {0,3} | D(3,3), D(0,0) ≥ D(1,1), D(2,2) | T(3,0) | `certs/s23_diag_30.json` | 51bfee036b04ea9894af654babda71bf | p cnf 2256 33443 | e69292c346384917cb6b4ed0da297a3f | 20 | empty clause from a verified cut |
| {1,2} | D(2,2), D(1,1) ≥ D(0,0), D(3,3) | T(2,1) | `certs/s23_diag_21.json` | 7fc168964f0ca39c7d262cbe256c9d4e | p cnf 6893 66498 | bda66d107ac9fe317d6d5cb67cc255ba | 2665 | s UNSATISFIABLE / s VERIFIED |
| {1,3} ~ {2,3} | D(3,3), D(1,1) ≥ D(0,0), D(2,2) | T(3,1) | `certs/s23_diag_31.json` | 4ab5a8cfcec5ffb944b46e1e55b78f35 | p cnf 7096 68178 | 138584cc598f0fcdb4c692533a122801 | 2897 | s UNSATISFIABLE / s VERIFIED |

Cover file: `certs/s23_diag.cover.json`; `tqcover.py` verdict ALL REGIONS CERTIFIED.

**Proposition 9.2 (Certified).** For every N, no covering RF family has a minimum-agreement non-sc pair (u, v) with
supp D_uv = S₂₃.
*Proof.* Proposition 8.2: every orbit of unordered pairs of active colours has a certified oriented pair. Written out: let
{d′, c₂′} carry the two largest of D(0,0), D(1,1), D(2,2), D(3,3). If {d′,c₂′} is {0,1}, {0,3}, {1,2} or {1,3}, D satisfies the
hypotheses of the file of that row (H is symmetric in d, c₂). If it is {0,2} or {2,3}, rename by (1 2) and exchange u and v
(Lemma 2.1 of RPROOF, (π, sw) = ((1 2), 1) ∈ Stab(S₂₃)): the new matrix D′(π b, π a) = D(a,b) has support S₂₃, D′(g′,g′) =
D(πg′, πg′), so its two largest active diagonal cells are at {0,1} resp. {1,3}. ∎

The two regions with an empty-clause cut are empty, which can also be seen by hand (Proved): D(0,0) < D(3,3) always (because
D(0,1) + D(0,2) > 0), so D(0,0) is never ≥ D(3,3), which H(1,0) requires; and D(0,0) ≥ D(1,1) would need D(0,2) + D(0,3) ≤ 0,
which H(3,0) requires. For these two rows the file contains a cut whose clause is empty; `tqverify.py` verifies that cut by the
cut rule and then no SAT call is needed.

### 9.3 Support 55 (not excluded) and the 4-leaf star with centre

S₅₅ = diagonal ∪ {(0,1),(1,0),(1,2),(2,1),(0,3),(3,0),(0,4),(4,0)} (off-diagonal graph: the tree with edges 2–1, 1–0, 0–3, 0–4;
colour 5 pinned). a = D(0,1), e = D(1,2), b = D(0,3), c = D(0,4) (symmetric); D(0,0) = λ−a−b−c, D(1,1) = λ−a−e, D(2,2) = λ−e,
D(3,3) = λ−b, D(4,4) = λ−c. Stab(S₅₅) is generated by (3 4) and by sw. Seven orbits of unordered pairs of active colours
{0,1,2,3,4}. Four of them are certified (cover file `certs/s55_diag.cover.json`, ALL REGIONS CERTIFIED — but the cover is NOT
complete):

| orbit | instance | file | md5 of the file | check | region by hand |
|---|---|---|---|---|---|
| {0,1} | T(1,0) | `certs/s55_diag_10.json` | 822346d5e279298d368a5779b689ee0a | empty clause from a verified cut | empty: D(0,0) < D(3,3) |
| {0,2} | T(2,0) | `certs/s55_diag_20.json` | 79e0eda3015fc58d12039474d9ffd80f | empty clause from a verified cut | empty: D(0,0) < D(3,3) |
| {0,3} ~ {0,4} | T(3,0) | `certs/s55_diag_30.json` | 05cb72f951beec14be62cfdf21bea3e1 | empty clause from a verified cut | empty: D(0,0) < D(4,4) |
| {1,3} ~ {1,4} | T(3,1) | `certs/s55_diag_31.json` | 13d3dfe697a09cde1f08974a2f048e26 | empty clause from a verified cut | empty: D(1,1) < D(2,2) |

So these four certificates exclude nothing that was possible. The three orbits that carry all D are **open**:

* {1,2}: the region b ≥ a + e and c ≥ a + e;
* {2,3} ~ {2,4}: the region e ≤ c, b ≤ c, b ≤ a + e (and its image under (3 4));
* {3,4}: the region b ≤ e and c ≤ e.

What was tried on them is recorded in §9.5.


### 9.4 Verification and controls for §9.1–9.2

*Two verifiers.* (a) `tqverify.py` (the lane's copy of L-QD's verifier; for these files no mixed row is involved, so it does
what `dqverify.py` does). (b) L-QR's `rverify.py`, run unchanged from `LQR/` on the same six files (records in
`rverify_qt.jsonl`): it rebuilds the CNF from the definitions, verifies every stored cut and every automorphism image from the
integer multipliers, and runs CaDiCaL and drat-trim. Its CNF is not the same file as (a)'s (different clause bookkeeping), so
the two checks are separate solver runs:

| file | (b) header | (b) md5 of the CNF | (b) result |
|---|---|---|---|
| `s8_X_grow_32.json` | p cnf 6825 70107 | 6ad77849fef03e3613132c950f9916bd | s UNSATISFIABLE / s VERIFIED |
| `s8_Y_grow_21.json` | p cnf 6927 75650 | 175a3ccaa36a8e22d7e81407f2c17d7a | s UNSATISFIABLE / s VERIFIED |
| `s23_diag_21.json` | p cnf 6893 65562 | 26868eb458bb765a62f7726cd33f7fbf | s UNSATISFIABLE / s VERIFIED |
| `s23_diag_31.json` | p cnf 7096 67242 | 5647f5e721391b29f9757e5425a80636 | s UNSATISFIABLE / s VERIFIED |
| `s23_diag_10.json` | p cnf 2256 32506 | 29c7143150a0d7862492f96ea4e6df57 | infeasible by one verified cut with empty clause (cut on node 1) |
| `s23_diag_30.json` | p cnf 2256 32506 | e7612bd08f7846cb50a0b472444a61a1 | infeasible by one verified cut with empty clause (cut on node 1) |

*What is certified and what is not.* Certified: the two propositions, in the sense of the certificate standard (verified cuts,
`s UNSATISFIABLE`, `s VERIFIED`, clause count = header), relying on DPROOF §1–3 (cut rule and Theorem 3.2), on Lemma 2.1 of
RPROOF for the renaming, and on the hand arguments (i)–(iii) of 9.1 and of 9.2. Not checked by any program: that the listed
regions contain every D (this is the hand argument). Nothing here has been refereed.

*Controls (Evidence that the certificates do not prove too much).*
1. **L-QD's words for support 8, N = 36** (`LQD/words/classb_8_L1_N36.json`; D₀ with a = 1, b = 1, c = 4, λ = 6; they realise
   the depth-1 design L1). D₀ lies in region X (D(3,3) = 5 ≥ D(1,1) = 1, D(2,2) = 5 ≥ D(0,0) = 1) and not in Y. `val_s8words.py`:
   every cut of the X-certificate that involves only the root and node 1 and whose hypotheses hold at D₀ is true on the stored
   words (262 cuts and images); the depth-1 instance alone (root + node 1), with D fixed to D₀, is FEASIBLE for the engine. So
   the certificates do not exclude D₀ at depth 1; they are depth-2 certificates (all twelve conditional nodes are level 2).
2. **Semantic test of cut clauses** (`cutsem_lp.py`, independent of the multipliers): 150 sampled clauses of each support-8
   file and 75 of each of `s23_diag_21`, `s23_diag_31` are valid for the LP they are claimed from (maximum 0); with one literal
   of the clause released 79 and 92 of 150 (support 8), 33 and 37 of 75 (support 23) become invalid, so the test has teeth.
3. **Word-level cross-check at small N** (`val_wl.py`, using L-QD's encoder `wl.py`, which shares no code with the engine):
   for explicit integer matrices D in the region the whole 14-node configuration is searched for among words of length N:
   UNSAT for support 8 at N = 18 (X), 24 (Y), 36 (X twice, Y once) and for support 23 at N = 36 (three matrices); the same
   search with node 1 only is SAT every time. Further (`val_wl_sub.py`, X-certificate at D₀, N = 36): node 1 plus a single
   conditional node is SAT for 10 of the 12 conditional nodes (with the trigger row present in the model) and UNSAT for the two
   nodes ((4,4,4), colour 5) and ((5,5,5), colour 4); so the encoder is not vacuously unsatisfiable, and at this D and N the
   contradiction comes from the two pinned colours.


### 9.5 What was tried on the open regions (Evidence; nothing certified)

"FEASIBLE" means: the engine's coupled LP has a solution that satisfies all cuts found; it is a real-valued solution at the
level of row-type measures, not a family of words. "UNKNOWN" means: the time cap was reached with neither answer. Caps are wall
clock on a machine shared with three other lanes. D is given in fractions of λ.

**Support 55** (records `diag_cover.jsonl`, `two_l1.jsonl`).

| region | design | answer | data |
|---|---|---|---|
| {1,2} | T(2,1), 14 nodes | FEASIBLE (37 s) | |
| {1,2} | T(2,1) grown to 83 nodes | UNKNOWN at 700 s | last feasible D: a = 0.309, e = 0.025, b = c = 0.333, D(0,0) = 0.025 |
| {1,2} | T(1,2), 14 nodes; grown to 100 nodes | FEASIBLE (53 s); UNKNOWN at 700 s | a = 0.267, e = 0.067, b = c = 0.333, D(0,0) = 0.067 |
| {1,2} | two level-1 words (p₁ covers A₂ in colour 1, p₂ covers A₁ in colour 2), 12 hand nodes under each, 27 nodes | FEASIBLE (126 s) | a = 0.2857, e = 0.00095, b = 0.2867, c = 0.4267, D(0,0) = 0.00095 |
| {2,3} | T(3,2), 14 nodes | UNKNOWN at 700 s (3786 cuts) and again at 1500 s (5851 cuts) | no feasible point and no proof |
| {3,4} | T(4,3), 14 nodes; grown to 87 nodes | FEASIBLE (38 s); UNKNOWN at 900 s | a = 0.184, e = 0.632, b = 0.632, c = 0.046, D(0,0) = 0.138 |
| {3,4} | two level-1 words (A₄ in colour 3, A₃ in colour 4), 27 nodes | FEASIBLE (78 s) | a = 0.174, e = 0.565, b = 0.043, c = 0.565, D(0,0) = 0.217 |

Reading (not a proof): in region {1,2} the feasible points run into the corner D(0,0) → 0, D(1,2) → 0, where the support
degenerates to the 3-leaf star 0–{1,3,4} without centre plus pinned colours; in region {3,4} they sit at two heavy
transposition pairs. Support 55 has one pinned colour only, and the mechanism of §9.6 (two pinned colours) is not available.

**4-leaf star with centre, S4c** (leaves sorted n₁ ≤ n₂ ≤ n₃ ≤ n₄ by renaming, n = n₁+…+n₄ = λ − D(0,0); records `diag_cover.jsonl`,
`s4c_diag_map.jsonl`, `s4c_centre.jsonl`). Stab(S4c) contains all permutations of the leaves, so there are two orbits of pairs of
active colours: {0,l} (the region is empty: D(0,0) ≥ D(l′,l′) would need n_{l′} ≥ n; certificate `certs/S4c_diag_10.json`, md5
addd10e0d54d40e5e651efc529fca212, empty clause from a verified cut) and {l,l′}, whose region is all of D-space after sorting.

| region | design | answer | feasible D: D(0,0); (n₁,n₂,n₃,n₄) |
|---|---|---|---|
| all D | T(2,1), 14 nodes | FEASIBLE (3 s) | 0.067; (0.067, 0.267, 0.267, 0.333) |
| all D | T(2,1) grown to 92 nodes | UNKNOWN at 900 s | |
| n ≤ 0.35 | T(2,1), 14 nodes | FEASIBLE (16 s) | 0.65; (0.018, 0.111, 0.111, 0.111) |
| 0.35 ≤ n ≤ 0.50 | same | FEASIBLE (21 s) | 0.50; (0.034, 0.155, 0.155, 0.155) |
| 0.50 ≤ n ≤ 0.65 | same | FEASIBLE (21 s) | 0.35; (0.034, 0.205, 0.205, 0.205) |
| 0.65 ≤ n ≤ 0.75 | same | FEASIBLE (20 s) | 0.25; (0.027, 0.241, 0.241, 0.241) |
| 0.75 ≤ n ≤ 0.85 | same | FEASIBLE (28 s) | 0.15; (0.056, 0.262, 0.262, 0.269) |
| 0.85 ≤ n | same | FEASIBLE (42 s) | 0.143; (0.214, 0.214, 0.214, 0.214) |
| 0.65 ≤ n | five level-1 words p_c, c = 1..5, each covering a (0,0)-row in colour c; conditional nodes grown from the LP solution, 30 per round | FEASIBLE at 6, 36, 66, 96, 126, 156 nodes (149 s in all; stopped after six rounds) | 0.2; (0.2,0.2,0.2,0.2) — 0.35; (0.15,0.15,0.175,0.175) — 0.125; (0.0625,0.125,0.125,0.5625) — 0.273; (0.182, 0.182, 0.182, 0.182) |
| 0.95 ≤ n | same, 40 per round | FEASIBLE at 6, 46, 86 nodes; UNKNOWN at 126 nodes (700 s cap, 17100 cuts) | 0.05; (0.2375 ×4) — 0.038; (0.038,0.038,0.038,0.846) — 0.05; (0.125,0.159,0.287,0.379) |
| 0.95 ≤ n | one word covering a (0,0)-row in colour 1, resp. 4, resp. 5, with 12 hand conditional nodes | FEASIBLE (6 s, 29 s, 14 s) | 0.05; (0.062,0.062,0.062,0.765) — 0.05; (0.05,0.05,0.425,0.425) — 0.05; (0.05,0.133,0.133,0.633) |

So the depth-2 design T(2,1) is feasible in every slice of n, including the slices n ≤ 0.65 λ that the triangle certificates
of §6.2 exclude; on the star only the triangle rule has excluded anything so far, and the region 0.65 λ < n < λ stays open.

### 9.6 The 4-node design for supports with two pinned colours

Let S be a full-diagonal support with exactly two pinned colours a, b, and d, c₂ active colours. **T°(d,c₂)** is the instance
with node 1 = "p covers a row of A_d in colour c₂" (unconditional) and the two conditional nodes cov(node 1, (a,a,a), b) and
cov(node 1, (b,b,b), a): "if p has colour a on a row of A_a, some word has colour b on one such row", and the same with a, b
exchanged. It is T(d,c₂) with ten conditional nodes removed, hence a legal instance, and Proposition 8.2 applies to it verbatim.

**Proposition 9.3 (Certified; second proof of Proposition 9.1).** The instance T°(3,2) on S₈ **without any hypothesis on D** is
unsatisfiable: `certs/s8_small_32_none.json`, md5 f3fd89d12ac2713d60fc12059f294ebb, 4 nodes, 800 cuts; `tqverify.py`: p cnf 1136
12834, CNF md5 810eff435d3549bb47b08760946859e5, s UNSATISFIABLE, s VERIFIED; `rverify.py`: p cnf 1136 12618, CNF md5
b97b51508cc4f345f0e9ce4c17eacb1c, s UNSATISFIABLE, s VERIFIED. By Theorem 3.2 of DPROOF, for every N no covering RF family has
a minimum-agreement non-sc pair with support S₈. No region, no cover argument and no renaming is used.

Controls for this file (Evidence): L-QD's N = 36 words: the depth-1 instance at D₀ is FEASIBLE and the 170 cuts that involve
only the root and node 1 are true on the words; `cutsem_lp.py`: 75 sampled clauses valid, 30 of 75 invalid with one literal
released; word level (`val_wl.py`): the 4-node configuration is UNSAT at N = 36 for three matrices (one in each of X, Y, Z) and at
N = 60 for D = (a, b, c) = (8, 8, 1), λ = 10, while node 1 alone is SAT each time and node 1 plus either single conditional node
is SAT at N = 60 (`val_wl_sub.py`; the word p then avoids the pinned colour on its own block). With the other level-1 choice
T°(2,1) and no hypothesis the instance is FEASIBLE (D: c = 0.556, a = b = 0.111), so the choice of level 1 matters.

Remark (not used in any proof): the choice (d, c₂) = (3, 2) is the one for which {d, c₂}, an off-diagonal cell {0,1} of S₈ and
the pinned pair {4,5} partition the six colours; a rainbow hexagon on (u, v, p) through the cells (3,2) of D_up, (0,1) of D_uv
would use (4,5) or (5,4) of D_vp, so RF forbids p from carrying colour 5 on A₄ and colour 4 on A₅. I did not turn this into a
hand proof.

**Covers by T° with the hypotheses H(d,c₂) of §8** (`small_cover.py`, records `small_cover.jsonl`; every file verified by
`tqverify.py` and by `rverify.py`, records `results_qt.jsonl`, `rverify_small.jsonl`). Sample-support numbers are those of
`LQD/classb_sample200.json`.

| support | orbit | instance | file | md5 of the file | header (tqverify) | header (rverify) | cuts | check |
|---|---|---|---|---|---|---|---|---|
| 8 | {0,1} | T°(1,0) | `certs/s8_small_10_diag.json` | 1e7df7bff7d00de840f9656b901c9e7d | p cnf 530 6378 | p cnf 530 6161 | 19 | empty clause from a verified cut (both verifiers) |
| 8 | {0,2} ~ {1,3} | T°(2,0) | `certs/s8_small_20_diag.json` | 4d884c662fc11aceba9181c39e1778be | p cnf 530 6378 | p cnf 530 6161 | 19 | empty clause from a verified cut (both verifiers) |
| 8 | {0,3} ~ {1,2} | T°(3,0) | `certs/s8_small_30_diag.json` | 9265d36be0388be61751921883988719 | p cnf 1298 16945 | p cnf 1298 16729 | 1621 | s UNSATISFIABLE / s VERIFIED (both verifiers) |
| 8 | {2,3} | T°(3,2) | `certs/s8_small_32_diag.json` | 89a69cb61f7d92287b3e6593d7cee983 | p cnf 1156 13369 | p cnf 1156 13153 | 901 | s UNSATISFIABLE / s VERIFIED (both verifiers) |
| 23 | {0,1} ~ {0,2} | T°(1,0) | `certs/s23_small_10_diag.json` | 2997d23bc438cd9655eb29cfbbb4bd8b | p cnf 536 6463 | p cnf 536 6246 | 20 | empty clause from a verified cut (both verifiers) |
| 23 | {0,3} | T°(3,0) | `certs/s23_small_30_diag.json` | 96da58a00de64079e1e33565248b87a3 | p cnf 536 6463 | p cnf 536 6246 | 20 | empty clause from a verified cut (both verifiers) |
| 23 | {1,2} | T°(2,1) | `certs/s23_small_21_diag.json` | 21dbebc78e48cdda5c862dddc91fec38 | p cnf 1222 12783 | p cnf 1222 12567 | 1131 | s UNSATISFIABLE / s VERIFIED (both verifiers) |
| 23 | {1,3} ~ {2,3} | T°(3,1) | `certs/s23_small_31_diag.json` | 9b234190916f1aa474aaf546ad1f6ced | p cnf 1212 12191 | p cnf 1212 11975 | 867 | s UNSATISFIABLE / s VERIFIED (both verifiers) |
| 21 | {0,1} ~ {0,2} | T°(1,0) | `certs/s21_small_10_diag.json` | 12906e7874355e6a27f895ed7e54bbb7 | p cnf 530 6378 | p cnf 530 6233 | 19 | empty clause from a verified cut (both verifiers) |
| 21 | {1,2} | T°(2,1) | `certs/s21_small_21_diag.json` | 893ed6d1a42fd7d7970d7a24691672e8 | p cnf 1210 13911 | p cnf 1210 13767 | 1753 | s UNSATISFIABLE / s VERIFIED (both verifiers) |
| 21 | {1,3} ~ {2,3} | T°(3,1) | `certs/s21_small_31_diag.json` | 18c944ff89ee555dfd8ef85898b2eb61 | p cnf 1134 12627 | p cnf 1134 12483 | 1342 | s UNSATISFIABLE / s VERIFIED (both verifiers) |
| 16 | {0,1} | T°(1,0) | `certs/s16_small_10_diag.json` | 14e990ca5580b3a2b293776e6f3c2ae8 | p cnf 542 6548 | p cnf 542 6331 | 21 | empty clause from a verified cut (both verifiers) |
| 16 | {0,2} ~ {0,3} | T°(2,0) | `certs/s16_small_20_diag.json` | 216f42f721ffaf625e36a3b20e0ccae5 | p cnf 542 6548 | p cnf 542 6331 | 21 | empty clause from a verified cut (both verifiers) |
| 16 | {1,2} ~ {1,3} | T°(2,1) | `certs/s16_small_21_diag.json` | 1d9c3cde78d43799400b90d44c5b87c1 | p cnf 1330 13606 | p cnf 1330 13390 | 1194 | s UNSATISFIABLE / s VERIFIED (both verifiers) |
| 16 | {2,3} | T°(3,2) | `certs/s16_small_32_diag.json` | 25b7461696a35db5d4b42ff059f2d67f | p cnf 1276 12664 | p cnf 1276 12448 | 884 | s UNSATISFIABLE / s VERIFIED (both verifiers) |
| 22 | {0,1} | T°(1,0) | `certs/s22_small_10_diag.json` | a7485be33b2f24449edec55a5aaff8a5 | p cnf 554 6718 | p cnf 554 6357 | 23 | empty clause from a verified cut (both verifiers) |
| 22 | {0,2} ~ {0,3} ~ {1,2} ~ {1,3} | T°(2,0) | `certs/s22_small_20_diag.json` | 004d477f7f29ce1ec8f516e52c949dfa | p cnf 1492 14621 | p cnf 1492 14261 | 658 | s UNSATISFIABLE / s VERIFIED (both verifiers) |
| 22 | {2,3} | T°(3,2) | `certs/s22_small_32_diag.json` | d28380a2437f3965cd4b18cde0b985f3 | p cnf 1522 17146 | p cnf 1522 16786 | 702 | s UNSATISFIABLE / s VERIFIED (both verifiers) |
| 5 | {0,1} ~ {0,2} ~ {0,3} | T°(1,0) | `certs/s5_small_10_diag.json` | cf99e272667afc1138e7d6758e3532ef | p cnf 530 6378 | p cnf 530 6161 | 19 | empty clause from a verified cut (both verifiers) |
| 5 | {1,2} ~ {1,3} ~ {2,3} | T°(2,1) | `certs/s5_small_21_diag.json` | c906c1109ebee6d51a3a290e600769be | p cnf 1168 13941 | p cnf 1168 13725 | 1007 | s UNSATISFIABLE / s VERIFIED (both verifiers) |

* Supports 8 and 23: all orbits certified again, independently of the 14-node files of §9.1–9.2.
* Supports 16, 22 and 5 (5 is the 3-leaf star with centre): all orbits certified. These three were already certified by L-QD
  with other depth-2 designs (LQD report), so this is a consistency check, not a new result.
* Support 21 (`1.11../111.../.11.../1..1../....1./.....1`): orbit {0,3} is FEASIBLE for T°(3,0) and T°(0,3) (D(0,2) = D(1,0) =
  0.714, D(2,1) = 0.857, a heavy 3-cycle), so T° does not close 21 (L-QD closed it with another design).
* Without hypotheses, none of T°(3,2), (2,3), (3,1), (1,3), (2,1), (1,2), (3,0), (0,3) is infeasible on S₂₃ (all FEASIBLE in
  about 1 s); support 23 needs the regions.

### 9.7 The lead's "transfer" test on the star with centre (Evidence)

Instance: S4c, the tree of L-QD's S4 certificate (`LQD/certs/starlem_51_1234_c2_hand_vcol.json`: p covers a (5,5)-row in
colour 1; six conditional nodes ((g,g,g), c₃), g ≠ c₃ ∈ {2,3,4}), its hypotheses (n₁ ≤ n₂, n₃, n₄) and D(0,0) ≤ θλ
(`transfer_s4c.py`, records `transfer.jsonl`). FEASIBLE for θ = 1/1000 (15 s), 1/200 (101 s), 1/50 (53 s). In the solutions the
mass of the required type (5,5,1) is D(0,0) (θ = 1/1000, 1/50) or D(0,0)/2 (θ = 1/200), all six conditional nodes are
triggered. At θ = 1/1000 and 1/50 the word p equals u or v on every row except a mass 2·D(0,0) (the types (5,5,1) and (1,1,5));
at θ = 1/200 the solution found is different (p differs from both u and v on about 0.86 λ of the leaf rows). Word level (L-QD's `wl.py`): with D(0,0) = 1 row the tree is
SAT for leaves (3,3,3,3), λ = 13, N = 78 (words stored in `transfer.jsonl`) and UNSAT for leaves (2,2,2,2), λ = 9; without the
centre row, leaves (2,2,2,2), λ = 8: UNSAT, in agreement with the S4 certificate. So a tree that ignores the centre rows does
not exclude any neighbourhood D(0,0) ≤ θλ of the dead star without centre.


## 10. Word-level family search through the perfect-matching form (round 3)

Everything in this section is at explicit N and an explicit integer table D. An UNSAT answer with a checked DRAT proof is a
theorem **at that N and D only**; nothing here is a statement for all N.

### 10.1 The matching form

For a set Π of words on a row set and rows x ≠ y let G(x,y) be the graph on the six colours with edge {a,b} (a ≠ b) iff some
w ∈ Π has {w(x), w(y)} = {a,b}.

**Fact 10.1.** Π contains a rainbow hexagon iff there are rows x, y, z and pairwise disjoint edges e₁ ∈ G(x,y), e₂ ∈ G(y,z),
e₃ ∈ G(z,x).
*Proof.* A rainbow hexagon is a 6-cycle x–p–y–q–z–s–x (rows x, y, z, words p, q, s) whose six edge colours p(x), p(y), q(y), q(z),
s(z), s(x) are pairwise distinct. Then {p(x),p(y)} ∈ G(x,y), {q(y),q(z)} ∈ G(y,z), {s(z),s(x)} ∈ G(z,x) are pairwise disjoint.
Conversely, disjoint e₁, e₂, e₃ come from words p, q, s with {p(x),p(y)} = e₁, {q(y),q(z)} = e₂, {s(z),s(x)} = e₃; the six
colours are distinct because the edges are disjoint 2-sets; then x, y, z are distinct (x = y would give p(x) = p(y), and so on)
and p, q, s are distinct (p = q would give the colour p(y) twice, and so on), so this is a 6-cycle with six colours. ∎
Three pairwise disjoint edges of K₆ form a perfect matching; there are 15 perfect matchings and 6 ways to distribute one over the
three pairs, hence 90 clauses per row triple. Brute-force test: `pm_fact.py` (3000 random families; the direct definition, with
rows and words not assumed distinct, and the matching form give the same set of row triples each time).

### 10.2 The encoder `fam.py` and what its answers prove

u = 0^λ 1^λ … 5^λ and v (laid out from D) are constants. Unknown: m balanced words (one-hot variables, exactly λ rows per
colour). For rows x < y and an edge e: G(x,y,e) is the constant TRUE if u or v realises e on (x,y), otherwise a variable with the
clauses "w_j realises e on (x,y) ⇒ G(x,y,e)" for every j. For every row triple, every perfect matching and every distribution:
¬(G(x,y,e₁) ∧ G(y,z,e₂) ∧ G(x,z,e₃)).

* If {u, v, w_1..w_m} is rainbow-free, setting every G variable to the true graph satisfies all clauses (Fact 10.1). So UNSAT
  ⇒ no such family with the demanded properties.
* In a model the G variables contain the true graph (they are only implied), and the hexagon clauses forbid a matching inside
  the model's G, hence inside the true graph: the decoded family is rainbow-free. Decoded words are in any case checked by
  `fam_bf.py` with two programs that do not use the CNF (direct definition; pair-support form).

Demands. "Full": every row and colour is taken by some word of the family. "Role": a list of demands (row x, colour c); demand
number i is met by the word w_i (w_i(x) = c); m = number of demands; words may coincide.

**Proposition 10.2.** Fix N and D. If the role instance of a demand set Q is unsatisfiable (variant F: no rule on pairs), then no
rainbow-free family of balanced words on N rows — with any number of words — contains two words with pair table D (laid out as
u, v) and, for every (x, c) ∈ Q, a word with colour c at row x. In particular no covering rainbow-free family contains a pair with
table D, laid out so that the rows of Q are as named.
*Proof.* From such a family pick for every demand one word meeting it; together with u, v this is a sub-family (possibly with
repeated words), still rainbow-free; with G the true graph it satisfies the CNF. ∎
Because the rows inside a class of (u,v) are interchangeable (a permutation of the rows of a class fixes u and v), "the first r
rows of the class" stands for "any r distinct rows of the class"; a covering family meets the demands for every choice of rows.

Symmetry breaking is used only where it is implied by taking the lexicographically least matrix under the symmetries that
remain: in "full" mode, rows inside a class sorted by w_1 (ties by w_2) and the words sorted lexicographically on their first 20
rows (a prefix of a lexicographic order); in role mode with named rows, none.

### 10.3 A hexagon lemma for two demands in different agreement classes (Proved)

Notation: A_g = rows with u = v = g.

**Lemma 10.3.** Let Π be rainbow-free, W, w, w′ ∈ Π, x and z rows, and put h = W(x), a = w(x), g = w(z), c = w′(z). If h, a, g, c
are pairwise distinct and {e, f} is the set of the two remaining colours, then no row y has {W(y), w′(y)} = {e, f}.
*Proof.* Otherwise W–x–w–z–w′–y–W is a 6-cycle with colours h, a, g, c and (in some order) e, f. ∎

**Corollary 10.4 (star with centre: leaves 1..4, centre colour 0, pinned colour 5).** Let x ∈ A_5 and z ∈ A_g for a leaf g; let
w(x) = a and w′(z) = c with a, c leaves, a, c, g pairwise distinct, and let l be the fourth leaf. If w(z) = g (w agrees with u at
z), then w′ has no cell {0, l} against u and none against v, that is:
w′ ∉ {0, l} on the rows of (0,l) and (l,0); w′ ≠ l on every row where u or v is 0; w′ ≠ 0 on A_l.
Hence at least n_l of the λ rows where w′ = l lie in agreement classes other than A_l (A_l has only λ − n_l rows).
The same holds with the roles of (x, 5, w) and (z, g, w′) exchanged: if w′(x) = 5 then w has no cell {0, l} against u, v.
*Proof.* Lemma 10.3 with W = u and with W = v (h = 5); then read off which rows could carry the cells (0,l), (l,0). ∎

So a word that covers a pinned row in a leaf colour a is "safe" at a row z ∈ A_g only if it takes there a colour for which
Lemma 10.3 does not apply with any covering word of z: that is 0, 5 or its own colour a (then {h,a,g′,c} is not four colours or
{e,f} is a pair of leaves, a cell that words close to u or v do not have). This is what the models show (§10.5).


### 10.4 Results (records: `fam_full.jsonl`, `fam_ladder.jsonl`, `fam_sets.jsonl`, `fam_rolecore.jsonl`, `fam_inv.jsonl`, `fam_nobal.jsonl`)

Notation: table (c; n₁,n₂,n₃,n₄) = centre size and leaf sizes, λ = c + Σn, N = 6λ. Demand sets: `C×` = every colour on every
centre row; `P×r` = every colour on r distinct rows of A_5; `Ag×r` = every colour on r distinct rows of A_g; no number = all
rows of the class. A row with all its colours demanded is called **complete**. Every UNSAT line: CaDiCaL `s UNSATISFIABLE`,
drat-trim `s VERIFIED`, clause count = header. Every SAT line: decoded words checked by `fam_bf.py` (balance, table, demands, two
hexagon programs). By Proposition 10.2 each UNSAT line of the second table is a theorem at that N and table, for families with
any number of words; the first table (bounded m) is Evidence only.

### FULL question (m further words, covering)

| N | table (c; leaves) | m | variant | verdict | solve s | header | CNF md5 | DRAT |
|---|---|---|---|---|---|---|---|---|
| 30 | 1; 1,1,1,1 | 5 | F | UNSAT | 0.6 | p cnf 14452 446038 | 9a41565e1f83f95a0c47ed08dc5f5de4 | s VERIFIED |
| 30 | 1; 1,1,1,1 | 5 | R | UNSAT | 0.8 | p cnf 19712 475278 | dbe5836711cbe6641af7c59078a837b7 | s VERIFIED |
| 30 | 1; 1,1,1,1 | 6 | F | UNSAT | 9.6 | p cnf 16151 461884 | df5af83c8fb9f47795bb1c5523aab15b | s VERIFIED |
| 30 | 1; 1,1,1,1 | 6 | R | UNSAT | 6.2 | p cnf 23252 502933 | 4f1f5cdaecb31a4670396c1eea133d2a | s VERIFIED |
| 30 | 1; 1,1,1,1 | 7 | F | UNSAT | 82.1 | p cnf 17850 477730 | ce24235365c8621e4dccde42fa30c0d4 | s VERIFIED |
| 30 | 1; 1,1,1,1 | 7 | R | UNSAT | 25.7 | p cnf 27055 532575 | 61079ff6d6f9c1eb54a83bd99032dd01 | s VERIFIED |
| 30 | 1; 1,1,1,1 | 8 | F | UNKNOWN | 300.1 |  |  |  |
| 30 | 1; 1,1,1,1 | 8 | R | UNSAT | 54.1 | p cnf 31121 564204 | 8ad21f3fe575092251c6c3d0d04dee42 | s VERIFIED |
| 78 | 1; 3,3,3,3 | 6 | F | UNSAT | 198.8 | p cnf 104927 7479372 | 5ea38f36ae0a7d8d4fc4896f52c95fee | s VERIFIED |
| 78 | 1; 3,3,3,3 | 6 | R | UNSAT | 153.1 | p cnf 143564 7615605 | 6b08f53858ab8978b0b6fefbe7e8371c | s VERIFIED |

### Demand sets, one role word per demand, variant F

| N | table (c; leaves) | demand set | role words | verdict | solve s | header | CNF md5 | DRAT / brute force |
|---|---|---|---|---|---|---|---|---|
| 30 | 1; 1,1,1,1 | A1×1,A2×1,A3×1 | 15 | SAT | 3.6 |  |  | words checked: True |
| 30 | 1; 1,1,1,1 | A1×1,A2×1,A3×1,A4×1 | 20 | SAT | 8.8 |  |  | words checked: True |
| 30 | 1; 1,1,1,1 | A1×2,A2×1 | 15 | SAT | 3.3 |  |  | words checked: True |
| 30 | 1; 1,1,1,1 | C×,A1×1,A2×1,A3×1,A4×1 | 25 | SAT | 10.6 |  |  | words checked: True |
| 30 | 1; 1,1,1,1 | C×,A1×2 | 15 | SAT | 7.7 |  |  | words checked: True |
| 30 | 1; 1,1,1,1 | C×,A1×2,A2×1 | 20 | UNSAT | 50.3 | p cnf 39576 674060 | 578644b8fbd9edf805de504ceb432421 | s VERIFIED |
| 30 | 1; 1,1,1,1 | C×,A1×2,A2×2 | 25 | UNSAT | 49.0 | p cnf 47976 751225 | 6912374b1a19c25b2818cfa24aaf2ce3 | s VERIFIED |
| 30 | 1; 1,1,1,1 | C×,A1×4 | 25 | SAT | 10.8 |  |  | words checked: True |
| 30 | 1; 1,1,1,1 | C×,P×1,A1×1 | 15 | SAT | 11.6 |  |  | words checked: True |
| 30 | 1; 1,1,1,1 | C×,P×1,A1×1,A2×1 | 20 | UNSAT | 19.4 | p cnf 39576 674060 | 0368ba44a6340f6d07285b4ad8eb882d | s VERIFIED |
| 30 | 1; 1,1,1,1 | C×,P×1,A1×1,A2×1,A3×1,A4×1 | 30 | UNSAT | 22.3 | p cnf 56376 828390 | ffa86c29ad729cea55b1c09dca837e82 | s VERIFIED |
| 30 | 1; 1,1,1,1 | C×,P×1,A1×2 | 20 | UNSAT | 25.7 | p cnf 39576 674060 | 53d9a31ba51ba65c1c4b4ea255ee956a | s VERIFIED |
| 30 | 1; 1,1,1,1 | C×,P×1,A1×4 | 30 | UNSAT | 23.6 | p cnf 56376 828390 | a1e9f32430e1bb18c13afec2806f2b0f | s VERIFIED |
| 30 | 1; 1,1,1,1 | C×,P×2 | 15 | SAT | 2.7 |  |  | words checked: True |
| 30 | 1; 1,1,1,1 | C×,P×2,A1×1 | 20 | UNSAT | 27.1 | p cnf 39576 674060 | 9cb644a8d019278f91c756a7162dbacc | s VERIFIED |
| 30 | 1; 1,1,1,1 | C×,P×2,A1×1,A2×1 | 25 | UNSAT | 27.2 | p cnf 47976 751225 | 541bcf91e10c9981a749c0e4097f3266 | s VERIFIED |
| 30 | 1; 1,1,1,1 | C×,P×2,A1×2 | 25 | UNSAT | 26.2 | p cnf 47976 751225 | 4cd82a8bdddbb507b15aa073349f80ef | s VERIFIED |
| 30 | 1; 1,1,1,1 | C×,P×5 | 30 | SAT | 10.3 |  |  | words checked: True |
| 30 | 1; 1,1,1,1 | C×,P×5,A1×1 | 35 | UNSAT | 31.7 | p cnf 64776 905555 | 5261c623db47eb44dffa8143383a20d9 | s VERIFIED |
| 30 | 1; 1,1,1,1 | P×,A1× | 45 | UNSAT | 41.0 | p cnf 81576 1059885 | a94e36dbade80bd5f129f55ac37048bd | s VERIFIED |
| 30 | 1; 1,1,1,1 | P×1,A1×1 | 10 | SAT | 0.8 |  |  | words checked: True |
| 30 | 1; 1,1,1,1 | P×1,A1×1,A2×1 | 15 | SAT | 8.6 |  |  | words checked: True |
| 30 | 1; 1,1,1,1 | P×1,A1×2 | 15 | SAT | 1.0 |  |  | words checked: True |
| 30 | 1; 1,1,1,1 | P×2,A1×1 | 15 | SAT | 8.5 |  |  | words checked: True |
| 30 | 1; 1,1,1,1 | P×2,A1×2 | 20 | UNSAT | 23.9 | p cnf 39576 674060 | 13ad9f0e5b8ca748f54f6a5f5491d7e9 | s VERIFIED |
| 30 | 1; 1,1,1,1 | P×5,A1×0 | 25 | SAT | 8.6 |  |  | words checked: True |
| 36 | 1; 1,1,1,2 | C×,P×1,A1×1 | 15 | SAT | 20.5 |  |  | words checked: True |
| 36 | 1; 1,1,1,2 | C×,P×1,A4×2 | 20 | SAT | 7.8 |  |  | words checked: True |
| 36 | 1; 1,1,1,2 | C×,P×2,A1×1 | 20 | UNSAT | 45.1 | p cnf 56171 1086580 | ca86e92ce63f14c9263eb9d4ea4c824b | s VERIFIED |
| 36 | 1; 1,1,1,2 | C×,P×2,A1×2 | 25 | UNSAT | 39.8 | p cnf 68051 1197575 | 3f6eb323fce0bc4ae5e46f2158428225 | s VERIFIED |
| 36 | 1; 1,1,1,2 | C×,P×2,A4×1 | 20 | SAT | 12.3 |  |  | words checked: True |
| 36 | 1; 1,1,1,2 | P×2,A1×1 | 15 | SAT | 11.4 |  |  | words checked: True |
| 36 | 1; 2,1,1,1 | C×,P×1,A1×1 | 15 | SAT | 16.7 |  |  | words checked: True |
| 36 | 1; 2,1,1,1 | C×,P×1,A1×2 | 20 | SAT | 11.6 |  |  | words checked: True |
| 36 | 1; 2,1,1,1 | C×,P×1,A2×2 | 20 | UNSAT | 28.4 | p cnf 56171 1086580 | db0cddf9399d73941e3a31e69027e101 | s VERIFIED |
| 36 | 1; 2,1,1,1 | C×,P×2,A1×1 | 20 | SAT | 6.5 |  |  | words checked: True |
| 36 | 1; 2,1,1,1 | C×,P×2,A1×2 | 25 | UNSAT | 74.8 | p cnf 68051 1197575 | 1ded21a55b6a673cf53c7a0accbf16a3 | s VERIFIED |
| 36 | 1; 2,1,1,1 | C×,P×2,A2×1 | 20 | UNSAT | 30.1 | p cnf 56171 1086580 | 7deb60a6b51ff101b042d6fd538e3d7c | s VERIFIED |
| 36 | 1; 2,1,1,1 | P×2,A1×1 | 15 | SAT | 1.8 |  |  | words checked: True |
| 36 | 1; 2,1,1,1 | P×2,A2×1 | 15 | SAT | 7.2 |  |  | words checked: True |
| 36 | 2; 1,1,1,1 | C×,P×1,A1×1 | 20 | SAT | 19.6 |  |  | words checked: True |
| 36 | 2; 1,1,1,1 | C×,P×1,A1×2 | 25 | UNSAT | 94.0 | p cnf 68096 1199825 | 380d0d9dfcddc9d3854d71c0334f2f74 | s VERIFIED |
| 36 | 2; 1,1,1,1 | C×,P×2,A1×1 | 25 | SAT | 13.2 |  |  | words checked: True |
| 36 | 2; 1,1,1,1 | C×,P×2,A1×2 | 30 | UNSAT | 203.4 | p cnf 79976 1311270 | e8226db868be4a77815bf729a78b49b1 | s VERIFIED |
| 36 | 2; 1,1,1,1 | C×,P×3,A1×1 | 30 | SAT | 51.2 |  |  | words checked: True |
| 36 | 2; 1,1,1,1 | P×1,A1×1,A2×1 | 15 | SAT | 9.7 |  |  | words checked: True |
| 36 | 2; 1,1,1,1 | P×2,A1×1 | 15 | SAT | 14.0 |  |  | words checked: True |
| 42 | 2; 1,1,1,2 | C×,P×1,A1×2 | 25 | UNSAT | 78.9 | p cnf 91671 1790575 | dc7a61166eac8b8162a8683e5f252bc3 | s VERIFIED |
| 42 | 2; 1,1,1,2 | C×,P×2,A1×1 | 25 | UNSAT | 138.9 | p cnf 91671 1790575 | 5b9fe260e5eedbbba347add3db60010a | s VERIFIED |
| 42 | 2; 1,1,1,2 | C×,P×3,A1×1 | 30 | UNSAT | 130.2 | p cnf 107631 1942050 | ca66eac614f46d6a2a9b1ff69d936407 | s VERIFIED |
| 42 | 2; 2,1,1,1 | C×,P×1,A1×3 | 30 | UNSAT | 146.3 | p cnf 107631 1942050 | b317c8592b123cf4d61240a1449fbea4 | s VERIFIED |
| 42 | 2; 2,1,1,1 | C×,P×2,A1×2 | 30 | UNSAT | 148.1 | p cnf 107631 1942050 | 8d6827e9c4a529fb9b28c5070612e0bb | s VERIFIED |
| 42 | 2; 2,1,1,1 | C×,P×3,A1×1 | 30 | SAT | 74.2 |  |  | words checked: True |
| 42 | 2; 2,1,1,1 | C×,P×3,A1×2 | 35 | UNSAT | 198.8 | p cnf 123591 2093525 | 79269d59a494bbf6a8ac888fc47161c0 | s VERIFIED |
| 42 | 2; 2,1,1,1 | C×,P×4,A1×1 | 35 | SAT | 62.2 |  |  | words checked: True |
| 42 | 3; 1,1,1,1 | C×,P×1,A1×2 | 30 | SAT | 212.7 |  |  | words checked: True |
| 42 | 3; 1,1,1,1 | C×,P×2,A1×1 | 30 | SAT | 86.1 |  |  | words checked: True |
| 42 | 3; 1,1,1,1 | C×,P×2,A1×2 | 35 | SAT | 72.5 |  |  | words checked: True |
| 42 | 3; 1,1,1,1 | C×,P×3,A1×1 | 35 | SAT | 32.5 |  |  | words checked: True |
| 42 | 3; 1,1,1,1 | C×,P×4,A1×1 | 40 | SAT | 144.1 |  |  | words checked: True |
| 48 | 1; 1,2,2,2 | C×,P×1,A1×2 | 20 | SAT | 40.1 |  |  | words checked: True |
| 48 | 1; 1,2,2,2 | C×,P×1,A2×2 | 20 | SAT | 23.1 |  |  | words checked: True |
| 48 | 1; 1,2,2,2 | C×,P×2,A1×1 | 20 | SAT | 18.4 |  |  | words checked: True |
| 48 | 1; 1,2,2,2 | C×,P×2,A1×2 | 25 | UNSAT | 155.0 | p cnf 118680 2541865 | 3276fed36ed89a9592f39b1758bc77c2 | s VERIFIED |
| 48 | 1; 1,2,2,2 | C×,P×2,A2×1 | 20 | SAT | 41.5 |  |  | words checked: True |
| 48 | 1; 1,2,2,2 | C×,P×2,A2×2 | 25 | UNSAT | 286.8 | p cnf 118680 2541865 | 2039ba0d78892fb646f01b17287efac6 | s VERIFIED |
| 48 | 1; 1,2,2,2 | P×2,A1×1 | 15 | SAT | 6.3 |  |  | words checked: True |
| 54 | 1; 1,1,1,5 | C×,P×2,A1×2 | 25 | UNSAT | 87.6 | p cnf 149240 3478985 | ef5755bb8722dbb57fead641835a77fe | s VERIFIED |
| 54 | 1; 1,2,2,3 | C×,P×2,A1×2 | 25 | UNSAT | 210.0 | p cnf 149235 3478735 | 9bdcaf0cbf28c8d0d7e7a89c0ce407a3 | s VERIFIED |
| 54 | 1; 2,2,2,2 | C×,P×2,A1×2 | 25 | SAT | 86.6 |  |  | words checked: True |
| 54 | 1; 2,2,2,2 | C×,P×2,A1×3 | 30 | UNSAT | 280.9 | p cnf 175154 3727950 | 01f074dc62a12baf2fac53748e5cac11 | s VERIFIED |
| 54 | 1; 2,2,2,2 | C×,P×3,A1×2 | 30 | UNSAT | 359.6 | p cnf 175154 3727950 | 96f7033d40a9eeb1d9e4239ddb3ff008 | s VERIFIED |
| 54 | 1; 2,2,2,2 | C×,P×3,A1×3 | 35 | UNSAT | 475.5 | p cnf 201074 3977215 | 68ad7bfd1641b4c83019bb2d24fe0ac2 | s VERIFIED |
| 60 | 2; 2,2,2,2 | C×,P×2,A1×2 | 30 | SAT | 168.4 |  |  | words checked: True |
| 78 | 1; 3,3,3,3 | C×,P×3,A1×3 | 35 | SAT | 296.2 |  |  | words checked: True |

### Row pairs (r5, r1): centre rows complete, r5 complete rows of A_5, r1 complete rows of A_g

| table (c; leaves) | lambda | g | n_g | min other leaf | n_g + min | SAT at | UNSAT at |
|---|---|---|---|---|---|---|---|
| 1; 1,1,1,1 | 5 | 1 | 1 | 1 | 2 | (1,1) | (1,2) (1,4) (2,1) (2,2) (5,1) |
| 1; 1,1,1,2 | 6 | 1 | 1 | 1 | 2 | (1,1) | (2,1) (2,2) |
| 1; 1,1,1,2 | 6 | 4 | 2 | 1 | 3 | (1,2) (2,1) |  |
| 1; 1,1,1,5 | 9 | 1 | 1 | 1 | 2 |  | (2,2) |
| 1; 1,2,2,2 | 8 | 1 | 1 | 2 | 3 | (1,2) (2,1) | (2,2) |
| 1; 1,2,2,2 | 8 | 2 | 2 | 1 | 3 | (1,2) (2,1) | (2,2) |
| 1; 1,2,2,3 | 9 | 1 | 1 | 2 | 3 |  | (2,2) |
| 1; 2,1,1,1 | 6 | 1 | 2 | 1 | 3 | (1,1) (1,2) (2,1) | (2,2) |
| 1; 2,1,1,1 | 6 | 2 | 1 | 1 | 2 |  | (1,2) (2,1) |
| 1; 2,2,2,2 | 9 | 1 | 2 | 2 | 4 | (2,2) | (2,3) (3,2) (3,3) |
| 1; 3,3,3,3 | 13 | 1 | 3 | 3 | 6 | (3,3) |  |
| 2; 1,1,1,1 | 6 | 1 | 1 | 1 | 2 | (1,1) (2,1) (3,1) | (1,2) (2,2) |
| 2; 1,1,1,2 | 7 | 1 | 1 | 1 | 2 |  | (1,2) (2,1) (3,1) |
| 2; 2,1,1,1 | 7 | 1 | 2 | 1 | 3 | (3,1) (4,1) | (1,3) (2,2) (3,2) |
| 2; 2,2,2,2 | 10 | 1 | 2 | 2 | 4 | (2,2) |  |
| 3; 1,1,1,1 | 7 | 1 | 1 | 1 | 2 | (1,2) (2,1) (2,2) (3,1) (4,1) |  |

centre-1 points: 30, of which contradict "UNSAT iff r5 + r1 > n_g + min": 0


### 10.5 The fitted law for centre size 1, and what was tested about its cause (Evidence)

**Fit.** For c = 1, on all 30 decided points of the form (C×, P×r₅, Ag×r₁) with r₅, r₁ ≥ 1:

    the demand set is contradictory  ⇔  r₅ + r₁ > n_g + min_{a ≠ g} n_a .

For c ≥ 2 the points are in the last table; no formula fits them (for example (2,1) is satisfiable at (2; 1,1,1,1) and
contradictory at (2; 1,1,1,2)).

**What the contradiction uses.** Rainbow-freeness and the balance of the role words; no rule on pairs (variant F). Balance is
needed: with unbalanced role words the set (C×, P×, A1×) (all rows of A_5 and A_1 complete, 50 words) is satisfiable at N = 30
(`fam_nobal.py`, words checked). The centre demands are needed at the threshold: at (1; 1,1,1,1) the sets (P×2, A1×1) and
(P×1, A1×2) are satisfiable without C× and contradictory with it.

**Tests by added constraints** (`fam_inv.py`; leaf rows of leaf l = the rows of the cells (0,l) and (l,0); "neutral on leaf l" =
on these rows the word takes only 0 or l, and takes l exactly n_l times, as u and v do).

| table | demand set | added constraint | verdict | check |
|---|---|---|---|---|
| 1; 1,1,1,1 | P×1 | N1 N2 N3 N4 | SAT | words checked: True |
| 1; 1,1,1,1 | P×1 | N1 N2 N3 N4 Z | UNSAT | s VERIFIED |
| 1; 1,1,1,1 | A1×1 | N1 N2 N3 N4 | SAT | words checked: True |
| 1; 1,1,1,1 | A1×1 | N1 N2 N3 N4 Z | UNSAT | s VERIFIED |
| 1; 1,1,1,1 | C×,P×1,A1×1 | N1 N2 N3 N4 | UNSAT | s VERIFIED |
| 1; 1,1,1,1 | C×,P×1,A1×1 | R1 R2 R3 R4 | SAT | words checked: True |
| 1; 1,1,1,1 | C×,P×1,A1×1 | N1 | UNSAT | s VERIFIED |
| 1; 1,1,1,1 | C×,P×1,A1×1 | N2 | UNSAT | s VERIFIED |
| 1; 1,1,1,1 | C×,P×1,A1×1 | N2 N3 N4 | UNSAT | s VERIFIED |
| 1; 1,1,1,1 | C×,P×1,A1×1 | N1 N2 | UNSAT | s VERIFIED |
| 1; 1,1,1,1 | C×,P×1,A1×1 | N3 N4 | UNSAT | s VERIFIED |
| 1; 1,1,1,1 | C×,P×1,A1×1 | N1 N3 N4 | UNSAT | s VERIFIED |
| 1; 1,1,1,1 | C×,P×1,A1×1 | N2@!c2 N3@!c3 N4@!c4 | SAT | words checked: True |
| 1; 1,1,1,1 | C×,P×1,A1×1 | N2@!c2 N3@!c3 N4@!c4 N1@c2 | UNSAT | s VERIFIED |
| 1; 1,1,1,1 | C×,P×1,A1×1 | N2@!c2 N3@!c3 N4@!c4 N1@c0 | SAT | words checked: True |
| 1; 1,1,1,1 | C×,P×1,A1×1 | N2@!c2 N3@!c3 N4@!c4 N1@c5 | SAT | words checked: True |
| 1; 1,1,1,1 | C×,P×1,A1×1 | N2 N3 N4@!c4 | UNSAT | s VERIFIED |
| 1; 1,1,1,1 | C×,P×1,A1×1 | N1@c2 N1@c3 N1@c4 | UNSAT | s VERIFIED |
| 1; 2,1,1,1 | C×,P×2,A1×1 | N2@!c2 N3@!c3 N4@!c4 | SAT | words checked: True |
| 1; 2,1,1,1 | C×,P×2,A1×1 | Q1le1@c2 Q1le1@c3 Q1le1@c4 | SAT | words checked: True |
| 1; 2,1,1,1 | C×,P×2,A1×1 | O2le0@c2 O3le0@c3 O4le0@c4 | UNSAT | s VERIFIED |
| 1; 2,1,1,1 | C×,P×2,A1×1 | Q1le1@c2 | SAT | words checked: True |
| 1; 2,1,1,1 | C×,P×2,A1×1 | O2le0@c2 | UNSAT | s VERIFIED |
| 1; 2,1,1,1 | C×,P×1,A1×2 | N2@!c2 N3@!c3 N4@!c4 | SAT | words checked: True |
| 1; 2,1,1,1 | C×,P×1,A1×2 | Q1le1@c2 Q1le1@c3 Q1le1@c4 | SAT | words checked: True |
| 1; 2,1,1,1 | C×,P×1,A1×2 | O2le0@c2 O3le0@c3 O4le0@c4 | SAT | words checked: True |
| 1; 2,1,1,1 | C×,P×1,A1×2 | Q1le1@c2 | SAT | words checked: True |
| 1; 2,1,1,1 | C×,P×1,A1×2 | O2le0@c2 | SAT | words checked: True |
| 1; 1,1,1,1 | C×,P×1,A1×1 | T1le1 | SAT | words checked: True |
| 1; 1,1,1,1 | C×,P×1,A1×1 | T1le2 | SAT | words checked: True |
| 1; 1,1,1,1 | C×,P×1 | T1le0 | SAT | words checked: True |
| 1; 1,1,1,1 | C×,P×1 | T1le1 | SAT | words checked: True |
| 1; 2,1,1,1 | C×,P×2,A1×1 | T1le2 | UNSAT | s VERIFIED |
| 1; 2,1,1,1 | C×,P×2,A1×1 | T1le3 | SAT | words checked: True |
| 1; 2,1,1,1 | C×,P×1,A1×2 | T1le2 | SAT | words checked: True |
| 1; 2,1,1,1 | C×,P×1,A1×2 | T1le3 | SAT | words checked: True |
| 1; 2,1,1,1 | C×,P×1,A1×1 | T1le1 | SAT | words checked: True |
| 1; 2,1,1,1 | C×,P×1,A1×1 | T1le2 | SAT | words checked: True |

Reading of the first block (N = 30): a single complete row is possible with all role words neutral on all leaves only by using
the centre row (`N1 N2 N3 N4` SAT, with `Z` = centre row kept at 0: UNSAT). At the boundary point (C×, P×1, A1×1): neutral on any
one leaf for all role words is contradictory; but "every role word neutral on every leaf except leaf g = 1 and the leaf of its
own colour" is satisfiable, and becomes contradictory as soon as the role words of one leaf colour a are also neutral on leaf
g. So a role word of leaf colour a draws on the leaf rows of g and of a, which have n_g and n_a rows each way; this is
consistent with the cap n_g + min n_a being set by the smallest other leaf. The unit of account was not found: three candidate
counts (gain of colour l on the rows of leaf l; number of third colours on the own leaf; distance to the nearer of the two pure
patterns on leaves g and a) each fail on some line of the table.

**Possible values on complete rows** (`fam_backbone.py`, boundary point (C×, P×1, A1×1) at N = 30, exact over all models): a role
word of leaf colour a ∈ {2,3,4} for the complete row of A_5 can only take 0 or a at the complete row of A_1; a role word of leaf
colour c ∈ {2,3,4} for the complete row of A_1 can only take 0 or c at the complete row of A_5. This is the dichotomy of
Corollary 10.4 with the "avoider" branch excluded by the other demands. In the stored boundary models at N = 54 and N = 78 the
same holds for 15 of 16 and 35 of 36 such entries (`fam_mech.py`), and the role words restore balance through the leaf rows of
g (zeros turned into g) and of their own colour (third colours in place of a) (`fam_dev.py`).

### 10.6 The statement that would close the star with centre 1 (Open)

**Conjecture 10.5.** Let u, v be balanced words on N = 6λ rows whose pair table is the star with centre 1 and leaves n₁..n₄ ≥ 1,
and let Π ∋ u, v be a rainbow-free family of balanced words (no condition on agreements). Let g be a leaf. If the centre row,
r₅ ≥ 1 rows of A_5 and r₁ ≥ 1 rows of A_g are complete in Π, then r₅ + r₁ ≤ n_g + min_{a ≠ g} n_a.

*Consequence.* In a covering family all rows are complete, r₅ + r₁ = 2λ − n_g > λ > n_g + min n_a; so the conjecture implies
that for every N no covering rainbow-free family contains a pair with a star table of centre 1 — without the rule of record
and without the engine.
*Evidence for.* 30 of 30 decided points at λ ≤ 13 (8 tables; 17 of them UNSAT with checked proofs, 13 SAT with checked words).
*Evidence against / limits.* None found for c = 1. Only r₅, r₁ ≤ 5 and λ ≤ 13 were reached; the largest SAT point is (3,3) at
λ = 13 and no UNSAT point was decided there. The c ≥ 2 data follow no formula I could find and are not monotone in the leaves,
so the form of the right-hand side for c = 1 may be a coincidence of small cases.
*Proved towards it.* Only Lemma 10.3 and Corollary 10.4. No counting argument; the smallest case (1; 1,1,1,1), (r₅, r₁) = (2,1),
has a 6-word unsatisfiable core (colour 4 on the centre row; colours 1 and 2 on one row of A_5, colour 4 on another; colours 2
and 3 on one row of A_1; DRAT VERIFIED, CNF md5 834c6d079dffe3f5e7b90a4bad2f1055), which is the natural target for a hand proof;
I did not find one.


## 11. The 4-leaf star with centre is excluded for every centre size and every N (round 4; Certified, not refereed)

Setting as in §0: Π a covering rainbow-free family of balanced words, (u, v) a pair satisfying the rule of record (a
minimum-agreement non-split-compatible pair), D = D_uv. The **star with centre** is the support
S = {(0,0), (5,5)} ∪ {(0,l), (l,0), (l,l) : l = 1,2,3,4}; n_l := D(0,l) = D(l,0) (equal by the line sums), D(0,0) > 0 arbitrary.
A_g = rows with u = v = g. For a leaf l, **N_l** is the set of words w such that no row y has {u(y), w(y)} = {0,l} or
{v(y), w(y)} = {0,l} ("w has no cell {0,l} against u or v").

### 11.1 The lemma used (a case of Lemma 10.3)

**Lemma 11.1.** Let Π be rainbow-free with u, v ∈ Π of star table. Let z ∈ A_5, t ∈ A_3 and w, w′ ∈ Π with w(z) = 1, w′(t) = 4.
If w′(z) = 5 then w ∈ N_2.
*Proof.* Suppose w′(z) = 5 and some row y has {W(y), w(y)} = {0,2} with W ∈ {u, v}. Then W–t–w′–z–w–y–W is a 6-cycle (rows t, z, y;
words W, w′, w) with edge colours W(t) = 3, w′(t) = 4, w′(z) = 5, w(z) = 1, w(y), W(y), the last two being 0 and 2 in some
order: six distinct colours, a rainbow hexagon. (The rows are distinct and the words are distinct because the six colours
are.) ∎

### 11.2 The two certificates

Both are instances of §2 (node 1 = (u, v, w) unconditional, one mixed row on node 1, the rule of record on), with the
hypotheses n_1 ≤ n_2 ≤ n_3 ≤ n_4 written on the cells (0,l) and on the cells (l,0), and no other hypothesis on D (so every
centre size D(0,0) > 0 is included).

| | instance | mixed row on node 1 | file | md5 | `tqverify.py` | REF_31's `r31_verify.py` |
|---|---|---|---|---|---|---|
| **C1** | node 1: w has colour 1 on a row of A_5. Ten conditional nodes below node 1 (L-QR's tree T^{ac}): for g ∈ {5, 1} and every colour c₃ ≠ g: IF w has colour g on a row of A_g, a word has colour c₃ on one such row | −Σ μ₁(τ) ≥ 0 over the 12 types τ = (a,b,x) with (a,b) ∈ S and {a,x} = {0,2} or {b,x} = {0,2}, i.e. **w ∈ N_2** | `certs/star_g1_12_ac.json` | cea80117c4584dd171bde479529f0ec2 | p cnf 4281 43316, CNF md5 6d96c10b8e3fcebf53785451d999a751, s UNSATISFIABLE, s VERIFIED | 474 cuts and 454 images re-derived; p cnf 4281 42260, md5 f4c7f16d2caca7d81df34a98fcaa3670, s UNSATISFIABLE, s VERIFIED |
| **C2** | node 1: w′ has colour 4 on a row of A_3 (no further node) | −μ₁(5,5,5) ≥ 0, i.e. **w′ ≠ 5 on every row of A_5** | `certs/star_am_34.json` | 14dfc7d91d58ed9e274e6b15505d54e5 | p cnf 198 1108, CNF md5 e9c61aca7dc1239b0bc05cd9d569494c, s UNSATISFIABLE, s VERIFIED | 24 cuts, 4 images; p cnf 198 1012, md5 7fc19725b70a098b48a87e4048cf9964, s UNSATISFIABLE, s VERIFIED |

By Theorem 2.3: (C1) no covering RF family with a pair (u,v) of record, star table with n_1 ≤ n_2 ≤ n_3 ≤ n_4, contains a word
w ∈ N_2 that has colour 1 on some row of A_5; (C2) none contains a word that has colour 4 on some row of A_3 and avoids
colour 5 on all of A_5. In C1 the conditional words exist by the covering condition, as in §6.1 (design sub): they are words
below the one fixed word w.

### 11.3 The theorem

**Theorem 11.2 (Certified).** For every N, no covering rainbow-free family of balanced words has a minimum-agreement
non-split-compatible pair (u, v) whose pair table has the support of the 4-leaf star with centre (any centre size
D(0,0) ≥ 1, any leaf sizes n_l ≥ 1).

*Proof.* Let Π, (u, v) be such a family and pair. Renaming the four leaf colours by a permutation that fixes 0 and 5 maps the
support onto itself; by Lemma 2.1 of RPROOF the renamed family is covering and rainbow-free with the renamed pair as pair of
record, so we may assume n_1 ≤ n_2 ≤ n_3 ≤ n_4. The classes A_5 and A_3 are non-empty (D(5,5) = λ, D(3,3) = λ − n_3 > 0 on the
support).
Put Z := { z ∈ A_5 : some word w ∈ Π has w(z) = 1 and w ∉ N_2 }.
(a) By covering there are t ∈ A_3 and w′ ∈ Π with w′(t) = 4. For every z ∈ Z take w with w(z) = 1, w ∉ N_2; Lemma 11.1 gives
w′(z) ≠ 5. So w′ avoids colour 5 on all of Z.
(b) By certificate C2, w′ does not avoid colour 5 on all of A_5. Hence Z ≠ A_5.
(c) Take z ∈ A_5 ∖ Z. By covering some w ∈ Π has w(z) = 1; since z ∉ Z, w ∈ N_2. This contradicts certificate C1. ∎

What is used: rainbow-freeness, covering, balance (inside the engine), and the rule of record on the pairs of the two
instances. Without the rule of record both instances are FEASIBLE for the engine, and without the ordering of the leaves C1 is
FEASIBLE (at n_1 = 0.71 λ), so both are needed for this proof. Theorem 11.2 contains Proposition 6.1 (n ≤ 0.65 λ) and does not
use it.

Other choices that are also infeasible for the engine with D free (not needed; recorded in `dich.jsonl`): "w ∈ N_3, colour 1 on a
row of A_5" with T^{ac} (`certs/star_g1_13_ac.json`, md5 c23f5a5572ded576e81e327bce6327de, verified by both verifiers), the same
for (colour 1, N_4), (colour 2, N_3), (colour 2, N_4); and C2 for every ordered pair of leaves in place of (3,4)
(`certs/star_am_43.json`, `star_am_24.json`, `star_am_42.json` verified).

### 11.4 Controls (Evidence)

1. **Word level** (`val_star.py`; L-QD's encoder `wl.py`, node-wise rainbow-freeness and rule of record as in the engine, plus unit
   clauses for the mixed row). C1's instance is UNSAT on the tables (c; n₁..n₄) = (1;1,1,1,1), (2;1,1,1,1), (1;1,1,1,2),
   (3;1,1,1,1), (1;1,2,2,2), (1;2,2,2,2), (1;1,1,1,5), (5;1,1,1,1) (N = 30 to 54); on each of them the same tree without the
   mixed row is SAT and node 1 alone with the mixed row is SAT, so neither ingredient alone gives the contradiction. C2's
   instance is UNSAT on five tables and SAT without its mixed row.
2. **Semantic test of cut clauses** (`cutsem_lp.py`): 150 sampled clauses of C1 valid, 82 of 150 invalid without the mixed row and
   73 invalid with one literal released; C2: 28 clauses valid, 8 of 8 invalid without the row.
3. **The dichotomy on stored words** (`fam_dich.py`): Lemma 10.3 in the two forms used in round 4 holds for all pairs of words in
   all 66 stored word-level models (5383 instances).
4. **Earlier explicit words.** The words of REF_29 and L-ST realise the tree of the S4 certificate on the star with centre;
   they are not excluded by C1 or C2, whose first words carry an extra restriction (N_2, resp. no 5 on A_5) that those words are
   not asked to satisfy. I did not evaluate C1's depth-1 cuts on those files.

Not checked by any program: the three steps (a)–(c), Lemma 11.1 and the renaming. Not refereed.

## 12. The row dichotomy in general form (round 4, second part; sections 0–11 are unchanged)

Setting as in §0 and §11: Π a covering rainbow-free family of balanced words, (u, v) a pair of record, D = D_uv with support S.
For a cell s = (x, y) ∈ S, **R_s** is the set of rows with u = x and v = y (the class of the cell; A_g = R_(g,g)); R_s is non-empty.
"A word has colour k on a row" means that the word takes the value k there. The covering condition gives, for every row ρ and
every colour k outside {u(ρ), v(ρ)}, a word of Π with colour k on ρ.

### 12.1 The lemma and the proposition (Proved)

**Lemma 12.1 (hexagon lemma, one base word).** Let Π be rainbow-free, W ∈ Π, w, w′ ∈ Π, and z, t rows. Put a := w(z), r := w′(z),
c := w′(t), p := W(t). If a, r, c, p are pairwise distinct and {e, f} is the pair of the two remaining colours, then no row y has
{W(y), w(y)} = {e, f}.
*Proof.* Let y be such a row. The closed walk W – t – w′ – z – w – y – W uses the rows t, z, y and the words W, w′, w, and its six
edges have the colours p = W(t), c = w′(t), r = w′(z), a = w(z), w(y), W(y); the last two are e and f in some order, so the six
colours are distinct. Then the rows are distinct (w′(t) ≠ w′(z), w(z) ≠ w(y) because w(y) ∈ {e,f}, W(t) ≠ W(y)) and the words
are distinct (w ≠ w′ at z, w′ ≠ W at t, w ≠ W at y), so this is a rainbow hexagon. ∎

Lemma 10.3 and Lemma 11.1 are cases of it (W ∈ {u, v}). Nothing in the lemma refers to the classes of z and t: only the four
values a, r, c, p enter.

**Proposition 12.2 (row dichotomy).** Let Z = (x, y) and T = (x′, y′) be cells of S (diagonal or not, equal or not). Let a, r, c be
pairwise distinct colours with a ∉ {x, y} and c ∉ {x′, y′}. Define
- the **U-side pair** {e, f} := the complement of {a, r, c, x′}, defined when x′ ∉ {a, r, c};
- the **V-side pair** {e′, f′} := the complement of {a, r, c, y′}, defined when y′ ∉ {a, r, c};
and suppose at least one side is defined. Let **N** be the set of words w such that no row y has {u(y), w(y)} = {e, f} (if the U-side is
defined) and no row y has {v(y), w(y)} = {e′, f′} (if the V-side is defined). Let 𝓡 be a set of tables. Suppose that for every
covering rainbow-free family with a pair of record (u, v), D_uv ∈ 𝓡 and support S:
- **(C2)** no word of the family has colour c on a row of R_T and avoids colour r on every row of R_Z;
- **(C1)** no word of N has colour a on a row of R_Z.
Then no covering rainbow-free family has a pair of record with support S and table in 𝓡.

*Proof.* Let Π, (u, v) be such a family and pair. Put Z₀ := { z ∈ R_Z : some w ∈ Π has w(z) = a and w ∉ N }.
(a) R_T is non-empty and c ∉ {x′, y′}, so by covering there are t ∈ R_T and w′ ∈ Π with w′(t) = c. Let z ∈ Z₀ with its word w ∉ N:
some row y has {u(y), w(y)} = {e, f} (U-side) or {v(y), w(y)} = {e′, f′} (V-side). Suppose w′(z) = r. In the first case the four
values w(z) = a, w′(z) = r, w′(t) = c, u(t) = x′ are pairwise distinct with complement {e, f}, and Lemma 12.1 with W = u says that no
row y has {u(y), w(y)} = {e, f}: a contradiction. In the second case the same with W = v and v(t) = y′. Hence w′(z) ≠ r for every
z ∈ Z₀: w′ avoids r on Z₀.
(b) By (C2) w′ has colour r on some row of R_Z. Hence Z₀ ≠ R_Z.
(c) Take z ∈ R_Z ∖ Z₀. Since a ∉ {x, y}, by covering some w ∈ Π has w(z) = a, and w ∈ N because z ∉ Z₀. This contradicts (C1). ∎

**What changes with the classes.**
1. *Both cells diagonal, r = x* (Z = (q,q), T = (h,h), r = q): both sides are defined with the same pair {e, f} = complement of
{a, q, c, h}; N = N_ef of §11; C2 reads "w′ ≠ q on all of A_q". This is the form of §11 (there q = 5, a = 1, h = 3, c = 4, {e,f} = {0,2}).
2. *T off-diagonal* (x′ ≠ y′): the two sides have different pairs, and a side disappears when x′ (resp. y′) is one of a, r, c. With
one side only, N restricts w against one of u, v only, so C1 is a weaker instance.
3. *Z off-diagonal, or r ∉ {x, y}*: nothing changes in the proof. The colour r is free: C2 is the statement that every word with
colour c on a row of R_T takes the value r somewhere on R_Z. For r ∈ {x, y} this says that the word agrees with u (or v) somewhere on
R_Z; for r ∉ {x, y} it says that the word itself covers a row of R_Z in colour r.
4. *Thresholds.* If (C2) holds in the form "every such w′ has colour r on more than (1 − θ)·|R_Z| rows of R_Z", then |Z₀| < θ·|R_Z|.
Several parameter sets (aᵢ, rᵢ, cᵢ, Tᵢ) with the same Z-cell and Σθᵢ ≤ 1 leave a row z outside all sets Z₀⁽ⁱ⁾, and then for every i
the words with colour aᵢ on z lie in N⁽ⁱ⁾; C1 may then be replaced by the joint instance "words w₁, …, w_k with w_i(z) = aᵢ on one
common row z of R_Z and wᵢ ∈ N⁽ⁱ⁾" (this is scheme P1 of the interim reports; with a common colour a it is one word in the
intersection of the sets N⁽ⁱ⁾).

**Engine form.** C2 is the depth-1 instance "node 1 = cov(root, T, c)" with the zero row −μ₁(x, y, r) ≥ 0. C1 is "node 1 =
cov(root, Z, a)" with the zero row −Σ μ₁(τ) ≥ 0 over the types τ = (s₁, s₂, m), (s₁,s₂) ∈ S, with {s₁, m} = {e, f} (U-side) or
{s₂, m} = {e′, f′} (V-side), and optional conditional nodes below node 1 (words that exist by covering whenever their row type is
non-empty). Both are instances of §2 with one mixed row, the rule of record on. Scanner: `nscheme2.py` (records `nscheme2.jsonl`).

### 12.2 The scan and the theorem (Certified, not refereed)

Target list: the 95 classes with status OPEN in the lead's consolidation `LEAD_PM/classb_residue_consolidated.json` (made 28 Nov 2026,
12:08 UTC), copied with their row strings to `targets.json`. All 95 supports contain the whole diagonal. A row string lists, for
u = 0..5, the colours v with (u, v) ∈ S.

Scan (`nscheme2.py`). *Diagonal mode*: every C2 instance with Z = (q,q), r = q, T = (h,h), c ∉ {h, q} is run (120 depth-1 instances);
for every (Z, a, N) with an infeasible C2 the instance C1 is run without tree and then with the tree **T^{ac}**: for g ∈ {q, a}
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
non-split-compatible pair whose table has one of the following 75 supports (class numbers of L-QC's list):
62, 63, 64, 79, 80, 81, 129, 417 (shape {5,1}); 8492 (shape {4,2}); and the 66 classes of shape {6} of the table of §12.3 (among them
the two forcing classes 48232, 84562).

*Proof.* For each class the table of §12.3 gives the cells Z, T, the colours r, a, c and two certificates. C2 certifies
(Theorem 2.3) that, under the order, no word has colour c on a row of R_T and avoids colour r on all of R_Z; C1 certifies that no
word of N has colour a on a row of R_Z, N being defined by the U-side and V-side pairs of the table. By the paragraph above the order
may be assumed. Proposition 12.2 gives the claim. ∎

Each certificate is an instance of §2 with one mixed row (a zero row: all coefficients −1 on types, no D-part), the rule of
record on, and the order as its only hypotheses. 70 closures have the diagonal form of §11 (Z = A_q, r = q, T = A_h, both sides
with the same pair); 5 use an off-diagonal T-cell (417, 2869, 2870, 2958, 47845), found in full mode after the diagonal mode had failed; in
4 of these only one side is defined. 8 closures need no tree (two certificates of 2 nodes), 67 use T^{ac} (12 nodes).
46 closures use no hypothesis at all, 29 use the order.

### 12.3 The 75 closures

Columns: class; shape; R = the class had resisted the designs run on it by L-QC (– = it had not been run at depth 2); the order
hypotheses (i≥j means D(i,i) ≥ D(j,j)); the Z-cell; r; a; the T-cell; c; the U-side and V-side pairs of N; the tree below w in C1;
md5 and (number of cuts) of the two files, named `certs/c<class>_frees_C1_z<Z>a<a>_<sides>_<none|ac>.json` and
`certs/c<class>_frees_C2_t<T>c<c>_z<Z>r<r>.json`. The same data with the CNF headers and CNF md5 of both verifiers: `ns_closures.json`.

| class | shape | L-QC | order | Z | r | a | T | c | U pair / V pair | tree | C1 md5 (cuts) | C2 md5 (cuts) |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 8492 | 42 | R | 1≥3 4≥5 | (4,4) | 4 | 1 | (3,3) | 5 | {0,2} / {0,2} | T^ac | 548e393eec69bbb26f0b9e559b71b8fa (92) | 298df434c430e5c2e274fcccb1656a0d (34) |
| 62 | 51 | R | 3≥4 | (5,5) | 5 | 3 | (2,2) | 4 | {0,1} / {0,1} | none | 77c6c31f734015cd3e197e34cb86235b (23) | 7623076b5948d541eb4ae555f21757f4 (30) |
| 63 | 51 | R | 3≥4 | (5,5) | 5 | 3 | (2,2) | 4 | {0,1} / {0,1} | T^ac | 2f5dfc94203c3244a96cba824b259209 (190) | 4ea03e23223c2e3a4b02a61fae672dd1 (31) |
| 64 | 51 | R | 3≥4 | (5,5) | 5 | 3 | (2,2) | 4 | {0,1} / {0,1} | T^ac | b95cf319f4dcdd4038bb4c7fef740aa9 (163) | 98f7a15c92e69459895daa4161b0d1f6 (33) |
| 79 | 51 | R | 3≥4 | (5,5) | 5 | 2 | (1,1) | 4 | {0,3} / {0,3} | T^ac | 6705fff5090c93e60703e10e29872117 (630) | bad2e430f33eea950871752cd32151ba (41) |
| 80 | 51 | R | 3≥4 | (5,5) | 5 | 3 | (2,2) | 4 | {0,1} / {0,1} | none | 8b0ff3f98bad2396a3e3e14518ada996 (23) | 394818d774df35880470f8d1e220bfda (33) |
| 81 | 51 | R | 3≥4 | (5,5) | 5 | 3 | (2,2) | 4 | {0,1} / {0,1} | none | 265a2f1a81219ae6b26bece8c1c2da5e (26) | c87ebac14e6de78bd396209d786b5bfc (31) |
| 129 | 51 | R | 1≥2 3≥4 | (5,5) | 5 | 3 | (2,2) | 4 | {0,1} / {0,1} | T^ac | 327c1fa23519985965700d18402348f6 (196) | 0ad896d621dba007cb9046a0179f92a3 (32) |
| 417 | 51 | R | – | (5,5) | 5 | 3 | (1,3) | 4 | {0,2} / – | T^ac | 0126d80e3c4fcb1e3f4db75e042042f4 (267) | 1d586551179ef70c74a975d6e99aa8c5 (36) |
| 2841 | 6 | R | 3≥4 3≥5 4≥5 | (3,3) | 3 | 4 | (2,2) | 5 | {0,1} / {0,1} | T^ac | 70c98b656cc4aec9c7a5c63e3759fb81 (206) | 720679aa2bf4903bb4d4b60649ca1a4d (38) |
| 2842 | 6 | R | 3≥4 3≥5 4≥5 | (3,3) | 3 | 4 | (2,2) | 5 | {0,1} / {0,1} | T^ac | 2f16cae7e88d43a47d17684e191aa0f4 (181) | f242726389bd8df4f76d7824c1fcfe9c (38) |
| 2869 | 6 | R | 3≥4 3≥5 4≥5 | (3,3) | 3 | 4 | (0,4) | 5 | {1,2} / – | T^ac | 297912127a42142050f117653d0e5dcf (399) | cf786e62a1b44420e84905208697f23c (27) |
| 2870 | 6 | R | 3≥4 3≥5 4≥5 | (3,3) | 3 | 4 | (4,0) | 5 | – / {1,2} | T^ac | d62e5cd099b35d7cda4a88dc0c936ca1 (340) | a394de783956cd7a999d9033f11faba4 (28) |
| 2958 | 6 | R | 1≥2 3≥4 3≥5 4≥5 | (3,3) | 3 | 4 | (0,4) | 5 | {1,2} / – | T^ac | 0aeebc99973397fe6f6a5586b1ede907 (475) | 63e932565aeeebf791c69754f442bd3e (29) |
| 3088 | 6 | R | 4≥5 | (2,2) | 2 | 3 | (4,4) | 5 | {0,1} / {0,1} | T^ac | 48eaa33dce41a3284cff4596ff78ffa2 (146) | 7598d9db8d5eb18418726073215d8f00 (23) |
| 5409 | 6 | R | – | (5,5) | 5 | 2 | (1,1) | 3 | {0,4} / {0,4} | T^ac | cbb17e21dd567afe7bb33f970a04408f (582) | d19a95c2bf642128e93ea58e53fd3c0f (31) |
| 8230 | 6 | R | 4≥5 | (4,4) | 4 | 1 | (3,3) | 5 | {0,2} / {0,2} | T^ac | a9c0ec260bcf3036a3ef4c3e0448aa4e (151) | cc083dbd7019d945622c97b03ae89864 (30) |
| 2840 | 6 | – | 3≥4 3≥5 4≥5 | (3,3) | 3 | 4 | (2,2) | 5 | {0,1} / {0,1} | none | a962a4737ccf45158862cd98990ba2ee (25) | c98ee12e7846ead3f2471965037419a3 (40) |
| 2843 | 6 | – | 2≥3 4≥5 | (4,4) | 4 | 1 | (2,2) | 3 | {0,5} / {0,5} | T^ac | b76515fb446e701ef5f91659ee2bc4c6 (323) | a6e61c039ef40c1c85a27f1d82f843b5 (30) |
| 2911 | 6 | – | 3≥4 | (2,2) | 2 | 3 | (4,4) | 5 | {0,1} / {0,1} | T^ac | 068756251a47c61332ca42641d6a1b17 (93) | 5b494c4d2a32340eeadc9f8832f6b55b (24) |
| 2929 | 6 | – | 3≥4 3≥5 4≥5 | (2,2) | 2 | 3 | (4,4) | 5 | {0,1} / {0,1} | T^ac | 1afac64dc1965a82435481c79b7b5efd (80) | 5962817139946012defb50e17e0c3484 (24) |
| 4070 | 6 | – | 2≥3 4≥5 | (2,2) | 2 | 4 | (3,3) | 5 | {0,1} / {0,1} | none | a98a69d8dc654e812f7760b73279c52e (28) | ea431c0e93d3107e8e273f9f98b24cec (35) |
| 4083 | 6 | – | – | (2,2) | 2 | 3 | (4,4) | 5 | {0,1} / {0,1} | T^ac | ec37a89b586f866f64b84a3e1a28d306 (135) | 8b49e4a5f741e49f658866731ba84bf0 (24) |
| 4107 | 6 | – | 2≥3 4≥5 | (2,2) | 2 | 3 | (4,4) | 5 | {0,1} / {0,1} | T^ac | e70a95900033a4586e3d99a1cca0c406 (68) | 032e80c5391af9966faf655cd8269fab (24) |
| 4122 | 6 | – | 4≥5 | (3,3) | 3 | 4 | (2,2) | 5 | {0,1} / {0,1} | T^ac | 69e6adb75ee9da96b0bcb1e24f06c19a (204) | 88214ba970ee6a207f4f3684dcaff860 (41) |
| 3045 | 6 | – | – | (5,5) | 5 | 1 | (2,2) | 3 | {0,4} / {0,4} | T^ac | fdcb9bc6a56aab9ba00a5493e569f60f (772) | 940471b4848dbb0f3f81ada3bcf881d6 (25) |
| 3200 | 6 | – | 4≥5 | (2,2) | 2 | 4 | (3,3) | 5 | {0,1} / {0,1} | T^ac | 77738eaf6eeddb2e01a3f09b4b992380 (90) | b809953c4dbcd698563f90ee9275dd20 (27) |
| 3201 | 6 | – | – | (2,2) | 2 | 4 | (3,3) | 5 | {0,1} / {0,1} | T^ac | 2fc955b5c16afb74f5f7da094b8b9354 (249) | f1814bb8e0aa3467163537623d2d74c6 (27) |
| 3204 | 6 | – | 4≥5 | (2,2) | 2 | 4 | (3,3) | 5 | {0,1} / {0,1} | T^ac | 9e953a57f87d101526e38b0e99f3b8f5 (93) | 69bf30146e34ca31dc1af53fa6cb537a (29) |
| 4271 | 6 | – | – | (2,2) | 2 | 3 | (4,4) | 5 | {0,1} / {0,1} | T^ac | b0f4cca24c346f2dba85882690bec1a8 (107) | fa0569af3d2a06add00ad02d76abc976 (23) |
| 4299 | 6 | – | – | (2,2) | 2 | 3 | (4,4) | 5 | {0,1} / {0,1} | T^ac | 0226b98c864be4ef1130a4c24d82f830 (121) | 9f973ab9a6d3b33a3b80719ae32ed24b (28) |
| 4395 | 6 | – | – | (2,2) | 2 | 3 | (4,4) | 5 | {0,1} / {0,1} | T^ac | 6377d257cf40b243060fc061f271fcf6 (122) | d225585bc62ff5afe1746172f8754aeb (27) |
| 4455 | 6 | – | – | (2,2) | 2 | 3 | (4,4) | 5 | {0,1} / {0,1} | T^ac | 6a29aa70c07f0d49a2d552999f968b2f (131) | c6cbd644c43c3cc95d27c213529e91b4 (29) |
| 4486 | 6 | – | – | (5,5) | 5 | 1 | (2,2) | 4 | {0,3} / {0,3} | T^ac | 0d85e1f2b4a43c376a62afdde3ee9a66 (246) | 470866fbcf6c7fb8fea1932b79108041 (41) |
| 5107 | 6 | – | – | (5,5) | 5 | 3 | (2,2) | 4 | {0,1} / {0,1} | T^ac | 2c83f36bb3b2dbc8a0d9e21ae54d2894 (833) | ad83b91949eeff96ad55ee953bfae639 (28) |
| 5231 | 6 | – | – | (2,2) | 2 | 5 | (3,3) | 4 | {0,1} / {0,1} | T^ac | 304f0a3aed93687f09184a7f8db9eb9a (176) | 05a7da7d6efe4ff932679429f6e04331 (29) |
| 5239 | 6 | – | – | (2,2) | 2 | 3 | (4,4) | 5 | {0,1} / {0,1} | T^ac | f17936846c61ac8b85d4506636088c71 (120) | d623eabea53acd22c446af2847f985e9 (29) |
| 5278 | 6 | – | – | (2,2) | 2 | 4 | (3,3) | 5 | {0,1} / {0,1} | none | 79d86744204264a2dc4902e3f25f0c2e (25) | 2a19b99ac42f3dd55c929d67633184eb (25) |
| 5408 | 6 | – | – | (5,5) | 5 | 2 | (1,1) | 3 | {0,4} / {0,4} | T^ac | 0794ff032e94565627905892e55fc537 (667) | 9bde61986eabe66d65a2d872c9a62859 (30) |
| 5480 | 6 | – | – | (1,1) | 1 | 3 | (4,4) | 5 | {0,2} / {0,2} | T^ac | e2de25ae66875553bedff7066912a954 (123) | ee2a9c8e1dbca2d0aedf99755074b920 (32) |
| 5847 | 6 | – | – | (3,3) | 3 | 2 | (4,4) | 5 | {0,1} / {0,1} | T^ac | f7ccca2ef2112a24c4274aae9f25b9b4 (296) | 9596035857a631244894ad4137a876a4 (28) |
| 6433 | 6 | – | – | (1,1) | 1 | 3 | (4,4) | 5 | {0,2} / {0,2} | none | 6a44f69bbfd3aa20c1453db8087f6b21 (23) | caf20cb833e8794ce7e843f383263fe7 (27) |
| 6807 | 6 | – | – | (4,4) | 4 | 3 | (1,1) | 5 | {0,2} / {0,2} | T^ac | 0c773b0699193c63de75ffa70b60607d (151) | c57805252ebff557b43b5e4be54fabee (28) |
| 7289 | 6 | – | – | (4,4) | 4 | 2 | (3,3) | 5 | {0,1} / {0,1} | T^ac | 25618fbe73933b2bfcc79c7b7a0bf5e1 (124) | 2b18823b925caaf562a8958f40a8ea05 (26) |
| 8503 | 6 | – | 4≥5 | (4,4) | 4 | 3 | (2,2) | 5 | {0,1} / {0,1} | T^ac | cb206bbc81e3f50f5663762522889f1f (427) | 36d155e9e2fd2d95e168fb552893f19e (33) |
| 11687 | 6 | – | – | (2,2) | 2 | 5 | (3,3) | 4 | {0,1} / {0,1} | T^ac | 8172411027a6e31506a4e50f6d5a0861 (199) | 14a2ddf4a6d0d92b25caddef6f2b6da7 (31) |
| 16551 | 6 | – | – | (4,4) | 4 | 2 | (3,3) | 5 | {0,1} / {0,1} | T^ac | aedd779eea149bda614214057c0ccdc8 (142) | f17626dec548a151d3c626750eed0987 (27) |
| 16575 | 6 | – | 2≥3 | (4,4) | 4 | 2 | (3,3) | 5 | {0,1} / {0,1} | T^ac | 4b6ebfc8a50a39491d1b3c2a79079af6 (147) | 886a40d21c8445cad4819a1ad18ae665 (28) |
| 17052 | 6 | – | – | (2,2) | 2 | 3 | (4,4) | 5 | {0,1} / {0,1} | T^ac | 9a7e780aca046673a6cfd81e46d72fd0 (70) | e8be7526021cfc3b8a7d274e0c82abcf (31) |
| 20244 | 6 | – | – | (2,2) | 2 | 3 | (4,4) | 5 | {0,1} / {0,1} | T^ac | 524360d7649ac66fd1db05fe2ea1f44c (187) | 31e7d581ec747cdad11bdb89d4f25bfa (27) |
| 43451 | 6 | – | – | (2,2) | 2 | 3 | (4,4) | 5 | {0,1} / {0,1} | T^ac | 4446e4205aadafa180c157d9c1b10b1b (191) | db75a7cb419ffec3e335dfe77edcc727 (30) |
| 43617 | 6 | – | – | (4,4) | 4 | 2 | (3,3) | 5 | {0,1} / {0,1} | T^ac | a95b0e51f81ef94a74649d3bd7f26b4d (278) | d392989fb4832d7e16b1688a0ff0da43 (27) |
| 43891 | 6 | – | – | (2,2) | 2 | 3 | (4,4) | 5 | {0,1} / {0,1} | T^ac | c57c94b9f318a0b2ebed292988052a58 (126) | 3c682ebb18ee8e98ebae28a57ad26b95 (32) |
| 45660 | 6 | – | – | (1,1) | 1 | 4 | (0,0) | 5 | {2,3} / {2,3} | T^ac | a27b360c6b6a13bd60d8a26165650f50 (316) | 8e14bea7611b56b0c6daac13ceca701d (29) |
| 45718 | 6 | – | – | (2,2) | 2 | 5 | (3,3) | 4 | {0,1} / {0,1} | T^ac | e89009dd0f413b427de117e8b6df89e5 (102) | a97b2f592a3fa8d3e6e5b92347d5db9c (30) |
| 45948 | 6 | – | – | (4,4) | 4 | 2 | (3,3) | 5 | {0,1} / {0,1} | T^ac | 2da238db52a89298d20c1bfe01957584 (227) | 5a565bc385234d97e8fe5093edce59de (31) |
| 45954 | 6 | – | – | (2,2) | 2 | 4 | (3,3) | 5 | {0,1} / {0,1} | T^ac | ea5737838624962e1bab21f8ce08fc72 (107) | 7a3afeb81d6296a901697c80d2703900 (31) |
| 47843 | 6 | – | – | (4,4) | 4 | 3 | (2,2) | 5 | {0,1} / {0,1} | T^ac | 416ec714679db3308da95837658529eb (111) | 0b29071e43566982da1672039d3b6f6c (34) |
| 47845 | 6 | – | – | (3,3) | 3 | 5 | (2,0) | 4 | {0,1} / {1,2} | T^ac | 4ab4921ef0c6e329820e3573dc008898 (270) | 9bb52feb84cff47a3d200fe5621d10d8 (30) |
| 47847 | 6 | – | – | (4,4) | 4 | 3 | (2,2) | 5 | {0,1} / {0,1} | T^ac | 5bdd4abff3fee6edf2c5281310954fbd (89) | 2d36ab0d054e1e9a706b739db464d5ba (30) |
| 48232 | 6 | – | – | (0,0) | 0 | 3 | (4,4) | 5 | {1,2} / {1,2} | none | e1fb1c4e6c7feea412b77a46a9700899 (24) | 1be71b04ecdf8d8746554d18a77459d5 (26) |
| 50036 | 6 | – | 2≥3 | (4,4) | 4 | 2 | (3,3) | 5 | {0,1} / {0,1} | T^ac | dcae769f627d5cb3ca138de8817ee9c4 (102) | ab0f9b4adbb1057b982bb3a558c95a69 (34) |
| 50124 | 6 | – | – | (5,5) | 5 | 2 | (3,3) | 4 | {0,1} / {0,1} | T^ac | 63d62f104d942bfc4911adfeef3c67d7 (126) | f3a4be314a53729fe06de96c9851a7f6 (31) |
| 50619 | 6 | – | – | (2,2) | 2 | 3 | (4,4) | 5 | {0,1} / {0,1} | T^ac | 62c2baa1402a730382d2bb878db1307d (150) | a03af99f561b6223ab251cb611fa3ba5 (25) |
| 50665 | 6 | – | – | (2,2) | 2 | 3 | (4,4) | 5 | {0,1} / {0,1} | T^ac | 76671ebd8afc8beb7fce6124e183ecbb (135) | 8930f797e545efec4da87b835df7a6fe (26) |
| 52409 | 6 | – | – | (1,1) | 1 | 3 | (0,0) | 5 | {2,4} / {2,4} | T^ac | 64af4a3e278cef011d04e917a0bd2439 (318) | 7c742596ef822a161944135a82e60409 (30) |
| 52614 | 6 | – | – | (1,1) | 1 | 4 | (3,3) | 5 | {0,2} / {0,2} | T^ac | 7afe45de53076ff99693c8cf3db74192 (137) | 2b72bf4559801e66c3bc618c83e9f045 (27) |
| 52653 | 6 | – | – | (5,5) | 5 | 1 | (2,2) | 3 | {0,4} / {0,4} | T^ac | 422b1e148ed67a840ff45ad568feffe0 (279) | 37e255085dc3a5b4d171a12fab682d9f (31) |
| 53203 | 6 | – | – | (5,5) | 5 | 2 | (3,3) | 4 | {0,1} / {0,1} | T^ac | 8a569a627757800f7edd9563fadd8583 (103) | 362591d3b9e98662efc4fe1053fd5fb8 (32) |
| 55523 | 6 | – | – | (5,5) | 5 | 4 | (2,2) | 3 | {0,1} / {0,1} | T^ac | 6b394e61e0518fcf47a58f57d1b9c71b (418) | 923bd9a876acbf0c3e7c3a676e9bb3cf (33) |
| 55984 | 6 | – | – | (5,5) | 5 | 1 | (3,3) | 4 | {0,2} / {0,2} | T^ac | d507e3816f42ddc628227ccbcd87c408 (186) | 05682f4a065ee3f2b10de28c82955809 (29) |
| 55993 | 6 | – | – | (5,5) | 5 | 4 | (2,2) | 3 | {0,1} / {0,1} | T^ac | 2f2fcca55270459d8ab2e26688a04a10 (517) | a0b18d8e798e8162ba1e0a90dfa7557a (32) |
| 135999 | 6 | – | 2≥3 | (5,5) | 5 | 1 | (3,3) | 4 | {0,2} / {0,2} | T^ac | c44368153d5de37b386426b82e5e4c2c (129) | a5c9b946f98fb33f4a1b46fb6256349e (30) |
| 140192 | 6 | – | 2≥3 | (4,4) | 4 | 2 | (3,3) | 5 | {0,1} / {0,1} | T^ac | f7ef0696d590a4858aa8fa4dfaf38d9d (107) | 4a6786acc77fd20373217c90bb0fd57d (30) |
| 84562 | 6 | – | – | (3,3) | 3 | 0 | (4,4) | 5 | {1,2} / {1,2} | T^ac | 00a8432d2425812271d9343fb7579537 (144) | 8d8599fce4134ad70dbae7ebbd988e4c (35) |

### 12.4 Verification and controls

**Verification (all 150 files).** `ns_verify.py` runs (1) `tqverify.py` (rebuilds the CNF from the instance description, re-derives
every cut from its integer multipliers, CaDiCaL, drat-trim) and (2) REF_31's `r31_verify.py` (independent CNF construction) followed by
`cadical --no-binary` and `drat-trim`. Result for every file: s UNSATISFIABLE and s VERIFIED from both, header = number of clauses
in the file (`ns_verify.jsonl`; 17636 cuts in total, at most 833 in one file; largest CNF 48758 clauses).

**Form check (all 75 pairs).** `ns_stmt.py` shares no code with the scanner. It reads the two JSON files of a pair and checks:
same support, rule of record on, no other hypothesis than the order (recomputed from S); C2 = two nodes, node 1 a word with colour
c on a row of the T-cell, c ∉ T, one zero row on the single type (Z, r); C1 = node 1 a word with colour a on a row of the Z-cell,
a ∉ Z, a, r, c distinct, one zero row whose types are exactly the types of N computed from (a, r, c, T), at least one side defined;
every further node a conditional word below node 1 whose demand is given by covering. 75 of 75 pairs pass (`ns_stmt.jsonl`).

**Negative controls of the verifier (Evidence).** `ns_neg.py` deletes the zero row, or the order hypotheses, from a certificate and
runs `tqverify.py` on the damaged copy. Results (`ns_neg.jsonl`): c62 C1: zero row deleted → REJECTED, order deleted → REJECTED; c62 C2: zero row deleted → REJECTED, order deleted → REJECTED; c129 C1: zero row deleted → REJECTED, order deleted → REJECTED; c8492 C1: zero row deleted → REJECTED, order deleted → REJECTED; c8492 C2: zero row deleted → REJECTED, order deleted → REJECTED; c417 C1: zero row deleted → REJECTED, order deleted → no hypothesis in the certificate; c417 C2: zero row deleted → REJECTED, order deleted → no hypothesis in the certificate; c84562 C1: zero row deleted → REJECTED, order deleted → no hypothesis in the certificate; c84562 C2: zero row deleted → REJECTED, order deleted → no hypothesis in the certificate.
"REJECTED" means that a cut could not be re-derived; a damaged copy that still verifies shows that the deleted item is not used by that
certificate (the instance is then infeasible without it, which makes the statement stronger, not weaker).

**Word-level controls (Evidence; small N proves nothing for all N).** `val_ns.py` encodes the instance of a certificate at word level
(L-QD's `wl.py`, plus unit clauses for the zero row) on the three smallest integer tables with the support and the order (line sum
λ ≤ 7, N = 6λ between 18 and 42). 432 instances on 146 certificates: all UNSAT, as the certificates say (`val_ns.jsonl`). The
control is weak for C1: on these small tables the tree without the zero row is already UNSAT in 203 of 216 C1 cases; the zero
row is seen to matter (SAT without it, UNSAT with it) in 95 of 216 C2 cases and 13 C1 cases. No table with λ ≤ 7 was produced
for the classes 3204, 8503.

### 12.5 Statistics: what falls and what resists (Evidence)

Of the 95 OPEN classes of the list, the hypothesis-free row dichotomy with trees none / T^{ac} closes **75**:
8 of 8 of shape {5,1} (two hubs), 1 of 19 of shape {4,2}, 66 of 67 of shape {6}, 0 of 1 of shape {4,1,1}; by the status of
the list, 17 of the 34 classes that had resisted the designs run on them and 58 of the 61 never run at depth 2.

*Pattern of the closing pairs* (the first pair found in scan order, so partly an artefact of that order): the colour c that w′ takes
on the T-row is not a neighbour of a colour of T in the support graph (the graph on the colours with an edge {x, y} when (x,y) or
(y,x) is a cell) in 62 of 75; c is not a neighbour of a colour of Z in 67; {a, c} is not an edge in 68; a forbidden pair of N IS an
edge of the support graph in 61. The Z-colour has 0 neighbours in 8 closures, 1 neighbours in 23 closures, 2 neighbours in 40 closures, 3 neighbours in 4 closures (0 = pinned colour).
So the typical closing configuration is: Z a class of a colour of small degree; w′ reaches a T-row in a colour foreign to T and to
Z; the word w is then forbidden to realise one cell pattern {e,f} that the pair (u,v) itself realises.

*What resists.* Not closed by Theorem 12.3: 10, 2867, 5103, 5104, 5405, 8493, 8494, 47638, 47639, 47640, 47645, 47647, 47650, 49934, 54549, 55976, 2868, 55977, 55979, 250988. Class 10 is support 8 of §9.6 and is closed there by
another certificate (`certs/s8_small_32_none.json`, hypothesis-free), so 19 classes of the list remain open: 18 of the 19
two-component classes of shape {4,2} (four colours plus a full 2×2 block on two colours) and 2868 of shape {6}.
Every class not closed has at least two leaves in the support graph (colours with exactly one neighbour): 20 of 20;
among the 75 closed classes 21 have two or more leaves and 54 have fewer.

Partial results for the classes not closed (hypothesis-free with the order; F = FEASIBLE, a final verdict; U = UNKNOWN at the time
limit). Columns: class; shape; rows; diagonal mode: infeasible C2 / all C2, verdicts of the C1 instances with T^{ac}; full mode:
the same (20 s per instance, 150–300 s per class, "(budget)" = not all instances were run); regions of the cover by the two
largest active diagonal cells where they were run (with the order; trees none, T^{ac}); the off-diagonal cells of the feasible table
D/λ of one C1 instance with T^{ac} (`ns_open.json` has the instance and the full table; `nscheme2.jsonl` has the table of every
FEASIBLE instance).

| class | shape | rows | diag: C2 inf. | diag: C1 | full: C2 inf.; C1 | regions | a feasible table (off-diagonal cells) |
|---|---|---|---|---|---|---|---|
| 10 | 411 | `11.1../111.../.11.../1..1../....1./.....1` | 12/120 | 9 F, 0 U | 14/3240; 9 F, 0 U | not run | 01=0.33 03=0.33 10=0.33 12=0.33 21=0.33 30=0.33 |
| 2867 | 42 | `1..111/.11.../.11.../1..1../1...1./1....1` | 14/120 | 21 F, 0 U | 16/4340; 21 F, 0 U | 01 closed, 03 closed, 12 open, 13 open | 03=0.25 04=0.25 05=0.25 12=0.75 21=0.75 30=0.25 40=0.25 50=0.25 |
| 5103 | 42 | `1.1..1/.1.1../..1.1./.1.1../1...1./1....1` | 4/120 | 4 F, 1 U | 6/3770; 3 F, 5 U (budget) | not run | 02=0.40 05=0.40 13=0.20 24=0.40 31=0.20 40=0.40 50=0.40 |
| 5104 | 42 | `1.1.11/.1.1../..1.1./.1.1../1...1./1....1` | 4/120 | 6 F, 0 U | 4/4340; 4 F, 2 U | not run | 02=0.20 04=0.20 05=0.40 13=0.20 24=0.20 31=0.20 40=0.40 50=0.40 |
| 5405 | 42 | `1.1.11/.1.1../1.1.1./.1.1../1...1./1....1` | 4/120 | 5 F, 0 U | 4/4950; 4 F, 1 U | not run | 02=0.33 04=0.17 05=0.33 13=0.17 20=0.17 24=0.17 31=0.17 40=0.33 50=0.33 |
| 8493 | 42 | `1.1.1./.1.1../1.1.11/.1.1../1...1./1....1` | 24/120 | 36 F, 0 U | 42/4950; 66 F, 0 U (budget) | not run | 02=0.75 04=0.12 13=0.25 20=0.50 24=0.12 25=0.12 31=0.25 40=0.25 50=0.12 |
| 8494 | 42 | `1.1.11/.1.1../1.1.11/.1.1../1...1./1....1` | 24/120 | 36 F, 0 U | not run | not run | 02=0.79 04=0.07 05=0.07 13=0.36 20=0.64 24=0.07 25=0.07 31=0.36 40=0.14 50=0.14 |
| 47638 | 42 | `11...1/11..1./..11../..11../.1..1./1....1` | 0/120 | 0 F, 0 U | not run | not run |  |
| 47639 | 42 | `1...11/11..1./..11../..11../.1..1./1....1` | 2/120 | 2 F, 0 U | not run | not run | 04=0.25 05=0.50 10=0.25 14=0.50 23=0.50 32=0.50 41=0.75 50=0.50 |
| 47640 | 42 | `11..11/11..1./..11../..11../.1..1./1....1` | 2/120 | 3 F, 0 U | not run | not run | 01=0.12 04=0.12 05=0.50 10=0.25 14=0.12 23=0.12 32=0.12 41=0.25 50=0.50 |
| 47645 | 42 | `11..1./11...1/..11../..11../.1..1./1....1` | 24/120 | 12 F, 0 U | not run | not run | 01=0.33 04=0.33 10=0.33 15=0.33 23=0.67 32=0.67 41=0.33 50=0.33 |
| 47647 | 42 | `11..11/11...1/..11../..11../.1..1./1....1` | 24/120 | 36 F, 0 U | not run | not run | 01=0.25 04=0.25 05=0.25 10=0.25 15=0.25 23=0.75 32=0.75 41=0.25 50=0.50 |
| 47650 | 42 | `11..11/11..11/..11../..11../.1..1./1....1` | 24/120 | 19 F, 0 U | not run | not run | 01=0.25 04=0.25 05=0.25 10=0.25 14=0.25 15=0.25 23=0.75 32=0.75 41=0.50 50=0.50 |
| 49934 | 42 | `1.11.1/.1..1./1.11../1.11../.1..1./1....1` | 2/120 | 3 F, 0 U | not run | not run | 02=0.12 03=0.12 05=0.50 14=0.12 20=0.12 23=0.12 30=0.12 32=0.12 41=0.12 50=0.50 |
| 54549 | 42 | `1.11.1/.1..1./1.1..1/1.11../.1..1./1....1` | 24/120 | 21 F, 0 U | not run | not run | 02=0.20 03=0.40 05=0.20 14=0.80 20=0.20 25=0.20 30=0.20 32=0.20 41=0.80 50=0.40 |
| 55976 | 42 | `1.11../.1..1./1.11.1/1.11../.1..1./1....1` | 24/120 | 20 F, 0 U | not run | not run | 02=0.50 03=0.25 14=0.62 20=0.25 23=0.25 25=0.25 30=0.25 32=0.25 41=0.62 50=0.25 |
| 2868 | 6 | `11.111/111.../.11.../1..1../1...1./1....1` | 12/120 | 18 F, 0 U | 15/5600; 18 F, 0 U | 01 closed, 02 closed, 03 closed, 12 open, 13 closed, 23 open, 34 open | 01=0.20 03=0.20 04=0.20 05=0.20 10=0.20 12=0.60 21=0.60 30=0.20 40=0.20 50=0.20 |
| 55977 | 42 | `1.1..1/.1..1./1.11.1/1.11../.1..1./1....1` | 24/120 | 19 F, 0 U | not run | not run | 02=0.60 05=0.20 14=0.80 20=0.20 23=0.40 25=0.20 30=0.20 32=0.20 41=0.80 50=0.40 |
| 55979 | 42 | `1.11.1/.1..1./1.11.1/1.11../.1..1./1....1` | 24/120 | 36 F, 0 U | not run | not run | 02=0.40 03=0.20 05=0.20 14=0.80 20=0.20 23=0.20 25=0.20 30=0.20 32=0.20 41=0.80 50=0.40 |
| 250988 | 42 | `1....1/.1111./.1111./.111../.11.1./1....1` | 24/120 | 36 F, 0 U | not run | not run | 05=0.75 12=0.25 13=0.25 14=0.25 21=0.25 23=0.25 24=0.25 31=0.25 32=0.25 41=0.25 42=0.25 50=0.75 |

What was tried beyond the plain scan on resisting classes (all without success; records `nscheme2.jsonl`, `ns_one.jsonl`):
- *Class 2867* (3-leaf star with centre plus a block on colours 1, 2). Cover by the two largest active diagonal cells: 2 regions are
  empty, on the other 3 every C1 with none / T^{ac} is FEASIBLE; with the larger trees (T^{ac} + hand tree, 22 conditional words; all
  30 conditional words) the instances are UNKNOWN at 40–60 s with 1400–1700 cuts. The hardest T^{ac} instance (Z = A_1, a = 2, pair
  {0,3}, region {1,2}) became FEASIBLE after 187 s and 1017 cuts at m = n₃ = 0.205, n₄ = 0.243, n₅ = 0.347 (m = D(1,2)/λ, n_l = D(0,l)/λ).
- *Class 47647* (block on colours 2, 3 with parameter m = D(2,3)/λ). In the hypothesis-free scan the feasible tables have m ≥ 0.6 when
  Z is a block class and m ≤ 0.25 when Z is outside the block, but splitting D-space at m = 0.5 does not help: on each side every
  instance stays FEASIBLE, most of them at the boundary m = 0.5; the same at 0.4 and 0.6 for the two instances tried.
- *Class 5103*: one instance (Z = A_5, a = 3, pair {0,1}, T^{ac}) is still UNKNOWN after 300 s and 3129 cuts.
- *Classes 2868, 2869, 2870, 2958, 417, 47845, regions*: with the cover by the two largest active diagonal cells some regions close and
  others do not (table above for 2868; the other five were then closed hypothesis-free in full mode).
The thresholded version (12.1 item 4; `nscheme3.py`) is written but was not run.

### 12.6 Remarks

1. Class 79 is support 55 of the sample (§9.3, left open there); it is closed here by the pair of the table. The 4-leaf star with
   centre (class 61, §11) is the same scheme with the leaf order as its order hypothesis.
2. Theorem 12.3 rests on Theorem 2.3 for instances with mixed rows (§2), on the two verifiers, and on Proposition 12.2. It is not
   refereed.
3. The scan order stops at the first closing pair; several classes have many closing pairs (not enumerated).

### 12.7 The 19 classes that remain: thresholds, the m-axis, regions (third part)

After Theorem 12.3 and §9.6 (class 10), 19 classes of the list were open: 2868 (shape {6}) and the 18 classes of shape {4,2}:
2867, 5103, 5104, 5405, 8493, 8494, 47638, 47639, 47640, 47645, 47647, 47650, 49934, 54549, 55976, 55977, 55979, 250988.
Each {4,2} support has a **block** {i, j}: the cells (i,i), (i,j), (j,i), (j,j) and no other cell in the rows and columns i, j. The
line sums give D(i,j) = D(j,i) =: m and D(i,i) = D(j,j) = λ − m, so the block has one parameter m ∈ (0, λ), and
m ≥ (p/q)λ ⟺ (q−p)·D(i,j) − p·D(i,i) ≥ 0, m ≤ (p/q)λ ⟺ p·D(i,i) − (q−p)·D(i,j) ≥ 0 (hypotheses on two cells, κ = 0). The
transposition (i j) maps S onto itself; its order hypothesis D(i,i) ≥ D(j,j) holds with equality for every table, so it adds nothing.

**(a) Hypothesis-free scan, both modes (complete).** Table of partial results (columns as in §12.5; this table replaces the rows of
§12.5 for these classes; the full mode was run with 20 s per instance and 150–300 s per class; the regions column lists the regions
of the cover by the two largest active diagonal cells that were run, closed in either mode). F = FEASIBLE is a final verdict of the
engine for that instance; U = UNKNOWN at the time limit.

| class | shape | rows | diag: C2 inf. | diag: C1 | full: C2 inf.; C1 | regions | a feasible table (off-diagonal cells) |
|---|---|---|---|---|---|---|---|
| 2867 | 42 | `1..111/.11.../.11.../1..1../1...1./1....1` | 14/120 | 21 F, 0 U | 16/4340; 21 F, 0 U | 01 closed, 03 closed, 12 open, 13 open, 34 open | 03=0.25 04=0.25 05=0.25 12=0.75 21=0.75 30=0.25 40=0.25 50=0.25 |
| 5103 | 42 | `1.1..1/.1.1../..1.1./.1.1../1...1./1....1` | 4/120 | 4 F, 1 U | 6/3770; 3 F, 5 U (budget) | 01 closed, 02 closed, 05 closed, 12 closed, 13 closed, 15 open, 24 closed, 25 open | 02=0.40 05=0.40 13=0.20 24=0.40 31=0.20 40=0.40 50=0.40 |
| 5104 | 42 | `1.1.11/.1.1../..1.1./.1.1../1...1./1....1` | 4/120 | 6 F, 0 U | 4/4340; 4 F, 2 U | 01 closed, 02 closed, 04 closed, 05 closed, 12 closed, 13 closed, 14 closed, 15 open, 24 closed, 25 open, 45 closed, 15_mle3o5 open, 25_mle3o5 open | 02=0.20 04=0.20 05=0.40 13=0.20 24=0.20 31=0.20 40=0.40 50=0.40 |
| 5405 | 42 | `1.1.11/.1.1../1.1.1./.1.1../1...1./1....1` | 4/120 | 5 F, 0 U | 4/4950; 4 F, 1 U | 01 closed, 02 closed, 05 closed, 12 closed, 13 closed, 15 open, 24 open, 25 open, 15_mle3o5 open | 02=0.33 04=0.17 05=0.33 13=0.17 20=0.17 24=0.17 31=0.17 40=0.33 50=0.33 |
| 8493 | 42 | `1.1.1./.1.1../1.1.11/.1.1../1...1./1....1` | 24/120 | 36 F, 0 U | 42/4950; 66 F, 0 U (budget) | 01 closed, 02 closed, 04 closed, 05 closed, 12 closed, 13 closed, 14 closed, 15 closed, 24 closed, 25 open, 45 closed | 02=0.75 04=0.12 13=0.25 20=0.50 24=0.12 25=0.12 31=0.25 40=0.25 50=0.12 |
| 8494 | 42 | `1.1.11/.1.1../1.1.11/.1.1../1...1./1....1` | 24/120 | 36 F, 0 U | 44/5600; 25 F, 0 U (budget) | 01 closed, 02 closed, 04 closed, 12 open, 13 closed, 14 closed, 24 open, 45 closed, 12_mle2o5 open, 24_mle2o5 closed | 02=0.79 04=0.07 05=0.07 13=0.36 20=0.64 24=0.07 25=0.07 31=0.36 40=0.14 50=0.14 |
| 47638 | 42 | `11...1/11..1./..11../..11../.1..1./1....1` | 0/120 | 0 F, 0 U | 0/4340; 0 F, 0 U | 01 closed, 02 closed, 04 closed, 05 closed, 23 closed, 24 closed, 45 closed |  |
| 47639 | 42 | `1...11/11..1./..11../..11../.1..1./1....1` | 2/120 | 2 F, 0 U | 2/4340; 2 F, 0 U | 01 closed, 02 closed, 05 closed, 12 open, 14 closed, 15 open, 23 open, 25 open | 04=0.25 05=0.50 10=0.25 14=0.50 23=0.50 32=0.50 41=0.75 50=0.50 |
| 47640 | 42 | `11..11/11..1./..11../..11../.1..1./1....1` | 2/120 | 3 F, 0 U | 2/4950; 3 F, 0 U | 01 closed, 02 closed, 04 closed, 05 closed, 12 closed, 14 closed, 15 closed, 23 closed, 24 closed, 25 open, 45 open | 01=0.12 04=0.12 05=0.50 10=0.25 14=0.12 23=0.12 32=0.12 41=0.25 50=0.50 |
| 47645 | 42 | `11..1./11...1/..11../..11../.1..1./1....1` | 24/120 | 12 F, 0 U | 40/4340; 32 F, 0 U | 01 closed, 02 closed, 04 closed, 23 closed, 24 closed, 45 closed | 01=0.33 04=0.33 10=0.33 15=0.33 23=0.67 32=0.67 41=0.33 50=0.33 |
| 47647 | 42 | `11..11/11...1/..11../..11../.1..1./1....1` | 24/120 | 36 F, 0 U | 42/4950; 72 F, 0 U | 01 closed, 02 closed, 04 closed, 05 closed, 12 closed, 14 open, 15 closed, 23 closed, 24 closed, 25 closed, 45 closed | 01=0.25 04=0.25 05=0.25 10=0.25 15=0.25 23=0.75 32=0.75 41=0.25 50=0.50 |
| 47650 | 42 | `11..11/11..11/..11../..11../.1..1./1....1` | 24/120 | 19 F, 0 U | 44/5600; 57 F, 0 U | 01 closed, 02 closed, 04 closed, 05 open, 23 closed, 24 closed, 45 closed | 01=0.25 04=0.25 05=0.25 10=0.25 14=0.25 15=0.25 23=0.75 32=0.75 41=0.50 50=0.50 |
| 49934 | 42 | `1.11.1/.1..1./1.11../1.11../.1..1./1....1` | 2/120 | 3 F, 0 U | 2/5600; 3 F, 0 U | 01 closed, 02 closed, 05 closed, 12 closed, 14 closed, 15 open, 23 closed, 25 open | 02=0.12 03=0.12 05=0.50 14=0.12 20=0.12 23=0.12 30=0.12 32=0.12 41=0.12 50=0.50 |
| 54549 | 42 | `1.11.1/.1..1./1.1..1/1.11../.1..1./1....1` | 24/120 | 21 F, 0 U | 44/5600; 53 F, 0 U | 01 closed, 02 closed, 03 closed, 12 closed, 13 closed, 14 closed, 23 closed, 35 closed | 02=0.20 03=0.40 05=0.20 14=0.80 20=0.20 25=0.20 30=0.20 32=0.20 41=0.80 50=0.40 |
| 55976 | 42 | `1.11../.1..1./1.11.1/1.11../.1..1./1....1` | 24/120 | 20 F, 0 U | 44/5600; 60 F, 0 U | 01 closed, 02 closed, 03 closed, 05 open, 13 closed, 14 closed, 15 closed, 35 closed | 02=0.50 03=0.25 14=0.62 20=0.25 23=0.25 25=0.25 30=0.25 32=0.25 41=0.62 50=0.25 |
| 2868 | 6 | `11.111/111.../.11.../1..1../1...1./1....1` | 12/120 | 18 F, 0 U | 15/5600; 18 F, 0 U | 01 closed, 02 closed, 03 closed, 12 closed, 13 closed, 23 open, 34 open | 01=0.20 03=0.20 04=0.20 05=0.20 10=0.20 12=0.60 21=0.60 30=0.20 40=0.20 50=0.20 |
| 55977 | 42 | `1.1..1/.1..1./1.11.1/1.11../.1..1./1....1` | 24/120 | 19 F, 0 U | 44/5600; 57 F, 0 U | 01 closed, 02 closed, 03 closed, 05 open, 13 closed, 14 closed, 35 closed | 02=0.60 05=0.20 14=0.80 20=0.20 23=0.40 25=0.20 30=0.20 32=0.20 41=0.80 50=0.40 |
| 55979 | 42 | `1.11.1/.1..1./1.11.1/1.11../.1..1./1....1` | 24/120 | 36 F, 0 U | 46/6290; 54 F, 0 U (budget) | 01 closed, 02 closed, 03 closed, 05 open, 12 open, 13 closed, 14 closed, 15 closed, 23 open, 25 open, 35 closed | 02=0.40 03=0.20 05=0.20 14=0.80 20=0.20 23=0.20 25=0.20 30=0.20 32=0.20 41=0.80 50=0.40 |
| 250988 | 42 | `1....1/.1111./.1111./.111../.11.1./1....1` | 24/120 | 36 F, 0 U | 48/7020; 60 F, 0 U | 01 closed, 03 closed, 05 closed, 12 closed, 13 closed, 34 closed | 05=0.75 12=0.25 13=0.25 14=0.25 21=0.25 23=0.25 24=0.25 31=0.25 32=0.25 41=0.25 42=0.25 50=0.75 |

No class closes hypothesis-free. In diagonal mode every C1 instance with T^{ac} has the final verdict FEASIBLE, except one instance of class 5103
(UNKNOWN after 300 s, 3129 cuts). In full mode the instances marked U were stopped at 20 s, and for the classes marked (budget) not
all instances were run, so full mode is not exhausted there.

**(b) Thresholded dichotomy (§12.1 item 4; `nscheme3.py`, `nscheme3.jsonl`): no instance to work with.** C2 with threshold θ is the
instance "a word with colour c on a row of A_h that has colour q on at most (1−θ)·|A_q| rows of A_q" (mixed row
−k·μ₁(q,q,q) + (k−1)·D(q,q) ≥ 0 for θ = 1/k). If it is infeasible for θ it is infeasible for every θ′ ≥ θ (the hypothesis becomes
stronger). A scheme with two or more parameter sets and Σθᵢ ≤ 1 needs a set with θ ≤ 1/2, hence an infeasible C2 at θ = 1/2.
Result of the scan of all 120 diagonal C2 instances at θ = 1/2 (and at θ = 1/3), hypothesis-free with the order, 20 s per
instance: the number of infeasible ones is 0 for each of the 18 classes of shape {4,2} and 2 for class 2868 (both give the same
pair, so no second set). So the thresholded scheme in diagonal form cannot be started on any of the 19 classes; no C1 instance was
run and no certificate with a D-part in a mixed row exists. (The verdict of the other instances was not recorded; they are 2-node
instances.)

**(c) Cover of the m-axis (diagonal mode; `ns_m.py`, `ns_m.jsonl`).** For each of the 18 block classes the diagonal scan was run on the
five intervals m/λ ∈ [0,1/5], [1/5,2/5], [2/5,3/5], [3/5,4/5], [4/5,1] (the two hypotheses above, plus the order for the
transpositions that fix them; trees none, T^{ac}; 15 s per instance, 80 s per interval).

| class | block | [0,1/5] | [1/5,2/5] | [2/5,3/5] | [3/5,4/5] | [4/5,1] |
|---|---|---|---|---|---|---|
| 2867 | {1,2} | open | open | open | open | closed |
| 5103 | {1,3} | open | open | open | open | closed |
| 5104 | {1,3} | open | open | open | closed | closed |
| 5405 | {1,3} | open | open | open | closed | closed |
| 8493 | {1,3} | open | open | open | open | open |
| 8494 | {1,3} | open | open | closed | closed | closed |
| 47638 | {2,3} | open | open | open | closed | closed |
| 47639 | {2,3} | open | open | open | open | open |
| 47640 | {2,3} | open | open | open | closed | closed |
| 47645 | {2,3} | open | open | open | open | open |
| 47647 | {2,3} | open | open | open | open | open |
| 47650 | {2,3} | open | open | open | open | open |
| 49934 | {1,4} | open | open | open | closed | closed |
| 54549 | {1,4} | open | open | open | open | open |
| 55976 | {1,4} | open | open | open | open | open |
| 55977 | {1,4} | open | open | open | open | open |
| 55979 | {1,4} | open | open | open | open | open |
| 250988 | {0,5} | open | closed | closed | closed | closed |

**Proposition 12.4 (Certified, not refereed; partial results).** For every N, no covering rainbow-free family
of balanced words has a minimum-agreement non-split-compatible pair whose table has the support of the class and block parameter
in the stated range: 2867: 4/5 λ ≤ m ≤ λ; 5103: 4/5 λ ≤ m ≤ λ; 5104: 3/5 λ ≤ m ≤ λ; 5405: 3/5 λ ≤ m ≤ λ; 8494: m = 3/10 λ and 2/5 λ ≤ m ≤ λ; 47638: 3/5 λ ≤ m ≤ λ; 47640: 3/5 λ ≤ m ≤ λ; 49934: 3/5 λ ≤ m ≤ λ; 250988: 1/5 λ ≤ m ≤ λ.
*Proof.* Proposition 12.2 on each interval of the table below, with the two certificates of the row; the intervals of a class cover
the stated range; the order hypotheses of a row come from transpositions of colours that map S onto itself and fix the two
m-hypotheses, so they are without loss of generality inside the interval (§12.2). ∎

Columns: class; block; the interval of m/λ; order; Z; r; a; T; c; U pair / V pair; tree; md5 (cuts) of C1 and of C2. File names:
`certs/c<class>_free_m<lo>_<hi>s_C1_…json`, `…_C2_…json` (a fraction p/q is written poq). Every file: both verifiers s UNSATISFIABLE /
s VERIFIED (`ns_verify.jsonl`); every pair passes `ns_stmt.py`, which reports the m-hypotheses read from the files (field `extra`);
`ns_m_table.py` checks that they are exactly the interval of the row (`ns_m_closed.json`).

| class | block | m/λ | order | Z | r | a | T | c | U pair / V pair | tree | C1 md5 (cuts) | C2 md5 (cuts) |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 2867 | {1,2} | [4/5, 1] | 3≥4 3≥5 4≥5 | (3,3) | 3 | 1 | (2,2) | 4 | {0,5} / {0,5} | T^ac | f4391d25135e98c8f872e88dedec87da (290) | b4206d35294a2a5dac5bfb26d9d999ca (40) |
| 5103 | {1,3} | [4/5, 1] | – | (5,5) | 5 | 2 | (3,3) | 4 | {0,1} / {0,1} | T^ac | eea75a049cf56d04548873c3a1227af2 (237) | e9d3fb6334f86d2a518e11074187c934 (37) |
| 5104 | {1,3} | [3/5, 4/5] | – | (5,5) | 5 | 1 | (2,2) | 3 | {0,4} / {0,4} | T^ac | 2d7f8246afe6f02f2eefb3fac0e710d1 (211) | 75389479f582acbfb03e95b1a821e6bf (46) |
| 5104 | {1,3} | [4/5, 1] | – | (5,5) | 5 | 1 | (2,2) | 3 | {0,4} / {0,4} | T^ac | 069f4179dca1ed7b06622fab1c983184 (288) | 8a567b86e25a34b82f3f5ed7d45e426e (42) |
| 5405 | {1,3} | [3/5, 4/5] | – | (5,5) | 5 | 1 | (3,3) | 4 | {0,2} / {0,2} | T^ac | 390649a445fb01d8d975343379214c49 (393) | 9a29b72c012c1188a468986edf576cd1 (44) |
| 5405 | {1,3} | [4/5, 1] | – | (5,5) | 5 | 1 | (3,3) | 4 | {0,2} / {0,2} | T^ac | 9b46cb1e6088321b9cffb729c294f7ff (291) | dbfae2253fcf363a2fd95cdfe94f7b1b (33) |
| 8494 | {1,3} | [3/10, 3/10] | 4≥5 | (4,4) | 4 | 1 | (3,3) | 5 | {0,2} / {0,2} | T^ac | b36778973c50792708df12fd189a6b04 (239) | 9fd1ca7cadc7dfe659513242a91e4f1f (41) |
| 8494 | {1,3} | [2/5, 3/5] | 4≥5 | (4,4) | 4 | 1 | (3,3) | 5 | {0,2} / {0,2} | T^ac | 3645cbaa4e0cd147ebf15ea7d614d5ad (196) | 2182015409e83a48d09059a80b09f2db (46) |
| 8494 | {1,3} | [3/5, 4/5] | 4≥5 | (4,4) | 4 | 1 | (3,3) | 5 | {0,2} / {0,2} | T^ac | 5443bc64f1895339c73f00066206f2dd (105) | 11b9fa9c647c8fd957ed287a4a98a558 (40) |
| 8494 | {1,3} | [4/5, 1] | 4≥5 | (4,4) | 4 | 0 | (2,2) | 3 | {1,5} / {1,5} | T^ac | 3cace5468f30d59644c0e1cfcd3ad010 (521) | 3293bfe5fc2f8343eb1fba839a81543f (40) |
| 47638 | {2,3} | [3/5, 4/5] | – | (4,4) | 4 | 2 | (3,3) | 5 | {0,1} / {0,1} | T^ac | 0843ab5aed4ce2c37e4c5198f2f8d7fc (355) | 2950b0f17a44fdf226f10ea8233aeb61 (60) |
| 47638 | {2,3} | [4/5, 1] | – | (4,4) | 4 | 2 | (3,3) | 5 | {0,1} / {0,1} | T^ac | 8f1c1db1d39317e7909c3d5abaf8216f (136) | c8f543da5b67539bc8533a37ddddbe08 (62) |
| 47640 | {2,3} | [3/5, 4/5] | – | (5,5) | 5 | 2 | (3,3) | 4 | {0,1} / {0,1} | T^ac | 2cf711563297e62b23243e13e0ff4874 (231) | e0b2c097198193c2a24bcc73db9f4df4 (74) |
| 47640 | {2,3} | [4/5, 1] | – | (5,5) | 5 | 2 | (3,3) | 4 | {0,1} / {0,1} | T^ac | aa0a5b975ed930b619ff4f316e42fdbf (174) | 8a871f5a4b88a9056dcdd1c9ac8d58a6 (67) |
| 49934 | {1,4} | [3/5, 4/5] | 2≥3 | (5,5) | 5 | 1 | (3,3) | 4 | {0,2} / {0,2} | T^ac | b30e8ea6d4ddc2f748c82832b7ac721c (321) | fc6601558b00017c9d8c4ec946476600 (76) |
| 49934 | {1,4} | [4/5, 1] | 2≥3 | (5,5) | 5 | 1 | (3,3) | 4 | {0,2} / {0,2} | T^ac | acbdd7baac15f90b9893b891b4932616 (299) | 0401a327720adc49c230244524cd2116 (71) |
| 250988 | {0,5} | [1/5, 2/5] | 1≥2 3≥4 | (3,3) | 3 | 0 | (5,5) | 4 | {1,2} / {1,2} | T^ac | 1b22b47784b907998254c7172866033f (455) | a923a5ac6a125e23aa162a6d3726acce (43) |
| 250988 | {0,5} | [2/5, 3/5] | 1≥2 3≥4 | (3,3) | 3 | 0 | (4,4) | 5 | {1,2} / {1,2} | T^ac | bb083778be1f4822d01f31e4b63d2a4d (416) | e9d4ea3c82a30a2e8218fafd7f1001f7 (45) |
| 250988 | {0,5} | [3/5, 4/5] | 1≥2 3≥4 | (3,3) | 3 | 0 | (4,4) | 5 | {1,2} / {1,2} | T^ac | f3dcd7e2c8b228f638d4eba076666743 (107) | 866688db4468013006ec93cf19a8a80d (45) |
| 250988 | {0,5} | [4/5, 1] | 1≥2 3≥4 | (3,3) | 3 | 0 | (4,4) | 5 | {1,2} / {1,2} | T^ac | aac9275f1f4c173e1826908ae8d42e85 (75) | 2410f06e726031b42713b3bf393eb626 (29) |

What is open on the m-axis: the low end for every class (m ≤ λ/5 for 250988, m < 2λ/5 for 8494 apart from the value 3λ/10,
m ≤ 3λ/5 or 4λ/5 for seven classes) and the whole axis for 8493, 47639, 47645, 47647, 47650, 54549, 55976, 55977, 55979. Single
values of m (class 250988 at m/λ = 1/20, 1/10, 3/20; class 8494 at 1/10, 1/5) stayed open in both modes within the budgets (80 s
diagonal, 200 s full; the budgets were reached, so these are not final). The feasible tables of the open intervals sit mostly on the
upper end of the interval for low intervals and on the lower end for high intervals (`ns_m_an.py`), i.e. the instances that fail for
small m are feasible for larger m and conversely, and at intermediate m both kinds are feasible.
A plain depth-1 instance (all first words, 59–63 nodes, no mixed row; `l1m.py`) on tenths of the m-axis was UNKNOWN on every interval
tried (classes 2867, 5103, 5104 at 20 s; 2867, 5103, 47647 on [0, 1/10] and 2867 on [9/10, 1] at 130 s): no information.

**(d) Cover by the two largest active diagonal cells (§8), diagonal mode: four classes close.** Every table D has an unordered pair
{d, c₂} of active colours carrying the two largest values D(g,g) (all six colours are active here), so D satisfies the region
hypotheses H(d,c₂): D(d,d) ≥ D(g,g) and D(c₂,c₂) ≥ D(g,g) for g ∉ {d, c₂}. A permutation of the colours that maps S onto itself,
with or without the exchange of u and v, maps a family with a pair of record of support S to one of the same kind and H(P) to
H(gP); so one pair per orbit suffices. Inside H(d,c₂) the order D(i,i) ≥ D(j,j) is added for the transpositions (i j) that map S
and {d,c₂} onto themselves (WLOG as in §12.2, because H(d,c₂) is invariant under them). The scan was run on every orbit of every
open class (trees none / T^{ac}, 15–20 s per instance, 60 s per region). A region whose hypotheses are contradictory with the
support is closed by the first pair tried (a single cut gives the empty clause).

**Theorem 12.5 (Certified, not refereed).** For every N, no covering rainbow-free family of balanced words has a minimum-agreement
non-split-compatible pair whose table has the support of class 47638, 47645, 54549, 250988.
*Proof.* For each class, every orbit of pairs {d,c₂} has a row in the table below: two certificates with the hypotheses of the row
(the region hypotheses of one pair of the orbit, the order, and where stated m ≤ θλ; in the last case the tables of the region
with m ≥ θλ are excluded by Proposition 12.4, m being invariant under the permutations used). Proposition 12.2 excludes the region;
the regions cover all tables. ∎

`ns_reg_table.py` recomputes the orbits from S and lists a class only if every orbit has a pair that passes both verifiers and
`ns_stmt.py` with hypotheses "region(d,c₂)" or "region(d,c₂)+order" for a pair of that orbit (`ns_reg_closed.json`). Columns: class;
the orbit; all hypotheses D(i,i) ≥ D(j,j) of the two files (region and order); Z; r; a; T; c; U pair / V pair; tree; md5 (cuts) of
C1 and C2 (files `certs/c<class>_act<d><c₂>s_C1_…json`, `…_C2_…json`). 27 rows.

| class | orbit of {d,c₂} | hypotheses | Z | r | a | T | c | U pair / V pair | tree | C1 md5 (cuts) | C2 md5 (cuts) |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 47638 | {0,1} | 0≥2 0≥3 0≥4 0≥5 1≥2 1≥3 1≥4 1≥5 2≥3 | (0,0) | 0 | 1 | (4,4) | 5 | {2,3} / {2,3} | none | 4c8e791cc1ee74d668530173232a3263 (21) | b61ed9ed83000be9cd8e8ecbe775db0d (21) |
| 47638 | {0,2} {0,3} {1,2} {1,3} | 0≥1 0≥3 0≥4 0≥5 2≥1 2≥3 2≥4 2≥5 | (0,0) | 0 | 1 | (4,4) | 5 | {2,3} / {2,3} | none | 7dba73f769346c6ecb01091531ee56de (21) | 1c381015dc6d00e46cbd6df2b3bdec44 (21) |
| 47638 | {0,4} {1,5} | 0≥1 0≥2 0≥3 0≥5 2≥3 4≥1 4≥2 4≥3 4≥5 | (0,0) | 0 | 1 | (4,4) | 5 | {2,3} / {2,3} | none | 12f51066e9a869108b10c04c2ef1905a (21) | bad556c4540a190b2a0191ad118cfa27 (21) |
| 47638 | {0,5} {1,4} | 0≥1 0≥2 0≥3 0≥4 2≥3 5≥1 5≥2 5≥3 5≥4 | (5,5) | 5 | 0 | (3,3) | 4 | {1,2} / {1,2} | none | 8d3328d3a375cd212a416d52db5adbe7 (38) | 894db15f2db30d5fd1d1b38f5aa9eb59 (39) |
| 47638 | {2,3} | 2≥0 2≥1 2≥3 2≥4 2≥5 3≥0 3≥1 3≥4 3≥5 | (2,2) | 2 | 4 | (3,3) | 5 | {0,1} / {0,1} | T^ac | 52839c8555113dbe7f4f8318b7fc493a (491) | ae5e10bf81b543ac2253021cc8b66967 (39) |
| 47638 | {2,4} {2,5} {3,4} {3,5} | 2≥0 2≥1 2≥3 2≥5 4≥0 4≥1 4≥3 4≥5 | (2,2) | 2 | 4 | (3,3) | 5 | {0,1} / {0,1} | T^ac | 184e199bd333d02973fa4e7049595baa (315) | 4ed72637c76039a3c9e800470c2ea0a9 (37) |
| 47638 | {4,5} | 2≥3 4≥0 4≥1 4≥2 4≥3 5≥0 5≥1 5≥2 5≥3 | (4,4) | 4 | 2 | (3,3) | 5 | {0,1} / {0,1} | T^ac | c2694878f75e193f8fe7749ed4d73082 (108) | ce15289bf980d623f0ba84c118840a06 (46) |
| 47645 | {0,1} | 0≥2 0≥3 0≥4 0≥5 1≥2 1≥3 1≥4 1≥5 2≥3 | (0,0) | 0 | 1 | (4,4) | 5 | {2,3} / {2,3} | none | 80798b67f039b7706044521ec51f7011 (21) | 357099fd8d6a3c8dc9c1cfc4c75f33b4 (21) |
| 47645 | {0,2} {0,3} {1,2} {1,3} | 0≥1 0≥3 0≥4 0≥5 2≥1 2≥3 2≥4 2≥5 | (0,0) | 0 | 1 | (4,4) | 5 | {2,3} / {2,3} | none | bd1096c64eba391f3802babf89084a38 (21) | 791017f25a37fc2ab8eca995dad28c40 (21) |
| 47645 | {0,4} {0,5} {1,4} {1,5} | 0≥1 0≥2 0≥3 0≥5 2≥3 4≥1 4≥2 4≥3 4≥5 | (0,0) | 0 | 1 | (4,4) | 5 | {2,3} / {2,3} | none | ad1fe1c96c29417a54d4d4791fbb0ae4 (21) | 530c1738145d355e55cfadef4230006e (21) |
| 47645 | {2,3} | 2≥0 2≥1 2≥3 2≥4 2≥5 3≥0 3≥1 3≥4 3≥5 | (2,2) | 2 | 3 | (4,4) | 5 | {0,1} / {0,1} | none | 72e7480a971b230d035008acc0ddf708 (21) | 665b1350f8b0a2803e18f6a79723c119 (41) |
| 47645 | {2,4} {2,5} {3,4} {3,5} | 2≥0 2≥1 2≥3 2≥5 4≥0 4≥1 4≥3 4≥5 | (2,2) | 2 | 3 | (4,4) | 5 | {0,1} / {0,1} | none | 69e13ee203620851b5dbc909cea554b3 (21) | aec3b639bd44b4c508ee9ec6ca91bb5a (40) |
| 47645 | {4,5} | 2≥3 4≥0 4≥1 4≥2 4≥3 5≥0 5≥1 5≥2 5≥3 | (4,4) | 4 | 2 | (3,3) | 5 | {0,1} / {0,1} | T^ac | 16ad9fdcad1a1c7e4b45301575a29470 (247) | 9c4baf6a57681cf8fbaca3c1a3af99c5 (33) |
| 54549 | {0,1} {0,4} | 0≥2 0≥3 0≥4 0≥5 1≥2 1≥3 1≥4 1≥5 | (0,0) | 0 | 1 | (4,4) | 5 | {2,3} / {2,3} | none | a8fa29285baf0212653fd766a0f6e2c0 (23) | aa06cbac910f57dbafdc5050c7a6797f (23) |
| 54549 | {0,2} | 0≥1 0≥3 0≥4 0≥5 1≥4 2≥1 2≥3 2≥4 2≥5 | (0,0) | 0 | 1 | (4,4) | 5 | {2,3} / {2,3} | none | b3b54214a44018669fcd1e60fe463f73 (23) | eafadeec20956a906d2a90c4900b96ba (23) |
| 54549 | {0,3} {0,5} | 0≥1 0≥2 0≥4 0≥5 1≥4 3≥1 3≥2 3≥4 3≥5 | (0,0) | 0 | 1 | (4,4) | 5 | {2,3} / {2,3} | none | 293e0eeafb7744b186bf85a500504b6a (23) | 1f3395292c2070ad67be4c146acfd2ad (23) |
| 54549 | {1,2} {2,4} | 1≥0 1≥3 1≥4 1≥5 2≥0 2≥3 2≥4 2≥5 | (1,1) | 1 | 0 | (4,4) | 5 | {2,3} / {2,3} | T^ac | f30b63c034194a900810ca99d4b2014c (583) | d94295d64a7b52e1651e8cbc019d60e4 (39) |
| 54549 | {1,3} {1,5} {3,4} {4,5} | 1≥0 1≥2 1≥4 1≥5 3≥0 3≥2 3≥4 3≥5 | (1,1) | 1 | 3 | (4,4) | 5 | {0,2} / {0,2} | T^ac | a8ea661da4a6794346d4c68c069b26a9 (251) | c752e13a371e3460c4be820e54fd4fbc (36) |
| 54549 | {1,4} | 1≥0 1≥2 1≥3 1≥4 1≥5 4≥0 4≥2 4≥3 4≥5 | (1,1) | 1 | 3 | (4,4) | 5 | {0,2} / {0,2} | T^ac | a17b4ba6aa56a9fd42ec71b35497554c (316) | 27724e53f0c5e6af81917f3cfc6bd627 (42) |
| 54549 | {2,3} {2,5} | 1≥4 2≥0 2≥1 2≥4 2≥5 3≥0 3≥1 3≥4 3≥5 | (3,3) | 3 | 1 | (4,4) | 5 | {0,2} / {0,2} | T^ac | ad2becdee6038bc68559ade9da1bb908 (254) | ce00f0fcda173e3aee389a52dc3e771e (41) |
| 54549 | {3,5} | 1≥4 3≥0 3≥1 3≥2 3≥4 5≥0 5≥1 5≥2 5≥4 | (3,3) | 3 | 1 | (4,4) | 5 | {0,2} / {0,2} | T^ac | 3cab91a7478752ba1b796aec97308ba1 (196) | 2b991fbc3e53af0894682a4c8022feb9 (39) |
| 250988 | {0,1} {0,2} {1,5} {2,5} | 0≥2 0≥3 0≥4 0≥5 1≥2 1≥3 1≥4 1≥5 3≥4 | (0,0) | 0 | 1 | (4,4) | 5 | {2,3} / {2,3} | T^ac | 26139715b2e49db9b6209569b31b7bbf (275) | 74a4971555b5db38a0eecba8e86266f3 (36) |
| 250988 | {0,3} {0,4} {3,5} {4,5} | 0≥1 0≥2 0≥4 0≥5 1≥2 3≥1 3≥2 3≥4 3≥5 | (0,0) | 0 | 3 | (4,4) | 5 | {1,2} / {1,2} | T^ac | 281b987e87c3639cbf77710d328085fc (213) | d5a8df11d31c9a96998dc21f7525f482 (27) |
| 250988 | {0,5} | 0≥1 0≥2 0≥3 0≥4 0≥5 1≥2 3≥4 5≥1 5≥2 5≥3 5≥4 | (0,0) | 0 | 3 | (4,4) | 5 | {1,2} / {1,2} | T^ac | 1dcf956f92b0535c1e1aa9e6e76a276e (271) | b292ed9e46aa380cc717988928bce056 (34) |
| 250988 | {1,2} | 0≥5 1≥0 1≥2 1≥3 1≥4 1≥5 2≥0 2≥3 2≥4 2≥5 3≥4 | (0,0) | 0 | 1 | (4,4) | 5 | {2,3} / {2,3} | none | afa5d0cfb33b91d895f5880f4ef7f860 (25) | b577a6ba46630713af69bbd31b3616bc (25) |
| 250988 | {1,3} {1,4} {2,3} {2,4} | 0≥5 1≥0 1≥2 1≥4 1≥5 3≥0 3≥2 3≥4 3≥5 | (3,3) | 3 | 0 | (4,4) | 5 | {1,2} / {1,2} | T^ac | e4b583cffc97020a04118884eccfaf0e (167) | 9d8c9ad3d21e6bf07c0641961ffd7a4f (36) |
| 250988 | {3,4} | 0≥5 1≥2 3≥0 3≥1 3≥2 3≥4 3≥5 4≥0 4≥1 4≥2 4≥5 | (3,3) | 3 | 0 | (4,4) | 5 | {1,2} / {1,2} | T^ac | 93b5efe5765d76375cd2c4cc8043147c (155) | 18d20ba81c7166e110ee250bf64f2862 (38) |

Status of the region cover for the 19 classes (number of orbits; orbits closed; orbits open; an orbit is named by its first pair):

| class | orbits | closed | open |
|---|---|---|---|
| 2867 | 5 | {0,1} {0,3} | {1,2} {1,3} {3,4} |
| 2868 | 7 | {0,1} {0,2} {0,3} {1,2} {1,3} | {2,3} {3,4} |
| 5103 | 8 | {0,1} {0,2} {0,5} {1,2} {1,3} {2,4} | {1,5} {2,5} |
| 5104 | 11 | {0,1} {0,2} {0,4} {0,5} {1,2} {1,3} {1,4} {2,4} {4,5} | {1,5} {2,5} |
| 5405 | 8 | {0,1} {0,2} {0,5} {1,2} {1,3} | {1,5} {2,4} {2,5} |
| 8493 | 11 | {0,1} {0,2} {0,4} {0,5} {1,2} {1,3} {1,4} {1,5} {2,4} {4,5} | {2,5} |
| 8494 | 8 | {0,1} {0,2} {0,4} {1,3} {1,4} {2,4} {4,5} | {1,2} |
| 47638 | 7 | {0,1} {0,2} {0,4} {0,5} {2,3} {2,4} {4,5} | – |
| 47639 | 8 | {0,1} {0,2} {0,5} {1,4} | {1,2} {1,5} {2,3} {2,5} |
| 47640 | 11 | {0,1} {0,2} {0,4} {0,5} {1,2} {1,4} {1,5} {2,3} {2,4} | {2,5} {4,5} |
| 47645 | 6 | {0,1} {0,2} {0,4} {2,3} {2,4} {4,5} | – |
| 47647 | 11 | {0,1} {0,2} {0,4} {0,5} {1,2} {1,5} {2,3} {2,4} {2,5} {4,5} | {1,4} |
| 47650 | 7 | {0,1} {0,2} {0,4} {2,3} {2,4} {4,5} | {0,5} |
| 49934 | 8 | {0,1} {0,2} {0,5} {1,2} {1,4} {2,3} | {1,5} {2,5} |
| 54549 | 8 | {0,1} {0,2} {0,3} {1,2} {1,3} {1,4} {2,3} {3,5} | – |
| 55976 | 8 | {0,1} {0,2} {0,3} {1,3} {1,4} {1,5} {3,5} | {0,5} |
| 55977 | 7 | {0,1} {0,2} {0,3} {1,3} {1,4} {3,5} | {0,5} |
| 55979 | 11 | {0,1} {0,2} {0,3} {1,3} {1,4} {1,5} {3,5} | {0,5} {1,2} {2,3} {2,5} |
| 250988 | 6 | {0,1} {0,3} {0,5} {1,2} {1,3} {3,4} | – |

Second pass on the open regions (`ns_comb.py`, `ns_comb.jsonl`; diagonal mode 100 s and full mode 300 s per region, with the
hypothesis m ≤ θλ where Proposition 12.4 covers m ≥ θλ, otherwise full mode only): 47647 {1,4}: full open; 8494 {1,2} with m ≤ 2/5 λ: diag open, full open; 8494 {2,4} with m ≤ 2/5 λ: diag closed; 47650 {0,5}: full open; 5104 {1,5} with m ≤ 3/5 λ: diag open, full open; 5104 {2,5} with m ≤ 3/5 λ: diag open, full open.
A region reported open after a budget is not final.

### 12.8 Kinds of certificates and coverage depth of the closures of this round

The closures of record of round 4 are: Theorem 11.2 (two files), Theorem 12.3 (75 pairs, 150 files), Theorem 12.5 (27 pairs), and the
partial results of Proposition 12.4 (20 pairs). `ns_depth.py` reads the 246 files: every file has exactly one mixed row, a **zero row** (coefficients −1
on types, no D-part), no join node, and no other mixed row. No triangle-rule row (Lemma T, §1–§2) and no row with a D-part is used
in any of them. The coverage depth in the sense of the lead's note (number of words of the parent node + number of words chosen at
one common row − 1; without join nodes this is the number of words of the parent node) is 2 for 144 files (node 1 below (u, v): all
C2 files and the C1 files without tree) and 3 for 102 files (C1 with T^{ac}: conditional words below (u, v, w)). The largest value
is 3. The argument of Proposition 12.2 itself uses the family through two coverage steps of depth 2 (one word w′ with colour c on one
row of R_T; one word w with colour a on one row of R_Z) and one hexagon on the words (W, w′, w) with W ∈ {u, v}.
Class 10 (support 8) is closed by the round-2 file `certs/s8_small_32_none.json`: a plain instance of 4 nodes, no mixed row, depth 3.
The thresholded instances of §12.7(b) have a mixed row with a D-part (a hypothesis on one word, not the triangle rule); none of them
is part of a closure.

### 12.9 Status of the 95 classes of the list after round 4

Closed (Certified, not refereed): 75 by Theorem 12.3, 4 by Theorem 12.5 (47638, 47645, 54549, 250988), and class 10 by §9.6. Open: 15
(2867, 5103, 5104, 5405, 8493, 8494, 47639, 47640, 47647, 47650, 49934, 55976, 2868, 55977, 55979), with the partial results of §12.7. No closure of this document for these classes uses the triangle rule.

### 12.10 Addendum (28 Nov, 20:30 UTC): results of the job list, classes 8493 and 8494, and a precision on 8494

The job list `pc_jobs/LQT_resist_pc/jobs.jsonl` (group A: C1 instances with T^{ac} left UNKNOWN in §12.7, now with a 1 h cap) returned
13 INFEASIBLE instances so far: A0022 class 5103 25 (4484 cuts); A0030 class 5405 24 (3633 cuts); A0036 class 8493 25 (1859 cuts); A0038 class 8493 25 (2124 cuts); A0040 class 8493 25 (2080 cuts); A0042 class 8494 12 (719 cuts); A0044 class 8494 12 (716 cuts); A0048 class 55979 12 (679 cuts); A0050 class 55979 12 (969 cuts); A0052 class 55979 12 (905 cuts); A0054 class 55979 12 (1374 cuts); A0062 class 47639 23 (491 cuts); A0019 class 5103 25 (4756 cuts). `pc_import.py` copied the 26 files to `certs/pc_<name>`; all pass both verifiers and `ns_stmt.py`
(hypotheses "region(d,c₂)" or "region(d,c₂)+order", zero rows only, coverage depth 3; `pc_import.jsonl`).

**Theorem 12.5, extended (Certified, not refereed).** Classes 8493 and 8494 are excluded for every N, by the argument of Theorem 12.5:
every orbit of the region cover has a verified pair (8493: 11 orbits; 8494: 8 orbits).
**Class 8494 needs Proposition 12.4.** One of its orbits ({2,4}) is closed only under the extra hypothesis m ≤ 2/5 λ; the tables of
that orbit with m ≥ 2/5 λ are excluded by the m-interval pairs of Proposition 12.4 for class 8494 (intervals [2/5, 3/5], [3/5, 4/5], [4/5, 1]).
The 8 orbit pairs alone do not cover D-space. `ns_reg_closed.json` names these files in the field `completed_by_m_intervals`. Class
8493 and the four classes of §12.7(d) use no such hypothesis.

| class | orbit of {d,c₂} | hypotheses | Z | r | a | T | c | U pair / V pair | tree | C1 md5 (cuts) | C2 md5 (cuts) |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 8493 | {0,1} {0,3} | 0≥2 0≥3 0≥4 0≥5 1≥2 1≥3 1≥4 1≥5 | (0,0) | 0 | 1 | (4,4) | 5 | {2,3} / {2,3} | none | b4ba3a9f04ed65920c09b94bb5e1d675 (22) | f68a942362e99adf57d523381968c9e2 (22) |
| 8493 | {0,2} | 0≥1 0≥3 0≥4 0≥5 1≥3 2≥1 2≥3 2≥4 2≥5 | (0,0) | 0 | 1 | (4,4) | 5 | {2,3} / {2,3} | none | df4315ef5b3e56aad290c7e645154f88 (22) | 75e98d25543646779b96dd8111ccea27 (22) |
| 8493 | {0,4} | 0≥1 0≥2 0≥3 0≥5 1≥3 4≥1 4≥2 4≥3 4≥5 | (0,0) | 0 | 1 | (4,4) | 5 | {2,3} / {2,3} | none | d4ecf7cd04765d225e566f87b5f681d9 (22) | 7ee7cc4ff61b1f63cc0504563e2f124c (22) |
| 8493 | {0,5} | 0≥1 0≥2 0≥3 0≥4 1≥3 5≥1 5≥2 5≥3 5≥4 | (0,0) | 0 | 1 | (4,4) | 5 | {2,3} / {2,3} | none | fbd0b0f84877fcdb0371326978cf2871 (22) | d876c0022d01a608dc944f7bd62e4a5f (22) |
| 8493 | {1,2} {2,3} | 1≥0 1≥3 1≥4 1≥5 2≥0 2≥3 2≥4 2≥5 | (0,0) | 0 | 1 | (4,4) | 5 | {2,3} / {2,3} | none | 1509c2a0be1b9c9714c64a33786e1d90 (22) | 1880bc36c58c9c5fa5061b8ce38d3820 (22) |
| 8493 | {1,3} | 1≥0 1≥2 1≥3 1≥4 1≥5 3≥0 3≥2 3≥4 3≥5 | (1,1) | 1 | 3 | (4,4) | 5 | {0,2} / {0,2} | none | 64ac3e0eaf9b53ae23f717f12aefd9ec (22) | 2ecdac8753878c26a6cbef005a9eefab (40) |
| 8493 | {1,4} {3,4} | 1≥0 1≥2 1≥3 1≥5 4≥0 4≥2 4≥3 4≥5 | (1,1) | 1 | 3 | (4,4) | 5 | {0,2} / {0,2} | none | 6bd4befb431965457d4c3fe6d02efa75 (22) | 6afb68d2f7c92318aebbce42613a6386 (43) |
| 8493 | {1,5} {3,5} | 1≥0 1≥2 1≥3 1≥4 5≥0 5≥2 5≥3 5≥4 | (1,1) | 1 | 3 | (4,4) | 5 | {0,2} / {0,2} | none | d159665e2700362e46f2e2ae6d711119 (22) | 9f43f62ba4b3d31caa7528dd6075f46d (34) |
| 8493 | {2,4} | 1≥3 2≥0 2≥1 2≥3 2≥5 4≥0 4≥1 4≥3 4≥5 | (0,0) | 0 | 1 | (4,4) | 5 | {2,3} / {2,3} | none | c970595dffda501e7908a72dc6d1df5b (22) | c945cdda260a42125d0bf2dd9c2267be (22) |
| 8493 | {2,5} | 1≥3 2≥0 2≥1 2≥3 2≥4 5≥0 5≥1 5≥3 5≥4 | (1,1) | 1 | 5 | (2,2) | 4 | {0,3} / {0,3} | T^ac | ff61254d00834b101e39be28e2985c5a (1859) | a38b7214823e0f4a11f7f723c49f7ec9 (38) |
| 8493 | {4,5} | 1≥3 4≥0 4≥1 4≥2 4≥3 5≥0 5≥1 5≥2 5≥3 | (4,4) | 4 | 1 | (3,3) | 5 | {0,2} / {0,2} | T^ac | 7099390ed7a5f43a2d85fcfd2448da29 (76) | 49ab892338dff9e192c1230b5d25b830 (45) |
| 8494 | {0,1} {0,3} | 0≥2 0≥3 0≥4 0≥5 1≥2 1≥3 1≥4 1≥5 4≥5 | (0,0) | 0 | 1 | (4,4) | 5 | {2,3} / {2,3} | none | a666270823879e32545e10f81f68a1fe (23) | 281c5707e93def2dda4df73b5b30b88d (23) |
| 8494 | {0,2} | 0≥1 0≥3 0≥4 0≥5 1≥3 2≥1 2≥3 2≥4 2≥5 4≥5 | (0,0) | 0 | 1 | (4,4) | 5 | {2,3} / {2,3} | none | 86f36894ec1461a9cce2895a91d53b2f (23) | 596e3dc9d53cf51a5c431e86360d197e (23) |
| 8494 | {0,4} {0,5} | 0≥1 0≥2 0≥3 0≥5 1≥3 4≥1 4≥2 4≥3 4≥5 | (0,0) | 0 | 1 | (4,4) | 5 | {2,3} / {2,3} | none | 89dc729c68368cf6c128ec64e0d0f89c (23) | d280d066fe1ca6eb41a8c5ca15c8f385 (23) |
| 8494 | {1,2} {2,3} | 1≥0 1≥3 1≥4 1≥5 2≥0 2≥3 2≥4 2≥5 4≥5 | (1,1) | 1 | 0 | (4,4) | 5 | {2,3} / {2,3} | T^ac | fd1b7544e1bcb82f0281f09f4f86f20a (719) | 58858af0a40ac1fc26b8db7855cbdb33 (32) |
| 8494 | {1,3} | 1≥0 1≥2 1≥3 1≥4 1≥5 3≥0 3≥2 3≥4 3≥5 4≥5 | (1,1) | 1 | 3 | (4,4) | 5 | {0,2} / {0,2} | none | 2b8b65d2d8905798c140001b14135586 (23) | ea5775a6069cc8825db3251c60f06805 (36) |
| 8494 | {1,4} {1,5} {3,4} {3,5} | 1≥0 1≥2 1≥3 1≥5 4≥0 4≥2 4≥3 4≥5 | (1,1) | 1 | 3 | (4,4) | 5 | {0,2} / {0,2} | none | 92ec6ffd5288fb4e48d834247b192745 (23) | 471d99f0fbb845c7226334dc3b9b9cc4 (37) |
| 8494 | {2,4} {2,5} | 2≥0 2≥1 2≥3 2≥5 4≥0 4≥1 4≥3 4≥5; m ≤ 2/5 λ | (1,1) | 1 | 2 | (3,3) | 4 | {0,5} / {0,5} | T^ac | a4bc8dbca8a4a4ab039d9abae6dbb2af (231) | bfa3a5c22c971c42436438a54c20f612 (32) |
| 8494 | {4,5} | 1≥3 4≥0 4≥1 4≥2 4≥3 4≥5 5≥0 5≥1 5≥2 5≥3 | (4,4) | 4 | 1 | (3,3) | 5 | {0,2} / {0,2} | T^ac | 9c1558e08945cad4ca9324a2fb734ff8 (84) | 19ae2302fa6e9c03bb78e1823383bcd7 (41) |

Open orbits of the region cover for the 13 classes still open for finite covering families (certificates without sample-family rows):

| class | orbits | open orbits |
|---|---|---|
| 2867 | 5 | {1,2} {1,3} {3,4} |
| 2868 | 7 | {2,3} {3,4} |
| 5103 | 8 | {1,5} |
| 5104 | 11 | {1,5} {2,5} |
| 5405 | 8 | {1,5} {2,5} |
| 47639 | 8 | {1,2} {1,5} {2,5} |
| 47640 | 11 | {2,5} {4,5} |
| 47647 | 11 | {1,4} |
| 47650 | 7 | {0,5} |
| 49934 | 8 | {1,5} {2,5} |
| 55976 | 8 | {0,5} |
| 55977 | 7 | {0,5} |
| 55979 | 11 | {0,5} {2,3} {2,5} |

## 13. Sample-family rows: mass coverage, the average word, averaging functionals (round 5; statements about sample families ONLY)

**Scope.** Everything in this section is about the families J_m of i.i.d. columns of a kernel (BRIDGE.md §1: balanced words on a
probability space of rows, row balance (Br), column balance (Bc), λ = 1/6 of the total mass). The certificates of this section use
rows that hold for such families with probability tending to 1; they do **not** hold for finite covering families of N-words and
prove nothing about (H)_N. Every such file carries the field `family_hyps` and lies in `certs_sf/`; `sf_closed.json` is their list.
Word-level controls on covering families of N-words are not valid controls for them.

### 13.1 The statement used (Lemma D of the lead's NOTE7, and NOTE8 (B1)); what I checked

Let P be a tuple of k columns, g : [6]^(k+1) → ℚ with M = max|g|, G_P(w) = Σ g(σ,a) ν_(P,w)(σ,a). By Fubini and (Br) the mean of G_P
over the columns w is Ḡ_P = Σ_σ ν_P(σ)·(1/6)Σ_a g(σ,a); by Markov applied to G_P + M ≥ 0, a proportion ≥ ε/(2M+ε) of the columns has
G_P(w) ≤ Ḡ_P + ε; given the columns of P the other columns of J_m are independent, so by a union bound over the tuples and
Borel–Cantelli, almost surely for all large m every tuple P of at most d members has such a member w, for each of finitely many g.
I checked NOTE7 §1–2 and NOTE8 §1 and found no error in the statements used. Remarks:
1. The mass-coverage constant: E X = s/6 and 0 ≤ X ≤ s give P(X ≥ s/12) ≥ 1/11 (the note says 1/12; both suffice).
2. Mode cases of NOTE7 §2: D(B₁×B₂) = 2λ for same/same and for mixed/mixed, λ for the two same/mixed cases.
3. Mass coverage cannot be imposed on the word w of C1 in the row dichotomy relative to D(Z): in Theorem T4 of the bridge that word
   covers the class of the type (Z, r) of (u, v, w′), whose mass has no lower bound. It is available for w′ (the node of C2) and for
   the conditional words. (It is not used in the closures below.)
4. One row per word: no averaging row is combined with another probabilistic row on the same word. A zero row of the dichotomy
   and coverage requirements are not probabilistic rows.
5. NOTE8 §3 (mirror rule): the case split on t is free, but a class closed for the minimum-agreement pair is not thereby closed
   for the maximum-agreement pair; every class would have to be closed again for the pair that is analysed.

### 13.2 The rows in the engine (`sfam.py`, `bary.py`)

All are mixed rows of §2 (Theorem 2.3), written with λ = a line sum of D:
- **(MC)** for a coverage node n = cov(P, σ, a): under the root 12·μ_n(s,a) − D(s) ≥ 0; deeper 12·μ_n(σ,a) − Σ_b μ_n(σ,b) ≥ 0.
- **(AW)** average word w: 101·(line 0 of D) − 50·agr(u,w) − 50·agr(v,w) ≥ 0, i.e. agr(u,w) + agr(v,w) ≤ 2λ(1 + 1/100).
- **(AVG)** a general functional g with integer values: −6·Σ g(τ)μ_w(τ) + Σ_s (Σ_m g(s,m))·D(s) + E·(line 0 of D) ≥ 0, i.e.
  G(w) ≤ Ḡ + Eλ/6; the mean is an exact linear form in D, so the row is valid on a whole region.
- **Six cases.** An engine node needs a requirement. The word w of an averaging row has some colour on the rows of the cell (0,0),
  so the instance is run for each requirement "type ((0,0), c) present", c = 0..5; the six cases are exhaustive.
- Region hypotheses on t = agr(u,v) = Σ_g D(g,g): t ≥ 2λ(1+1/50) is Σ 50·D(g,g) ≥ 102λ; t ≤ 2λ(1+1/50) is the reverse. Both are
  invariant under every renaming of colours, so the order of §12.2 and the region cover of §8 may be used inside them.
**Verifiers.** `tqverify.py` accepts these rows unchanged (they are ordinary mixed rows, also on conditional nodes). REF_31's verifier
accepts them too, but refuses a JSON with an unknown top-level field; `ns_verify.py` gives it a copy of the file without
`family_hyps`, which is an annotation and no part of the instance. No verifier was changed. `sf_stmt.py` (no shared code) checks, for
a file with one averaging row, that the D-part of the row is exactly the mean of the type part plus a positive multiple of λ, that
the node is one of the six cases, and reports the hypotheses.

### 13.3 Result for the 13 classes that are open for finite families

**Theorem 13.1 (Certified for sample families, not refereed).** Let J be a family to which the bridge applies: generic, covering to
depth 3, and with the property of §13.1 (Lemma D) for the finitely many averaging functionals g of the certificates **and for their
images g∘π under all permutations π of the colours, with or without the exchange of u and v** (the proof renames the colours
first, for the order and for the orbit representatives, so the row is applied to the renamed family; correction asked by REF_41).
The statement of record for how such certificates enter the Main Theorem is the lead's `LEAD_PM/NOTE9_main_theorem_with_sample_rows.md`
(version 2). Then J has no pair of record whose
table has the support of class 2867, 2868, 5103, 5104, 5405, 47639, 47640, 47647, 47650, 49934, 55976, 55977 or 55979.
*Proof.* Assume the order (§12.2). (hi) If t ≥ 2.04λ: the average word exists (§13.1 with g = agreement with u plus agreement with v,
mean 2λ, ε = λ/50); it has some colour on the cell (0,0); the six files of the class certify that each case is impossible. With
the rule of record this is NOTE7 §2: the word is split-compatible with u and with v, which the support does not allow. (lo) If
t ≤ 2.04λ: either one pair (C1, C2) of Proposition 12.2 with the hypotheses order and t ≤ 2.04λ (nine classes), or the region
cover of §8: every orbit has a pair valid for all t (named in the table after this proof), or a pair with the hypothesis t ≤ 2.04λ, or six averaging
files with a functional g found by the loop of §13.4 (one orbit each for 47639, 47640, 49934). ∎

Files of every orbit for the four classes closed through the region cover (the first pair of each orbit is named; `sf_closed.json` has
the same data; an orbit is named by its first pair {d,c₂}; correction asked by REF_41: these files were cited before only as
`ns_reg_closed.json`, which lists closed classes only):

| class | orbit | kind and hypotheses | files (in `certs/`, averaging files in `certs_sf/`) | md5 (C1 / C2) |
|---|---|---|---|---|
| 5103 | {0,1} | plain pair, all t, region(0,1) | `c5103_act01s_C1_z00a1_u23v23_none.json`, `c5103_act01s_C2_t44c5_z00r0.json` | 92436759e0dd009b96145c2397794036 / 7392b5388d0e85a72aa932d5947e7ed0 |
| 5103 | {0,2} | plain pair, all t, region(0,2)+order | `c5103_act02s_C1_z00a1_u23v23_none.json`, `c5103_act02s_C2_t44c5_z00r0.json` | 1c7ec4c2750aad660f83bd607b6d244b / b82324c047d9c814e12a704ca1a83a00 |
| 5103 | {0,5} | plain pair, all t, region(0,5)+order | `c5103_act05s_C1_z00a1_u23v23_none.json`, `c5103_act05s_C2_t44c5_z00r0.json` | 874603b42b0e1f68af3972d8dc1d399a / 04ac2387108c3d5d938f043572c55392 |
| 5103 | {1,2} | plain pair, all t, region(1,2) | `c5103_act12s_C1_z11a3_u02v02_none.json`, `c5103_act12s_C2_t44c5_z11r1.json` | ff1f92e3528da2daffeaf52a0b4f1a2c / 76474586715269cf8aac0bee586a4f8f |
| 5103 | {1,3} | plain pair, all t, region(1,3)+order | `c5103_act13s_C1_z11a3_u02v02_none.json`, `c5103_act13s_C2_t44c5_z11r1.json` | c63fa75a55e1b6dc2ab4901c03d43e54 / c570a36851e73f409de27b9a8d2befe8 |
| 5103 | {1,5} | plain pair, region + order + t ≤ 2.04λ | `c5103_act15_tlos_C1_z55a1_u02v02_ac.json`, `c5103_act15_tlos_C2_t33c4_z55r5.json` | 5797812d3fac732739bff6fdc9e5c985 / f86318febbae623f49cf9d1c3f29d8e5 |
| 5103 | {2,4} | plain pair, all t, region(2,4)+order | `c5103_act24s_C1_z22a4_u01v01_none.json`, `c5103_act24s_C2_t33c5_z22r2.json` | 9bd671346d1900836d0bfd9ba7eb2390 / f1f88ff0fe7b0bda190c3793f0e1bb8b |
| 5103 | {2,5} | plain pair, all t, region(2,5)+order | `pc_A0022_C1_z55a4_u02v02_ac.json`, `pc_A0022_C2_t11c3_z55r5.json` | a195d4c012c6c1ca6e607950200bb2b6 / 7f79bc387fc10bc8312b9474ca1a465b |
| 47639 | {0,1} | plain pair, all t, region(0,1)+order | `c47639_act01s_C1_z00a1_u23v23_none.json`, `c47639_act01s_C2_t44c5_z00r0.json` | 72f2630f8b968461585993f89fa4f638 / e720364879870fe37d154357611786cd |
| 47639 | {0,2} | plain pair, all t, region(0,2) | `c47639_act02s_C1_z00a1_u23v23_none.json`, `c47639_act02s_C2_t44c5_z00r0.json` | d711380b52f601aea6da3b88acfffa25 / 4346e1b47fb1a83a984b9a5c489dc867 |
| 47639 | {0,5} | plain pair, all t, region(0,5)+order | `c47639_act05s_C1_z55a0_u12v12_none.json`, `c47639_act05s_C2_t33c4_z55r5.json` | dc86a1d953114196a9946def4fa4535a / d5ebe43428d9b2b68a5b1b5983ace937 |
| 47639 | {1,2} | plain pair, region + order + t ≤ 2.04λ | `c47639_act12_tlos_C1_z11a2_u04v04_ac.json`, `c47639_act12_tlos_C2_t33c5_z11r1.json` | f152a583b73c30d35a3e8a735e78b206 / 81105201d8f0151384d4ad627948f260 |
| 47639 | {1,4} | plain pair, all t, region(1,4)+order | `c47639_act14s_C1_z11a4_u02v02_none.json`, `c47639_act14s_C2_t33c5_z11r1.json` | 770166ce892d93446d291071aca67641 / bd7eba706c51257759e26c5767c5635b |
| 47639 | {1,5} | plain pair, region + order + t ≤ 2.04λ | `c47639_act15_tlos_C1_z55a0_u12v12_ac.json`, `c47639_act15_tlos_C2_t33c4_z55r5.json` | 001276ae68871a9300d9fba245614b69 / 5f351e16dad485e966bf0f4ba0b3e10b |
| 47639 | {2,3} | plain pair, all t, region(2,3)+order | `pc_A0062_C1_z22a3_u05v05_ac.json`, `pc_A0062_C2_t11c4_z22r2.json` | 6a982d5d05f284fbb5e79e6586f4b4b5 / 2cd1ae3f41c458fc8c8f5a7a3989f05e |
| 47639 | {2,5} | six averaging files, order + region + t ≤ 2.04λ | `c47639_act25_tlos_AVG_c0.json` … `c5` | 777d4cf862c07d522d5a5f9b2fcb5dd2 (case 0) |
| 47640 | {0,1} | plain pair, all t, region(0,1)+order | `c47640_act01s_C1_z00a1_u23v23_none.json`, `c47640_act01s_C2_t44c5_z00r0.json` | 154cfdafc464c73b182bfb0eb3db6d97 / 73d438381fe0bd924a398cb338c3e80f |
| 47640 | {0,2} | plain pair, all t, region(0,2) | `c47640_act02s_C1_z00a1_u23v23_none.json`, `c47640_act02s_C2_t44c5_z00r0.json` | 0b02bab3dcab2627b15da300da9d8484 / 3dd9c41c277c933944cdfcf7c201f92e |
| 47640 | {0,4} | plain pair, all t, region(0,4)+order | `c47640_act04s_C1_z00a1_u23v23_none.json`, `c47640_act04s_C2_t44c5_z00r0.json` | 87bb84823178713878aef65edebe7770 / 6feb0a6c12134e474b5f5ffa2370967d |
| 47640 | {0,5} | plain pair, all t, region(0,5)+order | `c47640_act05s_C1_z55a0_u12v12_none.json`, `c47640_act05s_C2_t33c4_z55r5.json` | 54887de76e37dbb7a34279490d2cb518 / 39321ff1f2676ba812ef3c6cbef9b51d |
| 47640 | {1,2} | plain pair, all t, region(1,2) | `c47640_act12s_C1_z00a1_u23v23_none.json`, `c47640_act12s_C2_t44c5_z00r0.json` | 5c502fc0018b75ea3828f8cc639a906f / a2860b8f23479247f046c071044b182e |
| 47640 | {1,4} | plain pair, all t, region(1,4)+order | `c47640_act14s_C1_z44a1_u02v02_none.json`, `c47640_act14s_C2_t33c5_z44r4.json` | 2260ca630cd937d863f977bd91db4733 / e8ba6c0b816af97f4596d37ef3d1a854 |
| 47640 | {1,5} | plain pair, all t, region(1,5)+order | `c47640_act15s_C1_z00a1_u23v23_none.json`, `c47640_act15s_C2_t44c5_z00r0.json` | ec05a1e73b84c8e57c160325efada3f5 / d7e3c62b0379660738ea505c8e03fb8b |
| 47640 | {2,3} | plain pair, all t, region(2,3)+order | `c47640_act23s_C1_z22a5_u01v01_ac.json`, `c47640_act23s_C2_t33c4_z22r2.json` | 9ce0c4c7d3d7e2a65e5fb08acb2cc4dc / c3b6d5862e007298f3406e1d8922fbbd |
| 47640 | {2,4} | plain pair, all t, region(2,4) | `c47640_act24s_C1_z22a4_u01v01_ac.json`, `c47640_act24s_C2_t33c5_z22r2.json` | 199ad9e7b4dc4472708253bc62d514ef / 465763f56c25919f37f65b4a3c502b61 |
| 47640 | {2,5} | six averaging files, order + region + t ≤ 2.04λ | `c47640_act25_tlos_AVG_c0.json` … `c5` | 54e802e1237d13f8b8c66fb2297ea436 (case 0) |
| 47640 | {4,5} | plain pair, region + order + t ≤ 2.04λ | `c47640_act45_tlos_C1_z55a0_u12v12_ac.json`, `c47640_act45_tlos_C2_t33c4_z55r5.json` | 93e9c0d13fbed61955b5f6bd8c4a55c1 / c2fbd1bab23573f90eca9b4319ca510b |
| 49934 | {0,1} | plain pair, all t, region(0,1)+order | `c49934_act01s_C1_z00a1_u23v23_none.json`, `c49934_act01s_C2_t44c5_z00r0.json` | 6e807bc10c4b7ce8768a5f5ea8150980 / 0438d2abc98c64ed3a4b7cd6b0a0be2e |
| 49934 | {0,2} | plain pair, all t, region(0,2)+order | `c49934_act02s_C1_z00a1_u23v23_none.json`, `c49934_act02s_C2_t44c5_z00r0.json` | 4df6ea9bffeaed2335ef7e913f610355 / b815d0ac9dec09cbcea6f6402a045999 |
| 49934 | {0,5} | plain pair, all t, region(0,5)+order | `c49934_act05s_C1_z55a0_u12v12_none.json`, `c49934_act05s_C2_t33c4_z55r5.json` | 159f930984cb237b71b2afd2c051cb0b / 6ec44043b37931228953e0001b0e9510 |
| 49934 | {1,2} | plain pair, all t, region(1,2) | `c49934_act12s_C1_z11a2_u03v03_ac.json`, `c49934_act12s_C2_t44c5_z11r1.json` | 811c352888bb48b1a97136cff4d2c732 / da1cd54f6c2f79f2c9ad369d525e24ae |
| 49934 | {1,4} | plain pair, all t, region(1,4)+order | `c49934_act14s_C1_z11a5_u02v02_ac.json`, `c49934_act14s_C2_t33c4_z11r1.json` | 9a4d0f4cf6fbfef715f962f46372eb0f / 02d5d050086b263b43e05f57426d8cd6 |
| 49934 | {1,5} | six averaging files, order + region + t ≤ 2.04λ | `c49934_act15_tlos_AVG_c0.json` … `c5` | 46fd564a9d1519cb2533e6580ec0118e (case 0) |
| 49934 | {2,3} | plain pair, all t, region(2,3)+order | `c49934_act23s_C1_z22a1_u03v03_ac.json`, `c49934_act23s_C2_t44c5_z22r2.json` | 1f6f5f4683f1316a599b91e89af346d9 / 2a9b9e81536ebe83089baeb8ddf3a496 |
| 49934 | {2,5} | plain pair, region + order + t ≤ 2.04λ | `c49934_act25_tlos_C1_z55a0_u13v13_ac.json`, `c49934_act25_tlos_C2_t22c4_z55r5.json` | 327488e665c41d2c3cd87116f98e0aab / a24e475dc9201a617bb24a1aeaa6e2c1 |


`sf_table.py` assembles this from the verification and form-check records and lists a class only if every item is present
(`sf_closed.json`). Files: `certs_sf/c<class>_thi_AW_s00c<c>_none.json` (90 files for the 15 classes, 2 nodes each),
`certs/c<class>_free_tlos_*`, `certs/c<class>_act<d><c₂>_tlos_*`, `certs_sf/c<class>_act<d><c₂>_tlos_AVG_c<c>.json` (18 files). All
108 sample-family files: both verifiers s UNSATISFIABLE / s VERIFIED, `sf_stmt.py` ok (90 of kind AW, 18 of kind AVG).

| class | AW, t ≥ 2.04λ: md5 of case c = 0 (cuts of the six cases) | t ≤ 2.04λ |
|---|---|---|
| 2867 | 936886059482953608d68d3f6511d8a6 (41/34/34/32/32/32 cuts) | one plain pair, order + t ≤ 2.04λ: `c2867_free_tlos_C1_z33a1_u04v04_ac.json` 1c8777f8a95eed57bec0612769141735, `c2867_free_tlos_C2_t22c5_z33r3.json` 3fcad8d9569c61e2a876e98b4788ac74 |
| 2868 | a38aace7823544456a62337ddc00d8ae (36/26/28/26/26/26 cuts) | one plain pair, order + t ≤ 2.04λ: `c2868_free_tlos_C1_z33a0_u12v12_ac.json` 0a2acbfa4254a2ad2b4dfe8b17e48192, `c2868_free_tlos_C2_t44c5_z33r3.json` 84e671377e1610fc0492c8b3c9010990 |
| 5103 | a6908af9385d325089fd52567fc95ad4 (40/36/41/34/39/31 cuts) | region cover; the other orbits by pairs valid for all t (table after the proof); orbit {1,5}: plain pair with t ≤ 2.04λ, `c5103_act15_tlos_C1_z55a1_u02v02_ac.json` 5797812d3fac732739bff6fdc9e5c985, `c5103_act15_tlos_C2_t33c4_z55r5.json` f86318febbae623f49cf9d1c3f29d8e5 |
| 5104 | 2719ecd538e39d1ed1593069d00c84f3 (38/36/39/36/41/31 cuts) | one plain pair, order + t ≤ 2.04λ: `c5104_free_tlos_C1_z55a1_u04v04_ac.json` 4493cb474bbd6dca28acb13ac4ba105f, `c5104_free_tlos_C2_t22c3_z55r5.json` b1d23be02ecd22a96336c37597b1b950 |
| 5405 | 00c591eb228e0e92f1861f83c8f71b59 (39/33/41/33/42/33 cuts) | one plain pair, order + t ≤ 2.04λ: `c5405_free_tlos_C1_z55a1_u02v02_ac.json` d97a3144d6f103d967bffd7e72c9b593, `c5405_free_tlos_C2_t33c4_z55r5.json` 22d7bb7c807835171373d456b5a249fa |
| 47639 | d3736830c349b5e4efcf9c9c8039bf71 (48/39/33/36/38/27 cuts) | region cover; the other orbits by pairs valid for all t (table after the proof); orbit {1,2}: plain pair with t ≤ 2.04λ, `c47639_act12_tlos_C1_z11a2_u04v04_ac.json` f152a583b73c30d35a3e8a735e78b206, `c47639_act12_tlos_C2_t33c5_z11r1.json` 81105201d8f0151384d4ad627948f260; orbit {1,5}: plain pair with t ≤ 2.04λ, `c47639_act15_tlos_C1_z55a0_u12v12_ac.json` 001276ae68871a9300d9fba245614b69, `c47639_act15_tlos_C2_t33c4_z55r5.json` 5f351e16dad485e966bf0f4ba0b3e10b; orbit {2,5}: six averaging files `c47639_act25_tlos_AVG_c0.json` … c5 (md5 of c0: 777d4cf862c07d522d5a5f9b2fcb5dd2; 504/175/337/323/180/133 cuts) |
| 47640 | d728f487676137d120c4f686cbee8713 (42/39/39/39/41/29 cuts) | region cover; the other orbits by pairs valid for all t (table after the proof); orbit {2,5}: six averaging files `c47640_act25_tlos_AVG_c0.json` … c5 (md5 of c0: 54e802e1237d13f8b8c66fb2297ea436; 579/215/400/389/193/140 cuts); orbit {4,5}: plain pair with t ≤ 2.04λ, `c47640_act45_tlos_C1_z55a0_u12v12_ac.json` 93e9c0d13fbed61955b5f6bd8c4a55c1, `c47640_act45_tlos_C2_t33c4_z55r5.json` c2fbd1bab23573f90eca9b4319ca510b |
| 47647 | 9f473cc5c3b4cfdd07e3065ea641ebbe (43/36/29/35/33/33 cuts) | one plain pair, order + t ≤ 2.04λ: `c47647_free_tlos_C1_z22a3_u01v01_none.json` 9cb964638439c2647165687e6bc4af34, `c47647_free_tlos_C2_t44c5_z22r2.json` 63ab8382bb6a64e3014593a9289aabcb |
| 47650 | d3eeffa977c198b17002a169bb629d64 (44/39/34/34/34/31 cuts) | one plain pair, order + t ≤ 2.04λ: `c47650_free_tlos_C1_z22a3_u01v01_none.json` c20601ccf114950920bacf3b69b5f28c, `c47650_free_tlos_C2_t44c5_z22r2.json` be5fc1b7d518fce5361ff00bc1969d23 |
| 49934 | 6acfbf8ba66ff232a6c251465625d309 (55/36/41/40/39/31 cuts) | region cover; the other orbits by pairs valid for all t (table after the proof); orbit {1,5}: six averaging files `c49934_act15_tlos_AVG_c0.json` … c5 (md5 of c0: 46fd564a9d1519cb2533e6580ec0118e; 535/307/191/165/292/138 cuts); orbit {2,5}: plain pair with t ≤ 2.04λ, `c49934_act25_tlos_C1_z55a0_u13v13_ac.json` 327488e665c41d2c3cd87116f98e0aab, `c49934_act25_tlos_C2_t22c4_z55r5.json` a24e475dc9201a617bb24a1aeaa6e2c1 |
| 55976 | a09a1451aa8da5e518abf992adbc751e (45/32/35/33/35/30 cuts) | one plain pair, order + t ≤ 2.04λ: `c55976_free_tlos_C1_z11a4_u02v02_none.json` 13d16c6647519b87c7dc416e471eefea, `c55976_free_tlos_C2_t33c5_z11r1.json` 226fd54955755d626c3aa5bd0d28c406 |
| 55977 | edbe2f495ef77a5b9e5a94ded27a4647 (38/35/41/33/36/30 cuts) | one plain pair, order + t ≤ 2.04λ: `c55977_free_tlos_C1_z11a4_u02v02_none.json` cda7ad5394fea4cf213366bde9c32dec, `c55977_free_tlos_C2_t33c5_z11r1.json` 28babd7fd82915432cb17fd5a4c2c87a |
| 55979 | e4e3b273d979a3b2b2c4318552232487 (48/32/37/37/33/32 cuts) | one plain pair, order + t ≤ 2.04λ: `c55979_free_tlos_C1_z11a4_u02v02_none.json` e945ee30167f3154f7069665e0ac84cb, `c55979_free_tlos_C2_t33c5_z11r1.json` e30dbea3f5ac4bf71c7c0c776984e360 |

Only the (hi) part and the three AVG orbits use sample-family rows; coverage depth 2 in those files. Ten classes use the sample
family only through the average word. Controls run on 2867, 47647, 2868 (Evidence): the same node without the AW row is FEASIBLE; with
the AW row and the rule of record off it is FEASIBLE; the region t ≤ 2.04λ is non-empty; the AW cases are also INFEASIBLE without the
order. Mass coverage (MC) is implemented and accepted by both verifiers on test files (`certs/t13_*`), but it is not used in any
closure (rule of NOTE9 v2: no MC row in a closure of record; at most one averaging node per certificate, an ordinary node), and the MC-only scans the lead asked for (L1, T^{ac}, dichotomy with MC) were not run.

### 13.4 The barycentre loop (NOTE8 §2), one word

`bary.py`: pool of feasible node measures of the six cases (the engine's FEASIBLE witnesses, each with its own table D);
linear programme: g ∈ [−1,1]^types maximising the least value of g·(m_i − U_i), U_i = D_i ⊗ uniform; g is rounded to integers
(20g), E chosen below 6 times the margin; the engine is run with the row (AVG); a FEASIBLE witness joins the pool; stop when all six
cases are INFEASIBLE or the margin is 0 (then U is in the hull of the pool and the decomposition is printed). Runs (`bary.jsonl`):

| class | region | scope | t/λ of the start table | outcome | iterations | pool | E | six cases on the whole region |
|---|---|---|---|---|---|---|---|---|
| 47639 | act25_tlos | box | 1.75 | EXCLUDED | 8 | 52 | 58 | FFFFFF |
| 47639 | act25_tlos | region | 1.75 | EXCLUDED | 48 | 289 | 32 | IIIIII |
| 49934 | act15_tlos | region | 2.04 | EXCLUDED | 62 | 357 | 30 | IIIIII |
| 47640 | act25_tlos | region | 1.131 | EXCLUDED | 63 | 359 | 34 | IIIIII |

On a box of ±0.002λ around one table the loop needs 9 iterations; the functional of the box does not work on the region; run on the
whole region (U depends on the witness) it finds one functional per region after 49–64 iterations, with margin 0.54–0.60 in units
of max|g|. The outcome "U in the hull" did not occur, so there is no decomposition to report, and the pair version (B2) was not
needed. The three functionals are in the certificate files (the type part of the row divided by −6) and in `bary.jsonl`.

### 13.5 A valid control for sample-family certificates (proposal; not run)

A finite array c : [N]×[M] → [6] in which every column and every row is balanced is a kernel with the uniform measures. Its M
columns form a family in which the rows of §13.2 hold in the exact averaged form (ε = 0): for every tuple P of columns and every
g, some column has G ≤ Ḡ_P, and every present type is covered with mass ≥ ν_P(σ)/6 on average, so the family is covering to every
depth. A control is therefore: a SAT search for a rainbow-free doubly balanced N×M array that contains a pair of columns of
record with table in a region excluded by a sample-family certificate. A model would refute the certificate or the bridge; UNSAT
at small N, M is weak evidence only.

### 13.6 Not done in round 5

The MC-only scans; trees below the average word; the one-sided average word and two independent average words (implemented in
`sfam.inst_aw`, not needed); the loop on tables with t ≤ 1.02λ as a separate experiment (no feasible table is left in the regions
scanned: the plain pairs and the three functionals close t ≤ 2.04λ for the 13 classes); the control of §13.5.

### 13.7 Theorem 13.1 with the threshold as a parameter (round 6)

The proof of Theorem 13.1 uses the number 2.04 only through two facts: (hi) the six average-word cases are INFEASIBLE on
t ≥ θλ; (lo) the region t ≤ θλ is excluded. Both make sense for any rational θ, and for "no hypothesis on t" (then (lo) is void).
The average-word row is always agr(u,w) + agr(v,w) ≤ 2.02λ (§13.2); only the region hypothesis changes. For θ ≥ 2.04 the word is
split-compatible with u and with v; for 1.02 ≤ θ < 2.04 at least one of the two pairs is forced split-compatible (one agreement is
below 1.01λ < t) and the engine does the case split; with no hypothesis on t the engine finds the six cases infeasible directly.

**Scheme S(θ) (sample families).** A class is closed for sample families by S(θ), θ ∈ {none, 1.02, 2.04}, if, under the order of §12.2:
(hi) six verified average-word files with hypotheses order + t ≥ θλ (order only for θ = none); and, for θ ≠ none,
(lo) EITHER one verified plain pair (C1, C2) of Proposition 12.2 with hypotheses order + t ≤ θλ, OR six verified averaging files
(one functional g, §13.4) with hypotheses order + t ≤ θλ, OR a region cover as in Theorem 13.1.
The argument is that of Theorem 13.1 word for word. Theorem 13.1 is S(2.04) for the 13 classes; the lead's sweep
(`LEAD_PM/aw_sweep/`) shows that S(none) holds for 2867 and 2868 and (hi) of S(1.02) for eight more of them.

### 13.8 The new depth-1 survivors

Target: the 350 classes of `pc_jobs/LQT_resist_pc/jobs_new.jsonl` (309 new depth-1 survivors of the bulk cover, 41 undecided at
depth 1). Pipeline `sf_new.py` per class: S(none); else (hi) at 1.02, else at 2.04; then (lo) by a plain pair (diagonal mode, then
full mode; trees none / T^{ac}; 20 s per instance), else by the loop of §13.4 on the region order + t ≤ θλ (90 iterations at
most). Every file goes through both verifiers and its form check at once. The average-word files were regenerated by the
pipeline (same instance builder as the lead's sweep), so that one table script covers every file.

**Theorem 13.2 (Certified for sample families, not refereed).** Let J be a family as in Theorem 13.1. Then J has no pair of record
whose table has the support of one of the 349 classes of the table below: 71 by S(none); 209 by S(1.02) with a plain pair,
2 by S(1.02) with an averaging functional; 63 by S(2.04) with a plain pair, 3 by S(2.04) with an averaging functional, 1 (class 47651) by S(2.04)
with the region cover (§13.10). The 350th class of the list, 47637, is not closed by files of this lane: it is the matching support 2+2+2,
closed for finite families by L-QD (`LQD/certs/t3_c21_00_11.json`, hypothesis-free, ref1 by REF_29).

`sf_table_new.py` lists a class only if the six average-word files (kind AW in `sf_stmt.py`, six different case colours,
hypotheses = order pairs and the stated bound on t, nothing else) and the pair (`ns_stmt.py`: "free" or "order", t ≤ θλ, no other
hypothesis) or the six averaging files (kind AVG, order + t ≤ θλ) all pass both verifiers. 2686 files in all, 2124 of them
sample-family files (`certs_sf/`, field `family_hyps`); the plain pairs are in `certs/`. Coverage depth: 2 for the sample-family
files and for the pairs without tree, 3 for pairs with T^{ac}. Full data (file names, md5, cuts): `sf_closed_new.json`.
Columns: class; F = forcing; θ; md5 of the average-word file of case c = 0; the (lo) part (md5 of C1 / C2, or of the averaging
file of case 0).

| class | F | θ | AW case 0 md5 | t ≤ θλ |
|---|---|---|---|---|
| 3043 |  | none | 23e891ea282ad3166f8822b5497d1378 | – |
| 3044 |  | none | 32dd8144a55becfaf34ce704fc8eba2c | – |
| 3046 |  | none | 3411383f44facb57cdec5eb6f80f40d4 | – |
| 3047 |  | none | 8f8e2af11ad0cf5940d5c55a1a863d16 | – |
| 3048 |  | none | 1efe5ea3f6b5d319ebe4bdddde321c8c | – |
| 3089 |  | none | b0b3eb9250117f6e407be547dfee6990 | – |
| 3091 |  | none | 424b0fb4613a4c55c13919849eee1a2b | – |
| 3092 |  | none | 300cc61916d18b0ecb09d2fc16921ff0 | – |
| 3094 |  | none | f552b528f31fb2e17a55a5cbd4fb1233 | – |
| 3095 |  | none | a5e61903e4f40f49525875f3007eb92c | – |
| 3098 |  | none | a10a109373c29729703d3c6e4631491f | – |
| 3099 |  | none | 0bd81d0298c1cbf44c9197a8fd912548 | – |
| 3163 |  | none | 62db3215e23dea3930ecbcc4ffeff6e1 | – |
| 3202 |  | none | a69c72789ef46c56f53201e3a81aaa2d | – |
| 3203 |  | none | 4745bb201f930113a0dba93952ac5b83 | – |
| 3210 |  | none | 68636e8e5f2d31d911e2af4658e6c942 | – |
| 4256 |  | 2.04 | ac8ad7ce5bb9169e6b6a948ceae2e6da | pair 0635724413610eda184fa4c74ff691c1 / 149e3e0a95c8ce6e39ff27201e19f678 |
| 4267 |  | 1.02 | 2422b6cde264fe8429c5f1d363f18ae5 | pair bd0d0e0c869b1fa5ecfe5233b3c5b9af / 39e1c2928e197d9e93b2bd08b496802e |
| 4275 |  | 1.02 | a46827d83dfada7c51721ff9723cedcb | pair cdf28b98fec6aea9f43f4e0dd5bd4052 / b5ad925afd883972303d5a8135d64b3a |
| 4278 |  | 1.02 | bee615ab49225aeabf012a39ce9e2566 | pair ec88632a944174e72a43ca43c7eced3c / 16752da1790c244b68cb70ae484315e7 |
| 4279 |  | 1.02 | 8c86e6e83e9ead04ac81726f2329fd97 | pair c23c54ebd18ee9bfd034243ebe479890 / b93f8a6826c6b0882bbf7963878cf7df |
| 4281 |  | 1.02 | 69f547935e29cba92e8d5257abf41da1 | pair 1e249c1a1998177d6a0a1f3051058867 / cf068c10a4aed2698daa5de4dce467ee |
| 4292 |  | 1.02 | 70f855ab5d9b09ce39a55eef614df0a0 | pair 35a73afb50fc314fbb7a12c867459a86 / dbe053fd8b149571798cc7f9113e97ee |
| 4321 |  | 1.02 | f378f1e5c10220c1f815cbc06f07b4fa | pair b0b9f409d471cd2dd8d95050ea31d00a / ea69fb4a5d8880cd5a1482ffe1dadf74 |
| 4324 |  | 1.02 | 2c9a8b014b7d906a4e2c4e5196ad7b4f | pair a9e44b8390848b40930777673516db63 / 6f985e374c038cdeaf5c2be5df1e2e7c |
| 4342 |  | 1.02 | fcfb69b28df7a966b6aea0bfb6b45d9d | pair 128843fa2c850d7fca01df2c471fcbd1 / 1c28c48b21555bf32e6720230a3f8696 |
| 4474 |  | 1.02 | b3d5c18650d4b3dc8ff09a8d236572e8 | pair d853b60bb7ec8d9f22e4676591cd295a / a7faa57ff972e4a797f52b837d9258b7 |
| 4484 |  | 1.02 | aa7f9e8146bc01c0250df64060dc3dc0 | pair d17544163171f6765f5964f318303a63 / 2332c27166edd888d169608eb4ba989d |
| 4487 |  | 1.02 | 60abff0bf0c146354d97d6145c642948 | pair b36524584787e915d28f4cf74d016063 / 3c67f3c2da830f2a15f24b50481fdb26 |
| 4490 |  | 1.02 | cc3884ea61caac0f762703f28bf1d355 | pair ee5617bb745f3b8fceb53e6dbe495f59 / ea9bb2044ec5eceb8109feb1a20c0ab1 |
| 4492 |  | 1.02 | 22c96dfacab0206b55c59dce87671497 | pair d164c36ce60ac2e1ceb8f0fbf96b5d86 / 025e15677385ae673f25d7fb29b072b6 |
| 4525 |  | 1.02 | 85f91451ce2bf1e4ce09e55ee98615ff | pair 9d30aca83e50fab0b505dd285d0edfbe / 6e97be21190f0551bf417403791e7e41 |
| 4682 |  | 2.04 | caef502b9c4d2fb689443e9cb97fa9d0 | pair eefa3ccd25c1747fa0cf389118fb544c / 43b7f90b3693ee2ba9db9da065da0868 |
| 4705 |  | 1.02 | 7ecf0b9a63ce402db9ebeaf6a8e9d918 | pair 536efbae81d5034fa207776746edb9b7 / e49349d92d443d40d692b027594ade73 |
| 4719 |  | 1.02 | 046fae717681c38badab7137d0f46524 | pair c6d3de4be2ab671bd1968d55f1576303 / 5dc803ec039e2203757f0620c71c541f |
| 4726 |  | 1.02 | 8063c83c397ac3c64c944063d35bd4ae | pair 4ab9c416bfbcf04b11278546ea8c8ce2 / 8857f77a48b071e56277275021e1fd5a |
| 4749 |  | 1.02 | 4f4361cd1a1e4a0a91f5deb54514b34f | pair a118b4a33ad196a2f40247b0c9ab5f8e / e3b03df51292aced8526a352caa770a7 |
| 4819 |  | 1.02 | 19ec28cadd65f68ddfa36468cf4e00a3 | pair f3e7f8061392113c6a21c1df28611a43 / 426d495b7dc627e2abfc8864b66d08a4 |
| 4892 |  | 2.04 | 6a58bc157ce2cc6b366d559a4f386709 | pair bbc867d3993c4ce9f48db5cf42561e07 / f87d6d8a60cd403d94ae973dff0802b8 |
| 5105 |  | 1.02 | 8360b753498f5db7aceee08c02b9c43d | pair dda84593a7fb30bd57ba42898f2aa1f4 / b2816959226034a5afa02577e9e8a53a |
| 5106 |  | 1.02 | b4b2c6770b9139464a11fc0acfc9cd7f | pair 2933cceb2b336efefaea7ff076b3fc2c / 08ac8bd490a7e830fa1da60557e072c2 |
| 5108 |  | 1.02 | cd24e38e4c0085ddbab81d572967bc51 | pair 098a405c5bafff83a827012551e8cdb0 / 53767e454f5205b2bde6aab0b8913fc6 |
| 5109 |  | 1.02 | 28af3b7697e2fc1e1d4fa55d034eb49a | pair 1bf993721bbd542f56f0c7a891b09535 / e9fe8919b697924528cca57b7b18003c |
| 5110 |  | 1.02 | e2ee11f9f4e0e8292d79a5879136b9f0 | pair 5f1c5a1a82301abbe882af228c3e8172 / 77429be7b447722b3baf2e9edcce96d2 |
| 5113 |  | 2.04 | eae784df3f89f28dd9496d945d99efcc | pair 32ec6e812d50e028ed57728bf1be72c2 / d92612b8a890282a114ced8dfa1c86ce |
| 5115 |  | 1.02 | bbdfe122dd50095f46031b1ca80e666d | pair 4d62d2416907b8e62d644a2ba979c34b / 591603d8ee5e54989ecb16853f2e9bfc |
| 5119 |  | 2.04 | 2c842c84de5688eb5ca53bfae13fadbf | pair 7420224bfaf566e5982f08c78190d13a / 7ecfa9963754c34643e98a8ad21434bf |
| 5121 |  | 1.02 | bf5bfc4f93805f79c183e03cd4210603 | pair 753db2427ffb4f3b3bad1947cf4c933c / 90b993e89404f809f5a3721946e770a5 |
| 5125 |  | 2.04 | 61b65647d609a065fabaa5981471cf56 | pair 14acdcb7d9c7103af133d10140835604 / 3242da3a570b9da5f0cee6264b88ac45 |
| 5131 |  | 2.04 | 14ec54a1c08c852f3b3382981ba6b3e3 | pair 7529e006314f0ed3576af6a6c8b11a76 / 45e5ee59822738bf37c02a022da8c49e |
| 5179 |  | none | 18651064c712cf2a1c59d27195c145fb | – |
| 5180 |  | none | 84b6337616046d105924fc800a0303c2 | – |
| 5182 |  | none | f8be2642abd2a1fc3a239208fc2f61f8 | – |
| 5183 |  | none | d4d25751fe95e56e5d25b08abfb2aa72 | – |
| 5186 |  | none | cf9592729bdda624719674b9f14deaa6 | – |
| 5187 |  | none | 3230fcbbd757af8bdb17ceabe722b4e7 | – |
| 5189 |  | none | df0ca1b362deb271f96218c92f50844e | – |
| 5190 |  | none | 8684390a701c2b74a68418c5372fa560 | – |
| 5191 |  | none | e4259ea5a85237d5bffb374b865f86f1 | – |
| 5192 |  | none | 43302a57d05d52f2e6eb24a20b1341b1 | – |
| 5204 |  | 1.02 | 51a4e4fbe247c8dce71d3a4af3cbbb64 | pair f6527ff0cf292015b427846908a57f83 / 373ce057764c371b917ab607c23806bf |
| 5226 |  | 1.02 | cd6043eff44f006d18c549d81bbce69b | pair 539b5b4d65ac8ff716f173f129b5e3a2 / b4f733d1c1ee4e4bca6f5a6a0d5c7f9f |
| 5230 |  | 1.02 | 72be16200e4e48f45eb6bd27f797918a | pair 84ca46852655db36def7b4a87981192d / 5c14a90e706d0812ba8993c6534814b1 |
| 5233 |  | 1.02 | bd563dccbbebd18cb43f8e1161c7cc11 | pair aaf79106f731165f02640af776d03c18 / d98163defe9ff8d8dc8eb02a5b0a9d0c |
| 5237 |  | 1.02 | 39f02e49247733eaab2060a40a489850 | pair 8dd6617ea8224f5283c6f91c52061d3e / ad865786b13881f1237c99c5abe417bd |
| 5240 |  | 1.02 | 96a740df06e2adef5cbfb79195f838ce | pair d5574902e1669c79f5fdb7e47c38ba06 / d1558b5eefb5d04abb8290ce02b4c215 |
| 5242 |  | 1.02 | dd25548ae3fd0b943dc26419056c3db6 | pair 21e1340ea934ed98821314fd6666e739 / 362b0fee90dd4e852797c74f665c32b9 |
| 5406 |  | 1.02 | 709d384746c4d42765dc54e2e2e51acf | pair fe9fd95289caa8ebf3a8e3e32bfc01c1 / b04c90d0ed2a41dbc4a8ca08d71e700d |
| 5407 |  | 1.02 | a86fc6d566024f1d046fe99984f565bc | pair 400558877ab481d2715cd5ae6f92373c / 079e883756fa271218b2d29d523380a0 |
| 5413 |  | 1.02 | d8769e158e59a3112ba83c8a6300e69e | pair 3d2dd97e0b136aa9f6e76110c6d30450 / fba79ae0d7c87a3d293aaaf19472facf |
| 5419 |  | 1.02 | 89064a3a06018a8c9bd05a69baea67a3 | pair 2e0600a9da3c82802edb85b07f8a11d5 / 78d39b60648f22f5982d818bdac2047f |
| 5478 |  | none | 8a7b3210e69a3e7583e90ac439128694 | – |
| 5482 |  | none | 86523c7188e3a9530ddbc8f86873b6e6 | – |
| 5483 |  | none | f86ba9d34d143f73d469a5ae1d2ca202 | – |
| 5484 |  | none | a62df9736fec3a2317a15f4e963eea5f | – |
| 5485 |  | none | 41347dc812fd2030327834f36ed5a6b4 | – |
| 5517 |  | 1.02 | 934aadb7ad2bd365a35df2627be18605 | pair 3ec68d07090c0b742c9973c1c18d8c77 / b8728744cac565d6da3779459939e427 |
| 5519 |  | 1.02 | b593cbe3d1d40b5a5c05766f587148a8 | pair e139a143a1eed0a5159b37f4e1e04c81 / 8042b886f70fba1baa0184a00af54358 |
| 5520 |  | 1.02 | b436ca5913fe1f2c1a49e63da5d0541e | pair 1f645281a4c87c8e45db22ca0e0e12ab / 9c81be757cdf40a6e25263b2cd0424ab |
| 5522 |  | 1.02 | 2a0412fa406ef8ed017d404cd4ccc95f | pair ae48f5c2b3387618cc51513afd48041e / ed2f0491acbc77828d4354b5b063de8a |
| 5528 |  | 1.02 | 65f2abe73af2ff03dd10361ef34a830a | pair e8fd25aac0449b98e61bb4dc270390af / f29191f2fb54cd1f3232b8e8ebbaff0d |
| 5706 |  | 1.02 | 8b1aefd73b4d8a077a3feb8aa732dc19 | pair f126aca516bd2e74827d09547fe5a4d7 / df2db1a071878a4d207c91d608fc9d6d |
| 6137 |  | 1.02 | 36fa83e50f5f5ca7eb90d8d8bc9d4cdc | pair 6596209f7f223a621aa1670c034f8dcb / a37cd7390f6c4b9e7d4174986c30c73a |
| 6150 |  | 1.02 | 20d884536115796d21af482c883fe071 | pair 6bc59208d9eac8120a60e7e9be5ba45a / c6ce23c9da7127884e813a3dd0083eef |
| 6308 |  | 1.02 | b230d926d5af8fd0809eaac5b77237cd | pair 1e44806e917ccaacff85d12946521f33 / 7ed9b653f609e91566728998a06b9ebe |
| 6320 |  | 1.02 | 948a1a3e6f10afe9bb0b02f01449fc86 | pair 96ddb0765b49f6a1448d68af8aba9708 / ed8da9745b27e80ecc0c71c2d32e75fc |
| 6322 |  | 2.04 | 63c7d654ce38e5f02b427aab2a6e7bfd | pair 2f0c9480a6c7f8634ee6540eb32313cf / 174bad8bae53c41589d10db2ee9879a0 |
| 6329 |  | 2.04 | aae9e1cdb8268c2164ef6837d36f2841 | pair b96afbdb70ca9d094590aef2a6b6f0e5 / b193c29f924b3e250518e89995839ca3 |
| 6359 |  | 1.02 | 10e15c9449233c6c45876c3cc31e2440 | pair 2adc7d34f6dd4e5563a1644df8066641 / de28342318673bb5d4cf4799e76d2160 |
| 6437 |  | none | 9a327acc518bee6ee5b0de25647346fd | – |
| 6441 |  | none | 8cd646b5dcac0c3f1e25a3c17102f0be | – |
| 6445 |  | none | cf39905dd10e82d36abf2bc593b385e1 | – |
| 6520 |  | none | 9581d9ad3b7d6ca8a35f0536ec60b242 | – |
| 6528 |  | none | bf054cd25765d5809fcb742aa610b638 | – |
| 6800 |  | 1.02 | 7c0ddf31ceac3cfa7d40d28b90d0ba38 | pair 377b9b535ef912c3e6bc492a6472107f / b3b40d19eddbba80fb96a6b49bad5431 |
| 6829 |  | 1.02 | b0c4df518a5a781dfccd341b94fffc7e | pair e62b2649aa56caec4ee576b27c45b377 / f88a7e879c78730f82964f3848625fb7 |
| 6830 |  | 1.02 | d6c65a63a85f3f915257da94dad6479b | pair 07a328ddbe65be1296cbefcc90f7a6a7 / 077fccb65be82877672e0a9d85c9398a |
| 6835 |  | 1.02 | 311aeafe97d527dae75667bb574df708 | pair 6d9b451cc615bd8f258546edc977a19e / 4fcd6f4f4dccaf677c6bbab6e08453ba |
| 6868 |  | 1.02 | 7602b8ab2bfc994cfe48e9e58a65e1f7 | pair 90f6c33b1d72c216faf1293aefb50741 / 975fbe7aac096c24f742900600610665 |
| 6905 |  | none | ca6eb020dbfa688051b2cf2ca0c778a3 | – |
| 6909 |  | none | 183b9b77e84c0c9a219898feb70b28e7 | – |
| 7004 |  | none | 9172d405e8ffad89205a56bbb3d04653 | – |
| 7276 |  | 1.02 | ec2fa18d7348290cc4b3f53c58469285 | pair 8d5125f90969b4781af8936481bc48a0 / 05255507a051556084522818c68874eb |
| 7757 |  | 1.02 | b43c7c560d106312ed26d23bbc5fc31c | pair f4e8762eba4bc6459d17eab95a6b4d2d / 7e00cc6bd329cfe5938ed2dea8a186f4 |
| 7764 |  | 1.02 | f2e542560fba4a711dd0b825c0d4faf9 | pair 91034617519c21672ea531ebfc82f939 / da757689621a420eb59e193443439e48 |
| 8229 |  | 1.02 | a38700ea54042502e77d6049df3d4f50 | pair 0384f3475db044637c14969c5462f052 / b5498fa9c82c2c8a0391573b35927017 |
| 8231 |  | none | c8c1574ca055f393a1924719834fd678 | – |
| 8232 |  | 1.02 | 52ac7838f4360f0afa82f242c035504f | pair dc2e58d50068a60e5cfe3c558a07e2fd / 869aa4dc8c5a7cfe98da8ddc76514561 |
| 8233 |  | none | a3597d55e50859d88d57cd1dbb1e9a75 | – |
| 8235 |  | 1.02 | e881f391be9b2a97a9153aaa0e84776e | pair e2bb6663868653ebfb4ae1e60fcb20f7 / e7bf862bcfaa42c8cb696934a14097b6 |
| 8495 |  | 1.02 | 7fbabdc29c2f57f444508786c2c87102 | pair a308286ba94ddc46cba8187773cef448 / 5d89aada2eb154c83e99ed3ce893bff1 |
| 9078 |  | 1.02 | d6f35f857268426fb3336e28c04c2b15 | pair d4daf4650982f878cac6b57df5c503da / 9145fff4ef59eb4481efe935671347ff |
| 9753 |  | 1.02 | 928e23327f306e77d77e33b7ac20480b | pair 9b6dd5c4ca8fd85752cc7762d9ebb7e1 / f39a009e6331f2f0ff7da56822a8e6cc |
| 10125 |  | none | 99a03c0b0b0f8372e460c86ed8c6c7b9 | – |
| 10505 |  | none | d951ad58c64cf3c53b2466b5a662d733 | – |
| 10519 |  | none | 0dc586d9498d603f716ed70a6807abea | – |
| 11381 |  | 1.02 | 1856337a8199ae0ab918bfc767dbb796 | pair 81596ef6b218ffb2972c8b7c8589288b / 77ad014d7068b58620bf161449f1bde0 |
| 11382 |  | 1.02 | 7a5509ba162f2ddec476304a8d9ae87f | pair 7ad39a301ef2833560408ed3f0071ce0 / 50bc555996c41ed507fb02144ed87dc4 |
| 11384 |  | 2.04 | 5e97c3de4eb26bd02bce67f5adcf638b | pair cc88b5922de4467d60ccf32da771c518 / e6eed00425e7466692c1737822365be1 |
| 11389 |  | 2.04 | 97ed86dabb9e5413a1ceb953847609c3 | pair f2c4fb96396f38fd69b6999597c4d31f / 71c2512b36c7eb30219ecd5580e3d1b4 |
| 11390 |  | 2.04 | 765edaa2a8bcc2d8cdc486cbe0a90150 | pair 8aa537d0b0867177cc96a19a9ec58640 / 5091fb727968e070d69ebf67cfd8d848 |
| 11394 |  | 2.04 | e05df6e03a27cd7bde0be34117b15842 | pair 0761c80f32081c4b2bad63cf3e9a117a / 76ce750b0d9b6d65889132ef444488f2 |
| 11399 |  | 2.04 | 55548ac7cd6bc1a62102c9f029f8b012 | pair cbe322acfdfc639eeb4ac530c05f393b / d220712ca946764d461cf532659121e5 |
| 11400 |  | 2.04 | b981e728fe27dd94b9ed914b9b947b06 | pair 241a8688a6bda966cca077048e73db20 / 2b851edea1a56b7a809e94267f2101a2 |
| 11429 |  | none | c56a2a40d3f6f900bb5470e14761a02e | – |
| 11430 |  | none | 9e71d5011f93d22e01bf0570c382fd16 | – |
| 11431 |  | none | a07d5a34b25a6a2fc2fd0aa7ac46c45d | – |
| 11463 |  | 1.02 | 5ba2cc0894ed7329cf658ec647970911 | pair a3a01078921c0c2474948b48fd679522 / 339f200c737b84f2cda9f2d834621f51 |
| 11466 |  | 1.02 | d33d02f901da760595a229f4accaf85d | pair eadac88b074762a9c3c854eedc4e7ccc / 533bbc1185e952919284c0e3201d96c5 |
| 11469 |  | 1.02 | 576c5ffe728a13381891de57e1a0079f | pair ebb0c4d95f1390fe0315994f63396dc8 / 853247e85ffca9c3194bb68ee5b74c06 |
| 11471 |  | 1.02 | 43fac8ae6e390efa166681921bbd6c7d | pair 71246e9f619fc40f8b4366ceec728ae4 / b58bc2f21453b16ebd1d19dbedfa8a8b |
| 11474 |  | 1.02 | 6049ecfc2259077a21a44ac0418d24e0 | pair 0212223cc6bfdfddcf933987ed0899e6 / 1ff1f959034440dbc7748eda2fc23747 |
| 11610 |  | 1.02 | 34e5837f2e52330c6765f514578b0d20 | pair 6cde1f46c0bc2a6a03841ec8494b806e / 9ae28e97638f9a7ed628e74147d93a35 |
| 11655 |  | none | c54706ae190928c4ac63b523c24b988a | – |
| 11690 |  | 1.02 | cefd4c76593f1cb55541b897487d9864 | pair 924d8d8e30d75932ca6d7b0195a86228 / 22a43fb1db13d1e86be6c9712f383f23 |
| 11830 |  | 2.04 | 11f94e35aceb2c86383c9f6ca90f3714 | pair a7d60e1927e7240cc52bbbeb8a8f4593 / 1eb3d425cb618b64cef7923a47fb3929 |
| 11836 |  | 2.04 | ba77e946bc3d2d45aed4297ad2449e2a | pair c75cebda0d036e13df0bf08a249b6230 / 4cb5285da6996609322e955ee7ecbd89 |
| 14082 |  | none | 7be3aafc4102d8dbe36cd10a5d75a4b8 | – |
| 14083 |  | none | 59345371a81b3ed5d7ccefa05587c3d6 | – |
| 14084 |  | none | 20adc9a4b967703d4d4c074bfeee7d90 | – |
| 14085 |  | none | 043e9ec6b8b2986ae07a488b5f4a37eb | – |
| 14086 |  | none | d9f29f06015c417c49efafbfe1481b39 | – |
| 14329 |  | none | 234b19a38a0d04f789000f02b9f74257 | – |
| 16516 |  | 2.04 | 2c9d3e71accb2616cf8d8d26c5d63bed | pair fc8e6145422b166e0558098f7a928b52 / 90f9f01cc7ba044dafedeefbd60e49a6 |
| 16537 |  | 1.02 | f05bb5cad75670c24440b4d4f9c943df | pair 7f3b7c883e1215d243dbfe573f24f6a5 / 29eff7982590c87a3a8f1c84c9700b45 |
| 16558 |  | 1.02 | 81d0d2950cba161d67e3cea156634b41 | pair ee5ca488a43179d9e78c537286c82faf / 3494ffed93fe205d6f36278a12167651 |
| 16580 |  | 1.02 | bb85338f7b1605844202f1054469c952 | pair ad3e56c59dd45ffea9cde7b6072933eb / a7fd5cde7aec263f685d5ee00efe30f6 |
| 16630 |  | none | 74f75f78f6f5dc9efd55656098eb822f | – |
| 16639 |  | 1.02 | 8bd36e4c7385cd2e30dc8c30a542d673 | pair 6327d910bc126c39eaf0b332105c333b / 77609d0183a066c0d8ddb24b00b2cff7 |
| 16928 |  | 1.02 | 6215481ee0831fcf4cb4da15aae62697 | pair 771bc6181ce755c57a7c51a459e83fdc / 61334e1f913437f2aa97af825339cb58 |
| 16930 |  | 1.02 | 6549f0694891713d7ddef7e0b10355ee | pair d8b7e30b33b7b2a49b81bce468a95517 / b45989aef7ff66e7d98755f29229d0e1 |
| 17018 |  | none | f8ca66fb88288b3938453268b5b0dadd | – |
| 17024 |  | none | e58b1d21e593c8820df889470f512ac7 | – |
| 17030 |  | none | 6e1e2b5568415027e1b78335d20601e4 | – |
| 17040 |  | none | c80b200c101942eaaa1d0a89f7d60928 | – |
| 17046 |  | none | 783be994c9ec1147f7db66ea3df0b781 | – |
| 18286 |  | 1.02 | 04262e9c2a413cfdc961a3a78ac889a7 | pair 3749789a2860e6e2744b4147d492583a / 9768eed3cb8e5cf1b13a472bef0f9903 |
| 18320 |  | none | 0f5e8f514a774ec1f6846fe91d77dac1 | – |
| 18325 |  | none | 92a356f921188e6a70510b6f8c1cb8ad | – |
| 18330 |  | none | f73ed356ca0075327b75afd8ec8bfdce | – |
| 18335 |  | none | 14e2ad04a1d765ea928bb2f2333cd8b7 | – |
| 18342 |  | none | 96abfb89564cc5e9cc6c2e41a8208753 | – |
| 18356 |  | none | aa3c442b3a364f04af7543f3f0525520 | – |
| 43043 |  | 1.02 | 57ec03ccd8ac915bcbfc993dc2aa6cff | pair 131a028e5bfd16b5df6f6cf45db3b01b / 0bc417478d97604c420d329506976c2a |
| 43064 |  | 1.02 | cf11505d80b094744c8e40ded589b622 | pair bd5c1664469636a9c29564676008fe38 / 7a112028e1b0b5631adfd46530043c73 |
| 43443 |  | 1.02 | b5a00010d1ca2252f60a472ba4dc60b0 | averaging, case 0: c4165ff395c4f568948101bb03919bb0 |
| 43445 |  | 1.02 | 59f527ebe75269d5219a66211f990db2 | pair 26f948cb760e68b6d2a4577bb9c39264 / f2d120e97a28130a8da48b05cffbbfbf |
| 43447 |  | 1.02 | 9a1676ec1af7c0e82124118365b47a17 | pair fb6507a38a6fafe0ff1023b5fadf0d46 / 8622a93eb789f95a01f7a6b1e7f480ce |
| 43458 |  | 1.02 | 4ac458794af9cbcb7e57c87119b57daf | averaging, case 0: 829d759b051129ee249e96ded75b3542 |
| 43474 |  | 1.02 | 933d314ee6352aab734f74359a93c19b | pair 7cf0af0bdabb73869af661516493deab / 05c6826174e64f8ece1dd448da92c0cc |
| 43519 |  | 1.02 | f6e9a241746a07e28ad2db76ef761d69 | pair 9a2e6f3789bf5085beb14a03e3478103 / 0a3323f3196cbd931f87f5b09191442c |
| 43545 |  | 1.02 | 011b6d36d6183ab0dd9ee27718d42675 | pair fae6c3f64c4ed724f4c7af7e9814a904 / 1730b1386f362c65ccc5ea9af2dab6f7 |
| 43791 |  | 1.02 | 401f225f2a243b13eb9de6df1a61f60e | pair 6fa53008525c06563f5c0d48cb8a76aa / d27f7a354b8e433c62157198604d9fee |
| 43828 |  | 1.02 | a15e8804d538e06d8574c8a3965b656e | pair 1165d1f3038cd0ec2e4d6e8fc52344b2 / 73175eee23d2ed2d5082fcbf1275e2d8 |
| 43854 |  | 1.02 | fc58f6a243c182ac43c767d39c89755d | pair 070c234527b4cdca996c4c55d199ce4c / 0ed234ca278f89d2c6817e175132df40 |
| 43917 |  | 1.02 | e46c92585e36114d01891ccca6aa82ea | pair b9340e64dedb8570c2a7b87aa7410bae / 6ae56afc344ac7676614166c42806b3f |
| 45658 |  | none | e29efe035419a47f3e17ffbac860a6c7 | – |
| 45686 |  | none | d6157906adcf9f6b86aacd544029c9bd | – |
| 45860 |  | none | 48bd3c36f5f6ddf51cd92bc9c4fbfff6 | – |
| 47651 |  | 2.04 | cfbc7f49d3ac480156e6045123381a4b | region cover: one plain pair per orbit, 9 orbits (§13.10) |
| 47652 |  | 2.04 | 902e394e72ca3bd213e23baaeb34ac15 | pair 3a4d55a2e09ca198da111c7b76f31fb8 / 1d547c3266db42e149286f8d94d8d0ff |
| 47653 |  | 2.04 | c00457f15f876eff2d2f0c84ed2caa37 | pair 886c67be32c130b05fd9d257de568c3b / bce75d4b7c8c4593632766d7b45682dd |
| 47654 |  | 1.02 | 9f6344b57634ce8aba55790362c5ba03 | pair 586f2f384ecbbf1f17b37d2359da4fc4 / 9446fec3a3ec1ce8d04d2115a72c4420 |
| 47655 |  | 1.02 | bb86b7446c37d7fb26ac5661a3c7a31a | pair 01e80d1e407e961bffb1fc9de27b973e / b2b157f9d8a685690380aa6ab7daf2f3 |
| 47656 |  | 1.02 | 6325b512846a7f678900d2676227c30b | pair e916bacb2d14691f8219c705e732c566 / 64172fc5ccc6c2d6eeebb77f25e0c6e9 |
| 47665 |  | 2.04 | 6b406c9bfd1114ed9bc0aa5922a92afa | pair 16e990e62b30ca7cc31abf8da6b00123 / 79cfac83e14012d8c2182a54ebdbd674 |
| 47684 |  | 2.04 | ead76ba81a5d9dfde0c88f8fdb33508c | pair fa4c9e6db94e23865c3eba422d24cd89 / 6f7ee0f225b1d21a3b3b24a2de46cbdb |
| 47688 |  | 2.04 | 3fb84ea9bea273af6b66f6f2fdf09863 | pair 559c62678e58c5c644346ec954817679 / a69bfcbdcba550391f9197a369465fda |
| 47693 |  | 2.04 | 7049bf00c0dabcc1f1cc6205a15419e6 | pair 7bc6d14e9af55623faa77ccd322f9d5e / a777416c07259d142368276a6adc2ce9 |
| 47694 |  | 2.04 | a468174efa49d94d3400bb4b376d17b3 | pair 9e8ab0a75ae9e70e1d640c7e7d41170c / d952b248cd6c9cea872f5c7ed50ec7e9 |
| 47724 |  | 1.02 | da4b277b551940b4c2495a77ab41b36e | pair 52446fb416f0915d46d3337e42227fb0 / 1084bc0390b37a0a44ce02aa937a3236 |
| 47725 |  | 2.04 | 70a80f743b062c1866c1b356d3cbdc40 | pair 327955923b0a56e1920f20944a1587b3 / 979d0547a8472e2178b7e4f044ece905 |
| 47726 |  | 1.02 | 46c388244df732273df656edcbd7e759 | pair 88590977b9a1fd1e96353a998026a067 / cbd273b7aa2b586690e67889579d8582 |
| 47729 |  | 2.04 | a367bf742e0eb1df61b28d0e645862ae | pair 1906c4acd756c8135d960cbec71ebc9c / b14cf674825c6d5eda185bc4f04a8cb7 |
| 47730 |  | 1.02 | 454b78b4eab09d3a921f67e202d0338b | pair 8ed235bf5037d5a8729aa03f09d30463 / 226063aca61bc604c2bc06b36eafa3f5 |
| 47731 |  | 2.04 | 0442daae866190bf33a28d89a0ffb919 | pair 4d43d2911ebbf9d7b5ab5bf38cf9f539 / 6705284b4e59af131ba0c1e3d89e2f1a |
| 47732 |  | 1.02 | 5d8cf3580cbfe6c05dc7fa19a373f204 | pair 1764c00c2761ddb25206e04488c86bb2 / 517ceec7c40a8e7b2a0f3693dc66f101 |
| 47739 |  | 1.02 | 23ad28d726a4393c5680318e05067039 | pair fdf4b142f91a49064be88fada6bbe113 / bfd8dc5083e721fc38bf331947c68204 |
| 47740 |  | 1.02 | 2808f4a6e85c14de6dcd76d99a14ddd6 | pair 2cd2ad840b74d3cd89be171aa03caaeb / 1672a2197e5c95419a16a6d621bbdc0a |
| 47741 |  | 1.02 | 0c27efa7b36a647f2dc7526084a0e52d | pair 127e52f8ba5393c8e7a0e114e4461a46 / c087819ac1b8ab01097196078ee44fb3 |
| 47787 |  | 2.04 | c44cc6648e12fb27269b8e0450d8be93 | pair ca2830801ad74849ea60e99304b67aeb / 3a76ccbcd66ad89189bea3618fca30ce |
| 47846 |  | 1.02 | 9b7727df9df9cc07765ba9eccb04b402 | pair edbe78a725209608f6e0dd725d00172a / 3df7ee93974ec8ed6977ac92a0535efd |
| 47855 |  | 1.02 | f0dd9bd722872fbbb07cd7fb851501f8 | pair 47963f6e333e875c5a78e680e56b1b71 / b3f4d91ffcd8ea86fad8491de1de5d21 |
| 47859 |  | 1.02 | b256be271aa1189479c59134ed9e690e | pair b6eb2b4a4043b62d456ea5f6813eee6c / 2e157e75bc455207a77b033d5d708fbe |
| 47860 |  | 2.04 | e625370a77f61b7f4dad47169a902b9b | pair 3bbdf873e6450707749f1b7ec6a64cda / e08ee3ffc55640aa5ff9ee038f0dc62a |
| 47864 |  | 1.02 | b025b516722c439537e5ec2e722303f7 | pair c8dbca34e9b82dad7e9bc4b67587d460 / 9dd752b4c08445eb39375a6d931840a4 |
| 47922 |  | 2.04 | c94406f02a03e63e7fd700e8ff26d396 | pair 7032a0a549319734b60eff5d33f8ba5c / 0d924716d3fe2fd7b2b9281ed77550d8 |
| 47995 |  | 2.04 | 5fa5298cc64fb6c789602d54db737947 | pair 16d09f5a448ef44d6de4add455addb09 / 99c289c3d40685a554eca909f98ddb81 |
| 48016 |  | 2.04 | dcb37c920eb5fe62e208ec3c3e6d2823 | pair 84d726f7b8ef2aeb10a4fab330088e53 / 13df5fd5733bf627312f02aaf80af2c4 |
| 48222 | F | 1.02 | dc59d4abcedcb55588ae2897ffbeed32 | pair f31738719b6692238d0e9b5a5fda2aab / 437fbd40bf1be3280a00344d4b8b4c71 |
| 48236 | F | 2.04 | a18426273471dd76603414045e942b65 | pair 7d40526e20a89f8cec62ad10e49d6899 / 549b8c5a213fee158d0d1f037f4cec2e |
| 48335 | F | 1.02 | 24d7af0c805aa8aae4d4bd398cd87e5a | pair 4d7eeea45d655689acd7698db3dba370 / 6542dab692d070585d9791c5fa5a26a6 |
| 48342 | F | 1.02 | 9d951f76d8504e382ccaf18bdbeb8890 | pair f9e0049ff6d27de5738e60caf9cab2a6 / bddc3004649edb1a3c0b1b19d0ba4e49 |
| 48356 | F | 1.02 | 168d4f1e15b9101f3279b849760896dd | pair 7ea8b62a15185b41a28680ea6b02ad6a / cf97f506130533b983a039112a7e27ca |
| 48357 | F | 1.02 | 08335253a30c07fe4e1caf34c83ac83b | pair 9e2abfc1a2b960fe21011c766a8dbc95 / a2f45e40e00ff860536550f2907e55f1 |
| 48657 | F | 1.02 | b3a70c15e339c030eeeda5084582806d | pair d77e602963f7351734490736f23dffeb / ce213d7122fe5919e620f319181bd622 |
| 48665 | F | 1.02 | 886a40d725e4bfb8f983f4079bedaf9a | pair 1ee44d5a366779dfd6fc46222489c284 / 06e1d6c3793be2cca944789a8bf18ca5 |
| 49366 | F | 1.02 | d3ce669f27d01a928fcd932098840f10 | pair ae3ca18d32334b0c7d6ff5ce454be1b5 / 62a3bfecc9d690f0b94bad6374f57223 |
| 49935 |  | 2.04 | 999d3820fa1eb58a6a5d53524652cc9b | pair b86cda1f1c72ba0adcdedf45e5b318fc / af85227617b5532ab0f475e00e2cb58b |
| 49936 |  | 1.02 | 538549f67db12134f52f41def9ddb79d | pair bafda6b3a3f9c80e865568a77eb7265f / 5da84c4f3054ff42c4b1820113f6fbdf |
| 49937 |  | 1.02 | fbed118161fd7eafa2e650d48ffb8a31 | pair 49ebe886fe4aa19150e668b43bbaa394 / 0c0fb5449a707820c95e476d475ae19e |
| 49938 |  | 1.02 | 47489722e3b7d3bad30de50d1aa599c7 | pair 0ea18273e93814b3eac377580796a9ea / 728c5f5477d46a7658eace3e30f0b0da |
| 49943 |  | 2.04 | 8564a4999d89c93fd0de513899e52c04 | pair a3843e3883add7626f68be846d34a960 / 0f9d05d99cdc9e64afc6297714ea51b0 |
| 49945 |  | 2.04 | 13319c80af272b394194004aebfcbdbf | pair fad32723838fd9f79574ee669c330ca0 / fb8094fb3af458ce74d369b96238827e |
| 49972 |  | 2.04 | 3eeda1fb2717066f0077656c952e4a21 | pair f9cc23c8ab7358d773e7bc920ece73bf / 246501cb74121de81607c683eecee500 |
| 49973 |  | 1.02 | 8e082fd5bd2f0461b99d0265f0cec2b6 | pair 2cbd383a1a45381484f756c3c3b05066 / 02e6d7f9ac00e3b6ab4cd683f8073879 |
| 49978 |  | 1.02 | 7e6ea55348be6daad9bbc924d730617e | pair 6cafba091c10ba33ea139fc245aa2e16 / e24bd8e55e5d738b4cb40b53863fda3a |
| 49981 |  | 1.02 | 727c9aca720fc1823cb026231d20977a | pair 0edb3e847b735cb395244a97d90c02da / 2d0a28cbcf9584cbec874623447fdedb |
| 49982 |  | 1.02 | b91f8e6b9ca70bae5ff9e6baa589233d | pair 17f56038fac1d08ab2e86cb7ac529263 / 8ae21c60968882391d8e562c1d6e6c2a |
| 50034 |  | 1.02 | 4d97b884ee98d08f5c8c46fabdf568cf | pair 85ae26975b9df2e3f48ec4308e0e1591 / 98619562b8896d72f3d4d71b5bf8cd9f |
| 50037 |  | 2.04 | f527b56792acc88125e4db5ee2142a30 | pair 927b4e79bb2245efa256d0dde0da5fa9 / 7450f284a7fbef266b2539871d27af51 |
| 50040 |  | 1.02 | 4359faefafbf23f4346bd13ed44bddf4 | pair e7a248a8b401bd9900d24e663c4285cb / d924ddaae1bbdeab6ac74962a0887373 |
| 50044 |  | 1.02 | 18b52627cfb803d11eb99f0ef9a130d1 | pair 5fb1b39b6d80409004ecd41e0903f016 / b60d9ec08bd4b9a3f073d51637df0d5a |
| 50045 |  | 1.02 | d7b060f515fb25a6820745cd7d5dc03c | pair 934e52b698874eded129c6808463a7e5 / d9722fa1eaa2b1e3dc028c307144eea6 |
| 50046 |  | 1.02 | 497367af9ee17df596d98ac41824c54f | pair 3205f8c41e9ba42e65d3b9730010a118 / 717ea28ce0c2503e37fb8ac715084bd5 |
| 50065 |  | 2.04 | 3202a1507bc00f3a41469ea7aabd8bac | pair b87ec826c46d491bcc0ff738f0b45569 / 7283df91c8f05e826b4e5c33de380993 |
| 50123 |  | 2.04 | aea0d65d943acb3b9e0a01b5c0d2e30a | pair a1b9305a3c268dcbd235aee4bd20da78 / 402d1758e91a9e1e967fa0adf60f82b3 |
| 50129 |  | 2.04 | 970f4f01ea0c45760e3c4506e1b54d1b | averaging, case 0: 2aabdc7f304d1c2503392dfaf3fd50ca |
| 50153 |  | 2.04 | 1bc566ddbdb0e248cd566e961a8db9bc | pair af78d84af57e8531c66b54a34d690cb9 / cf1b13f3818df190a98e5a7c98b1992b |
| 50451 |  | 2.04 | 71024fd678741f7927a4d97dc045c221 | pair 30ecdd86c23e12ba268dfe8e2f782fc3 / 27d83bcdaeaceaddc62e5404e1dd9b0e |
| 50490 |  | 2.04 | 6bc245b6c70abf4a93784c61dad3346f | pair bad30db4af24c33c8af39fd67c7f1966 / d3154b37301374bc42eafc2216d5a43b |
| 50709 | F | 1.02 | b4112c89baef4c7ab926fbf5ac304a10 | pair 4a047140761642579d54008758e9175b / a5b57b3b51727127f3bf9de4847b3f21 |
| 50710 | F | 1.02 | 4bda2b0873bc1d4e2b24f15671fe6bfc | pair d893586e5274164614e30d7f506dabeb / f0a26b1a159be46d21599d42905e2216 |
| 50720 | F | 1.02 | 6ba38d2a66d8c5bf1f236faa974db2ec | pair 22bc9de3de335448f7766065893155a1 / 10e0c70a2c04b9bd7496b47ccf8808c9 |
| 50731 | F | 1.02 | d5b7766f4ada15835e0e16b08fcf5e76 | pair 3ca9156e7c9287aba0c4a6acb4e27b6b / ffdcbfe93e33f76fc8f8fb31f368c61b |
| 50842 | F | 1.02 | f19d84c068ee1ee346dc0cf6e8b28e92 | pair 92559ffea04a00396f7a8b932e625710 / b01a859359ba521a962a1a52dff876a4 |
| 50865 | F | 1.02 | 152c9b0dfcd507d73e9fa57757d6cfc9 | pair c8fd3d008c4dc86f6ecd13513b36946d / 4ed9672ab0edfac9d88b1405c9516586 |
| 50873 | F | 2.04 | e4929b81b267bc68e6861fc592a9e847 | pair 1524c5264201b80785097986e5c4b30d / 91d6bf5f6998668aae7667ff8e943180 |
| 50881 | F | 1.02 | 11dbec0dd9a181cad6c0bbea0ff80e45 | pair dafbc995eeb0aa32972b6e55f6010d1d / fef862b06cf227e2446a5ed46dad4d38 |
| 51199 | F | 1.02 | 86b38025488194a0136ee73d8090977c | pair 93aff86a80832428a49f0390651a0bd3 / 6f07f6e0c61cd60dc8b9f4b2e79659e8 |
| 51205 | F | 1.02 | 394b195f21b73faa37de550609850a09 | pair 43eec86fd9f1ea78b8bc3512ef066b8f / e4a2474062314c510411e69154d65830 |
| 51475 | F | 1.02 | 74b8fa5f46809e6376e8baeb42262da3 | pair 57670151062898b40cddb06c759c89ca / 671e07fa237041d3f643c388b458cb64 |
| 52100 |  | 1.02 | 41b9b313166835707d3d85d8142c3d15 | pair f971ce2496a4639fead5502b29d47329 / 48ec8647159930c45673c60e2aaf0b8b |
| 52143 |  | 2.04 | cf2f40830295ef35f7fa9ddcddc62246 | pair f0e46eeb49aa271db30077f415492187 / 2a6335bd21004e774f7fa06667f409ff |
| 52144 |  | 2.04 | f93633bbbae83cb3a454ba1628768ab6 | pair 88bc4c91238da107ba10694af3bc0f17 / 7b5a8cce1741c37d96866f064081ba26 |
| 52146 |  | 2.04 | 6e05c600541f98c96f44ba2c15a50b70 | averaging, case 0: 957d3ad9f999c56d4167150d9214ac71 |
| 52147 |  | 2.04 | b91e8d47b74ca0635246d5ffe5aa5bbf | pair e1d78d1b01aed31c99aba0ac55e7e00e / 1d7e74652aef9dc4644037dd03949ebd |
| 52150 |  | 2.04 | 18aa1fb434f38aea246b94272b53f903 | pair 33c9be868a635ae40f8168e2e653a53c / 8f1bccc374734250ead52aaf66edf826 |
| 52154 |  | 2.04 | 4770b7472b059a2f8cd2967f5adfaecd | pair d905da305f01f0bae24409297e4ee081 / 63e84b9ddafbf4d146e1a9ae33e71541 |
| 52213 | F | 1.02 | d294225897e64b66bcbf14e00b52bcf2 | pair c06bee82382f1ade082cf011b755ea40 / 2f61c93e039e4bccb62866ac1ce644da |
| 52214 | F | 1.02 | a610ef1802cc756e094ad04b0a90fb5f | pair b3471b5b950bb9e8df20add0f40dc639 / 827f27c3e8573cd051b20d501d237761 |
| 52223 | F | 1.02 | c5589515e8b56a3bf0f5bd0571427bd7 | pair 9386262ce9ef74025abcd90a8b815ec3 / 2f5734018c773a87cd228b32c6c9d492 |
| 52232 | F | 1.02 | 8ba321b9d445a97bef5a3f9fab1adb39 | pair 9a6e020746be865bd7885f8bffac294e / 3ada7760976dc10f75194011ca743b6d |
| 52261 | F | 1.02 | 4b41354eddb42b9049f0fc871486f4af | pair 800d353364a5fb8bf88a5d1653c455d6 / 2220d5a67eb7f5081dd715e79094429e |
| 52402 | F | 1.02 | c48cf18795d7612464ebf12ce682aec2 | pair 2c5de45fdfe29805e44ee3a0d026ac25 / 1b8bdc80e088be30b86f4a34a6884b48 |
| 52413 | F | 1.02 | 72f695da04e3d658eba7e484b027a995 | pair 648f5b36ecde1809f1edadfc18704552 / acc71ca0a8fc05b47a36bb1b17d875e5 |
| 52422 | F | 1.02 | 1e9afc900c6a811df2f8c4d229897ba3 | pair 40ebde9996c3b6eb8db9ddf1d2042491 / a944f3654413cf3027ad41f6c1b52bd1 |
| 52458 | F | 1.02 | 1265bce1cc0ccc9b7751f51d19643684 | pair 34d35c335503d249516f7de51175e9cd / f38585983033796af07cb3b1168f7aa4 |
| 52657 |  | 1.02 | 8024601f311d02f7980311b177b03a92 | pair cb2f78cad02ecf22eb2a4a3863761d94 / 878e6ce6dc1f88437cf24d04f2cc40ba |
| 52668 |  | 1.02 | e1b9297713080e74a71ae99cb398b0b3 | pair 6a23b587d84c909fd4d3ff6003497e52 / 322ba2e4924c7f22bf322ecfd9d859f7 |
| 52721 | F | 1.02 | 89647a37f51410d0f170d9c58d4fe257 | pair b1419e9fe4c9175ecb139b19c3c74b36 / b961c3efed0c4a8bfca9352ef471df16 |
| 52723 | F | 1.02 | 76e491b4c935eab756e271f6946f2c14 | pair 248bf4af39f67dbcc8eece6069d6d3d1 / b8a1020ed3e6a443bb6c1281bd1242f9 |
| 52915 |  | 1.02 | 86cb1a5adf6deb37e3fad4ba29cfe9e4 | pair ae2b6ebad49fea03ca94b10dadfe965f / aabea73ef4c8214d372e3ad1c64379aa |
| 52917 | F | 1.02 | 7e0e1a0a1b48838ac466b38ec8a0bb0b | pair 916d2927b8e54d3d60f14d9541b575dd / 82c21ebc0f602cc68b93654170d9a939 |
| 52919 | F | 1.02 | 661803d9fdfffa857e4f67af0da4da84 | pair dd2f7a260d3fca108551898a82153b11 / 7ab43185bb5ec89c56e1248dc25a7763 |
| 53192 |  | 2.04 | 66b9eb5f4e892da068e31e5247557e02 | averaging, case 0: eeca73a58e4024b4bab4726f794c1c19 |
| 53202 |  | 2.04 | d88c5f8baad53a60a2a208594c4d7b23 | pair 0149ab1a640a8adc79c0768f422655f3 / 7e46066296697332ffd3859edcfc7345 |
| 53316 | F | 1.02 | 9a32ec1cf48da126967b5bf919065d84 | pair 678971e7f9c89972b517148b9516355f / 3ec3c3535a56f9cdf98bfc2bbcc62678 |
| 53517 | F | 1.02 | 71794805568686647e5fea4ce7cf220a | pair e4c912cb5eca5658932880df1f17ebfe / 27aab02d91c6a3e775ab18fe2172f914 |
| 53747 |  | 1.02 | e06e9053859eb070558927cbeb0398b3 | pair f2312ca294934dc705b26c23a3a00206 / 4c77d09eb9398fd0076c40964df25e48 |
| 54260 |  | 2.04 | b264d2f7bf07f716f636921e3cbda4ee | pair 16cfbedb85a08b1fdcbf164634442579 / 32bf3cb661c8c65b5d115dfd43c8466b |
| 54261 |  | 1.02 | e52b8f78315aef1e64a60c101d3ecca6 | pair 3d5b1644af69fd9950390cfa8be45442 / c68b42dc3bac7e4ccfc215ac2b7d8a3b |
| 54262 |  | 1.02 | 52be1f6a2a78bc19ab0fdfaf69e9098e | pair 3cdf705810e7d9c8c9bf3d88e300fd5c / 83f8e2e097a5e1f8b55c35c324475b57 |
| 54550 |  | 1.02 | cfd4f098b6dbec0de53ff9327bb82d3a | pair bf036f55456581fa6ac1c55af56c3f3a / 98afeaf30a581fd339c5c84cb83491ac |
| 54551 |  | 1.02 | 9c5fa821e6abb27f078cc1b46a3ccdcc | pair 4b6e5b39bde65aaa34a4021d14d4f91e / 6e6a57d79b115cebfba8ff6084f2c030 |
| 54552 |  | 1.02 | 77f3232bba96643f33f46002d71f18e2 | pair b0053695cdfc794dac02766d14f9384d / 05d3a6a52f91ef997ed09d28d63af28b |
| 54553 |  | 1.02 | 9abe0cee5c0c167c597871a709c17da3 | pair f6b1b61453ef0acd588e2f5fd1a06ac2 / 28ad4b6e7b8af3f83182dce5fea8918d |
| 54818 | F | 1.02 | 2bcee2d7d09d373bf8ec3eeb6198f988 | pair 49c1bbd307e29605a50d93498e4c98d5 / b9295157ef4404ab2e79a5a23a2c3581 |
| 55169 |  | 1.02 | 053d251314877d69af8595e86e29cd23 | pair de7f21168cb087aad0c88f5c8dd9ee44 / c241c6cfc0dce239ca73dc6a0519829a |
| 55522 |  | 2.04 | 8b22bbf80e7fee8cbcaa7a1006a78f02 | pair 0d1c13043d9e9a39158d44023f55257c / 9da1f75dd57aee216a4f0f5ac9cc6173 |
| 55767 |  | 1.02 | db7a5de5e3997953acd5e96214dcb6f8 | pair c0447f254432cbb1abe992461eb396db / 4ba189e56a8f7f24c964e4bd198ecb13 |
| 55986 |  | 1.02 | 57cce6a2d832ff9686c6a9f30317da76 | pair 914c3bbb8ded76efae61ea9fe8badc27 / 07aacab17a00f968cdbbaeaf596051af |
| 55988 |  | 1.02 | e295af5787bec5f3b4ab51bf3052c7e5 | pair c08f9c466fe46ee23618628c6eb11345 / 98e1bfeae55384770751dd50d5eb71db |
| 55989 |  | 1.02 | bdeffd40bd7734288b2b8c4001812771 | pair c2315e3b9eaea69828549558e5d6b544 / e1df914abeb8599775207844497414cb |
| 58621 |  | 2.04 | ce4c17ca5f1cd59d5dca2613dc9cc66e | pair 34449941ee1f34cc332ed4368b7a1f97 / 0f2b2f5053be7b5a69642c98e35ae179 |
| 59171 |  | 1.02 | db8238abfe5bc2b858344700620c9418 | pair b3b01a42a7df2cfd4476eab2a9b92813 / f68ac504b94437221ba19f68638a4840 |
| 59760 |  | 2.04 | 4047ce8ce3b8f424631ce84d5e9e778a | pair 8d27d8ea53ed19738d8a95d63fded0fd / f709738c21162eee4df8c5043c6ffa1e |
| 63586 |  | 1.02 | dec1ec26b54cb00f787a9e440cbcc645 | pair 04e450a2f185a9f255b6e8e897591934 / 41d715ccdbd5e37903d240133cf4ea1e |
| 63615 |  | 1.02 | 6fb4210f9c57f74bd7ce6760755a9833 | pair c23458179d248d146ce3a43567904be4 / 060b42d643d068b81a7c00c3206d414b |
| 64111 |  | 1.02 | 2399948ac8b6bb610e1e59a2a989b598 | pair 4fc658c58e5eea56c125fed7e984ef1d / 3dd46090a77d393b0081748dae230595 |
| 64112 |  | 1.02 | 06a0e97809fc2cdce5bcd1083ffd1808 | pair 1e5997e0353c70f884ee471a3275fc74 / d3f20e85979ce32af5e039752a40a495 |
| 69497 | F | 1.02 | 2eb1eadea9c28369988592eee0461e23 | pair 2d16b525a8773c40144843ae8e8d3a89 / fb2e0ff99389cf31f6ab51331d07ab60 |
| 69873 | F | 1.02 | 63690ca9cad222a2149767dd0127f3bf | pair 1763d7144fbd8f3943c28c84e902aa43 / 2b37c5d14ff85636c623455382830def |
| 69924 | F | 1.02 | 831675802ab6ebfc5e1004eb026eb698 | pair 6dfd53ffeb11572be02da883cf831bc5 / cccddfbb7d3214c09682c1628caebe68 |
| 70206 | F | 1.02 | 4bd4128b92d573f6208acdb4df235101 | pair ce5dea18fc88ba702becb7d2a0eb04fc / 128bff2b1e22e9d05b93d6e5b32d9873 |
| 76727 | F | 1.02 | 3e263795856a2fcc2267265ae708b7fd | pair 1dfded13837f0efe1b77edee08dec5ee / 4da45c7648f51f5949e43e26fb5bb560 |
| 80087 | F | 1.02 | 6629b0f5b254aa0749509e16842ff79f | pair c44c63579c334f964b43a757a2a45ae4 / f2d69c56326f24876f845a417bcdf37d |
| 80095 | F | 1.02 | 55569207b4f0975990f55c1fbf54edc1 | pair 11759abf8d41da9f52256208f1bef256 / 5da266b644f21e7d060d1b4dcdfab265 |
| 84495 | F | 1.02 | 31c95ab7272a05900dd38f4662679bb8 | pair 7b683794fb71556496d648d10db08fcd / 9a27e5259cdba4908036e006b5abba70 |
| 113293 | F | 2.04 | b9c952e68e895dfd22bf15ad6fea8d4d | pair d6d3d9f3c570bd831d8c794a117c4bc7 / f55c2a53e8272794b12f8b47ad4c28c4 |
| 133521 |  | 1.02 | 55b284e158b4e10e4e7cd4f84924b8fb | pair 5b0d2c6bde83ee90e0e70a8320fdab39 / 0fce7088884f6f73c4cc2aa221fb75d6 |
| 133523 |  | 1.02 | b5292c4c5a2b00114c741bc408caf261 | pair 43b11e9f38b06bbc22c5449448c9d516 / 0f6c31bb5396be172b14a339fa34dd44 |
| 133525 |  | none | b452b753e2b9a1326323a4751b7a058c | – |
| 135959 |  | 1.02 | 10d6dc9b06bc0dd63ef569cc52cb999f | pair b26f129ac6282586b1c3ced1ecff7228 / 41ca4d64b3952022d04cda41e9131cc7 |
| 135970 |  | 1.02 | 23f0aec2099fefdb1159f64ce262cfd2 | pair e1e03a5757dde753fe15aba278c582b9 / 6df1df7e8b13c3f5b9e6c70dc2b747bb |
| 135971 |  | 1.02 | 5fa72ed1aaff0baecb487b389fde23d8 | pair be774cd5cbe8f2c68df3097b90387f1f / ab5624cce2642cb45bb46d33a8053901 |
| 135996 |  | 2.04 | c749cab9e836ccb58d088bf3723c3252 | pair e8254938bd353566895e824cc7322a9f / e710577b39092a06d76831bb8e17bc5c |
| 135997 |  | 1.02 | a5c62c248279552404dfa7f900abb029 | pair 34d68a31e689152d717f765377d0d024 / 03584b5a939eae03c4955b197822d41f |
| 136001 |  | 1.02 | a14bbdf63ab90cc798e5ae590c00b789 | pair 56f56fc0abfa2d4e6c11a0a21739fd5e / 5ab013786406a8a8728c62006b1b3f40 |
| 136058 |  | 2.04 | bfbf35ac68b7a424e2180e0e5d34dc34 | pair ede34c417aaef0c3b04e1d6a9d1df003 / 4c6d3389df31d7fbdfde32f865d47b60 |
| 140181 |  | 2.04 | c0e8325699c44baf5d136b652520d89a | pair b26194f47e7438b11ffb077f08cd803f / 7d672fc8b6dcea7409957c2459d49c65 |
| 140187 |  | 1.02 | 417e6f9cf0a1fcb4e0bf5bbb744bac97 | pair 7834c7b03d308dc11cc770e7ad8e39c4 / eff2f3241259e9e5fa6f7fd9d5e83453 |
| 140223 |  | 2.04 | dfb273d3bf6542b43441ab45aa056f16 | pair a1fde8eb8e07736333ec344462ac6738 / 73b5719bc26b0dd05d184ec51e5ac2d6 |
| 140236 |  | 1.02 | fe5d38de11c802db7ac8fa2adc74137d | pair 0687a85517035769293e7e7c635fdb27 / 7c39235d23a4d67229f2ceb88aa574e6 |
| 140258 |  | 1.02 | eeaef02be2cfdac84aea043b20804645 | pair e5cfefd01aeedbd93b0547a4c355e36b / 21d417d4b248d5a996ba9fcad17448cc |
| 142428 | F | 1.02 | deea61236fe3a6c5f8ecf2d629bdbb7f | pair 361e234e20de06de90cacb164ab4ebdb / 71fd182133b0892561b8b0434fa77a9e |
| 142429 | F | 1.02 | 2b7b4f11f75ea3426bc7f5415ddf898d | pair 8a5e3a30ea6379efc25173e14b9fdafb / 5db21648a52e5b77fae912f1ccbcb6ad |
| 142972 | F | 1.02 | 0d1192ace9bc1d2317b4832ba76a06c9 | pair 6a177d0050ff1888638c66a11ec0991d / 538ee72a0c032d3e738ef32bbded9256 |
| 143020 | F | 1.02 | b0b1e07fa4404e7d52edd67e43a7797e | pair 2e8a3b9c095ce2a38511e27048ab317c / 5de714e115f875b2aac44b94c9964713 |
| 143027 | F | 1.02 | 0dcf5892ae08fbfa152327cd00598f09 | pair 683b6365fb73b47e86f62a8f89195750 / e9476a790f4a95e1ff545471c096a4d6 |
| 143028 | F | 1.02 | 61ddd9beabbdf3fec7706c06907ecea5 | pair caa8cf18a88e054d26129adef7f5f127 / ab9fb077dfd4ba6628630b5766cc12e4 |
| 143036 | F | 1.02 | 5a704bdaa01e99a12ef9eef715db2537 | pair 37b74274b3936a7fd0b5d3fad5bb0ce4 / 1dcec9390ef9c8387c3d5fae951fcb0b |
| 143047 | F | 1.02 | fdf7c1186ffa85b313ae3ebe13c2d53d | pair 939471d4a387b5c102abdf9744918c1e / c8bf0757f28021e9ba0fa07794742f02 |
| 143048 | F | 1.02 | b09947d64ee431dfc253d2ad01d7595e | pair 8635150d2f09b91177470aafa173dfd1 / 346d23c1bf0cd1b7e6e23e77e067c4da |
| 143065 | F | 1.02 | 95fc58b9ba3e8b85b97a22242be775e8 | pair f78ff49b503914c6cd1e3cf6659ed585 / c28a1fa31361344a1bca5542f591de17 |
| 143377 | F | 1.02 | 8ba917422535f834a22a486466a6befd | pair 27202813202491f778ac6f37f1853646 / 6437303d1071eacb5be62f004cf68088 |
| 143701 | F | 1.02 | 9e1a9139fb34b75cc1259b6789d7594b | pair eec77a61f0ee1ab320a1cd0d2fdce96d / f73976ec9b0e091057219282ddd568a3 |
| 143749 | F | 1.02 | 95c5da05bc078f4c91635067cf108820 | pair 947b118c19015b03f50d11fd2aa4f1c0 / db153997527a4ab18fe8f546a55f31d1 |
| 143783 | F | 1.02 | 2e7af597e947051d7498ed3abd57b2ca | pair 1f22b356cadee32182e1aa56ab213599 / ea4ba1259fc3e3f23c039209470134e9 |
| 250763 |  | 2.04 | 03bca30166f3240c236da843ee42d8fb | pair ad10f00ec14033bac8655eb8d28c153b / 21619e88f04bc5ed8d20dfd77a950cc0 |
| 250989 |  | 1.02 | 716014f788614965cd706282061fe4ff | pair ef0847dc12c747b8894d1188870c058b / 026d3b9e04d5c283a2a6378226ce2db0 |
| 251113 |  | 1.02 | 79c9068f56f5034a59f20c6e46553630 | pair 560af0b95f3a96d1f778805eaa75b46a / 1170c026188c384c2b0519f34dab8062 |
| 277033 | F | 1.02 | f000c12e4eec49d17aa34eb66930c5a5 | pair 29fd96a08ef1e477942e6d66ffefe515 / 989b9880e87bd1eb5b5008efb9806ea0 |
| 280956 | F | 2.04 | bcee1249e1278325b4c6c9e0d5f0d6f9 | pair b35d33975a06d588252837822ed34a16 / 31143bd2dbf07f1c81dbec16a52b4cc2 |
| 292478 | F | 1.02 | d45cd62b2410fce271d79685e52920f3 | pair 0bc35b6f45e8492c319d6e6c915302ae / e5a117db11c7f472aafbddb745c86d0c |
| 298286 | F | none | 3314de69e66920c7cce2ccb1312fa9a9 | – |
| 423478 |  | 1.02 | dcce7240ece4d88bb555ff4927c5c145 | pair 6e68b25271f471b10ec888996873c525 / 35188ed3a96909859312d4265ee8cc55 |
| 434606 | F | 1.02 | e07fd964fcc666a0bf60e5c6fb13f822 | pair 057c7fabad0a95d96160268e0ecd4bf3 / 33855b3900fb2cf942fe2fce916ac4c9 |
| 495372 | F | 2.04 | 1f741214a1f2ac02bb25bdca2048f6f6 | pair c6b2d683eb3a36ad56fb66de3a1600c4 / 735fb6a48f21ed188ec4266f6bd3c01c |

### 13.9 Classes of the list that stay open for sample families after this pipeline

0 classes (`sf_open_new.json`, with the steps tried; "F|t=x" = a FEASIBLE average-word case at t = xλ; for the loop: status,
iterations, pool size, last margin).

| class | rows | status | steps |
|---|---|---|---|
| – | – | – | – |

These closures say nothing about finite covering families; for those the hypothesis-free job list (`run_pc.sh 12 new`) and L-QC's
depth-2 designs apply.

### 13.10 The two classes that the pipeline left: 47651 and 47637

For both, (hi) holds at θ = 2.04 (six average-word files, verified), no single plain pair exists on t ≤ 2.04λ in either mode,
and the loop of §13.4 on the whole region t ≤ 2.04λ does not converge: the margin falls to 0.009 (47651, 213 iterations) and
0.02 (47637, 90 iterations), i.e. the barycentre is (almost) in the hull of the feasible node measures of the whole region, so
no single averaging row can exclude the whole region. Smaller regions work.

**Class 47651 (closed for sample families: True).** Region cover of §8 on t ≤ 2.04λ: each of the 9 orbits has a plain pair with the
hypotheses region + order + t ≤ 2.04λ (no sample-family row in the (lo) part). `sf_closed.json`, entry c47651.

| orbit | kind | files (`certs/`) | md5 C1 / C2 |
|---|---|---|---|
| {0,1} | plain pair with t<=2.04lam | `c47651_act01_tlos_C1_z00a1_u23v23_none.json`, `c47651_act01_tlos_C2_t44c5_z00r0.json` | 7152e03decd0b257ee42734f0be8601f / 094bd5785f531f75f2699b47f6b9a8b3 |
| {0,3} | plain pair with t<=2.04lam | `c47651_act03_tlos_C1_z00a1_u23v23_none.json`, `c47651_act03_tlos_C2_t44c5_z00r0.json` | 8f8902f012cd12b8854ca3ba26b69947 / fada3a52c8af0deb56845ae884bc48b1 |
| {0,5} | plain pair with t<=2.04lam | `c47651_act05_tlos_C1_z55a0_u12v12_none.json`, `c47651_act05_tlos_C2_t33c4_z55r5.json` | 6520a47856a093fde1d94ff3dbe8c30b / 8ea3d9c54a29ab32a2389fa383a1414b |
| {1,2} | plain pair with t<=2.04lam | `c47651_act12_tlos_C1_z00a1_u23v23_none.json`, `c47651_act12_tlos_C2_t44c5_z00r0.json` | 3714f2e0f3e8890a613560f5051c8b74 / 2f690dfdc1ccff575ed80fbfa5a8e9e5 |
| {1,3} | plain pair with t<=2.04lam | `c47651_act13_tlos_C1_z00a1_u23v23_none.json`, `c47651_act13_tlos_C2_t44c5_z00r0.json` | b11d85db407448925740d0585a343780 / e6338c5212dcb06cadebc2044a7ebb4d |
| {1,4} | plain pair with t<=2.04lam | `c47651_act14_tlos_C1_z11a5_u02v02_ac.json`, `c47651_act14_tlos_C2_t33c4_z11r1.json` | 6c06b3038ebc5fc886c248bae6b39a29 / 54cc08c72500af4ef095e55b14e2005a |
| {1,5} | plain pair with t<=2.04lam | `c47651_act15_tlos_C1_z00a1_u23v23_none.json`, `c47651_act15_tlos_C2_t44c5_z00r0.json` | 47039f238983ba4844491085908706db / fa2f05041adeab850e3e9d51bda83497 |
| {3,4} | plain pair with t<=2.04lam | `c47651_act34_tlos_C1_z11a4_u02v02_none.json`, `c47651_act34_tlos_C2_t33c5_z11r1.json` | 09c163394ae3daa23c08691830aa6d35 / eb0337b10dece93e2df1fe42a9d53a8d |
| {3,5} | plain pair with t<=2.04lam | `c47651_act35_tlos_C1_z33a2_u01v01_none.json`, `c47651_act35_tlos_C2_t44c5_z33r3.json` | 1be7c7690d55350f2a2e8bf90a90af0c / fc161d33c5bc3bc04de0545aade65478 |

**Class 47637 (stopped; closed elsewhere).** This class is the matching support 2+2+2 (sample support 0 of L-QD) and is closed for finite
families by `LQD/certs/t3_c21_00_11.json` (no hypothesis, ref1 by REF_29); it was in the list only because the bulk engine left it
undecided at depth 1. The work below was stopped on the lead's instruction; the cell files written so far are kept but are not needed, and
the class is NOT claimed closed by them. The support is three blocks {0,5}, {1,4}, {2,3}; a table is (m_a, m_b, m_c), the
off-diagonal cells of the blocks, and t = 6λ − 2(m_a + m_b + m_c). Permutations of the blocks are colour renamings that fix S, so
m_a ≤ m_b ≤ m_c may be assumed; t ≤ 2.04λ is m_a + m_b + m_c ≥ 1.98λ. Cover (`cells47637.py`): the cells of the grid
0, 1/5, …, 1 (in units of λ) with non-decreasing indices whose upper corner has sum ≥ 1.98 (15 cells; the others are empty under
t ≤ 2.04λ). Per cell: a plain pair with the six bounds of the cell and t ≤ 2.04λ, or the loop of §13.4 on the cell (six
averaging files). `sf_cells.py` lists the class as closed only if every cell has verified files whose hypotheses, read from the
files, are exactly the bounds of the cell and t ≤ 2.04λ (`sf_cells47637.json`). When the work was stopped, 7 of the 15 cells were closed and 8 had not finished.

| cell (m_a × m_b × m_c, units of λ) | closed by | first file | md5 |
|---|---|---|---|
| [0, 1/5] × [3/5, 4/5] × [4/5, 1] | AVG | `c47637_cell_0to1o5_3o5to4o5_4o5to1_AVG_c0.json` | 04f517edbb8fd43819a47691e697362f |
| [0, 1/5] × [4/5, 1] × [4/5, 1] | pair | `c47637_free_cell_0to1o5_4o5to1_4o5to1_C1_z00a1_u24v24_ac.json` | 854d343c2b27c5265703fb8a64d12db5 |
| [1/5, 2/5] × [2/5, 3/5] × [4/5, 1] | AVG | `c47637_cell_1o5to2o5_2o5to3o5_4o5to1_AVG_c0.json` | 78a375151f8fd5f081a7be81abd50ee5 |
| [1/5, 2/5] × [3/5, 4/5] × [3/5, 4/5] | AVG | `c47637_cell_1o5to2o5_3o5to4o5_3o5to4o5_AVG_c0.json` | ba892264f1e794527693cd7bd1ec6445 |
| [1/5, 2/5] × [3/5, 4/5] × [4/5, 1] | AVG | `c47637_cell_1o5to2o5_3o5to4o5_4o5to1_AVG_c0.json` | d2e4d7c98cd8ebce7a8ec11a5cf6efdc |
| [1/5, 2/5] × [4/5, 1] × [4/5, 1] | AVG | `c47637_cell_1o5to2o5_4o5to1_4o5to1_AVG_c0.json` | cd04e7a87045ee8fcb10cd76064ea673 |
| [2/5, 3/5] × [2/5, 3/5] × [3/5, 4/5] | OPEN (not run) | – | – |
| [2/5, 3/5] × [2/5, 3/5] × [4/5, 1] | AVG | `c47637_cell_2o5to3o5_2o5to3o5_4o5to1_AVG_c0.json` | e5d3ddad13c411bf36d77f440672bd6e |
| [2/5, 3/5] × [3/5, 4/5] × [3/5, 4/5] | OPEN (not run) | – | – |
| [2/5, 3/5] × [3/5, 4/5] × [4/5, 1] | OPEN (not run) | – | – |
| [2/5, 3/5] × [4/5, 1] × [4/5, 1] | OPEN (not run) | – | – |
| [3/5, 4/5] × [3/5, 4/5] × [3/5, 4/5] | OPEN (not run) | – | – |
| [3/5, 4/5] × [3/5, 4/5] × [4/5, 1] | OPEN (not run) | – | – |
| [3/5, 4/5] × [4/5, 1] × [4/5, 1] | OPEN (not run) | – | – |
| [4/5, 1] × [4/5, 1] × [4/5, 1] | OPEN (not run) | – | – |
