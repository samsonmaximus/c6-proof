# L-QD: soundness of the measure-coupled ("tree-coupled") N-free engine

Status: written by the lane, unrefereed. Labels used for results: Proved / Certified / Evidence / Refuted (verified) / Open.
Files: engine `dq.py`, independent verifier `dqverify.py`, certificates `certs/*.json`, records `results_dq.jsonl`.

## 0. Setting

- Words are balanced maps w : [N] → [6], N = 6k, λ := N/6 = k ≥ 1 (every colour is taken on exactly λ rows).
- A family Π is **RF** if it has no rainbow hexagon (rows x, y, z and words p, q, s with the six colours
  p(x), p(y), q(y), q(z), s(z), s(x) distinct), and **covering** if for every row x and colour c some w ∈ Π has w(x) = c.
- D_pq(a,b) = #{x : p(x) = a, q(x) = b}; supp D_pq ⊆ [6]²; agr(p,q) = Σ_a D_pq(a,a).
- A pair is **sc** if its support lies in one of the 20 masks B×B ∪ Bᶜ×Bᶜ or B×Bᶜ ∪ Bᶜ×B (|B| = 3).
- **Rule of record.** If Π has a non-sc pair, (u, v) is a non-sc pair of minimum agreement t = agr(u,v) among the non-sc
  pairs of Π. Then for ANY two words p, q of Π:  **sc(p,q) or agr(p,q) ≥ agr(u,v)**  (if p = q the support is diagonal,
  hence sc; if {p,q} = {u,v} the second alternative holds with equality; otherwise minimality).
- S = supp D_uv (exact).

Facts taken from REF_24 (refereed there): a hexagon on three words depends only on their three pair supports (A1), and
the rule above is sound (B).

## 1. Instances (configurations)

An **instance** is (S, minagr ∈ {on, off}, hyps, node list). It describes a finite set of words of ONE family and of
row-type measures, as follows.

- **Words.** 0 = u, 1 = v, and coverage words 2, 3, …
- **Nodes.** A node n is a set W_n of words containing 0 and 1. Its measure is
  μ_n(τ) = #{rows x : (w(x))_{w ∈ W_n} = τ}, τ ∈ [6]^{W_n}. Node 0 is the root, W_0 = {u, v}, μ_0 = D_uv.
- **Coverage node** n = cov(P, σ, c): P an earlier node, σ ∈ [6]^{W_P} with (σ_u, σ_v) ∈ S, c a colour.
  W_n = W_P ∪ {w} with ONE new word w. Meaning: *w is a word of Π with w(z) = c for some row z of W_P-type σ.*
  So the **requirement** of n is μ_n(σ, c) > 0.
  - n is **unconditional** if P is the root (σ ∈ S is present because S is the exact support), or if σ is the requirement
    type of P (present whenever P exists).
  - Otherwise n is **conditional**: its **trigger** is the statement "μ_P(σ) > 0". The word w is only claimed to exist
    when the trigger holds (and P exists).
- **Join node** n = join(P_1, …, P_r): W_n = ∪ W_{P_i}, no new word. It only adds the joint measure of words that exist
  already. A join node may carry a requirement only in this case: all words of W_n outside some node P_0 were introduced by
  coverage nodes cov(P_0, σ, c_i) with the SAME P_0 and σ, and the requirement is (σ, c_1, …, c_r). Meaning: the words
  w_1, …, w_r were chosen at ONE row z of type σ (w_i(z) = c_i).
- A node **exists** (is *active*) iff all its parents exist and its trigger (if any) holds.
- **hyps**: optional linear hypotheses on D, Σ_s coef(s)·D(s) ≥ κ·λ with integer coef, κ. They are part of the statement.
- **ghyps, gcl** (optional; "order guards"): *guarded candidate facts* f_i: Σ_s coef_i(s)·D(s) ≥ 0, each with a Boolean guard
  H_i, and a list gcl of pairs (i, j) with coef_i = −coef_j. They are NOT hypotheses: the true value of H_i is
  [f_i holds for D_uv], and for a pair in gcl at least one of f_i, f_j holds for every D (a number is ≥ 0 or ≤ 0). In the
  engine they are used for comparisons D(s) ≤ D(s′) of two cells, so that the SAT solver performs the case split on the
  order of the entries of D.

**Lemma 1.1 (the configuration exists in every covering family).** Let Π be covering, u, v ∈ Π with supp D_uv = S.
Then words can be chosen for all coverage nodes, in the order of the node list, such that every existing node satisfies
its requirement.
*Proof.* Process nodes in order. For n = cov(P, σ, c): if P exists and μ_P(σ) > 0 (automatic when n is unconditional),
pick a row z of type σ and, by covering, w ∈ Π with w(z) = c. If several coverage nodes cov(P, σ, c_i) feed a join node
with a requirement, pick the SAME row z for all of them. Join nodes need no choice. ∎

No word is required to be distinct from another, and nothing is assumed about N.

**Facts about the measures of existing nodes (F1–F5).**
- F1 (marginals). If P is a parent of n then Σ_{τ : τ|W_P = σ} μ_n(τ) = μ_P(σ) for every σ.
- F2 (balance). For every word w ∈ W_n and colour c: Σ_{τ : τ_w = c} μ_n(τ) = λ.
- F3 (requirement). μ_n(req_n) ≥ 1; at the root D(s) ≥ 1 for s ∈ S and D = 0 outside S.
- F4 (min-agreement, only if minagr = on). For words i, j ∈ W_n, {i,j} ≠ {0,1}: sc(i,j) or
  Σ_τ μ_n(τ)([τ_i = τ_j] − [τ_u = τ_v]) ≥ 0. (Both sums are agreements counted over all rows.)
- F5 (RF). For words i < j < l of one node and distinct colours a, b, c, d, e, f: not all of
  (a,f) ∈ supp D_il, (b,c) ∈ supp D_ij, (d,e) ∈ supp D_jl.

## 2. The cut rule for coupled nodes

Let X be a set of nodes. A **cut** consists of integers
- β_a, γ_b (a, b ∈ [6]); ζ_s ≥ 0 (s ∈ S); η_h ≥ 0 (one per hypothesis);
- for each n ∈ X (n ≠ root): α_{n,P}(σ) for each parent P of n and σ ∈ [6]^{W_P} (free sign); y_{n,w}(c) for the new
  word w of n (free sign); z_n ≥ 0 (only if n has a requirement); ω_{n,ij} ≥ 0 for pairs {i,j} ⊆ W_n other than {0,1}.

Define, for τ ∈ [6]^{W_n},

    g_n(τ) = Σ_P α_{n,P}(τ|W_P) + y_{n,w}(τ_w) + z_n·[τ = req_n] + Σ_{ij} ω_{n,ij}·([τ_i = τ_j] − [τ_u = τ_v])
             − Σ_{m ∈ X, n parent of m} α_{m,n}(τ),
    g_0(a,b) = β_a + γ_b + ζ_{ab} + Σ_h η_h·coef_h(a,b) − Σ_{m ∈ X, root parent of m} α_{m,0}(a,b),
    c_λ      = Σ_a β_a + Σ_b γ_b + Σ_{n,w,c} y_{n,w}(c) + Σ_h η_h κ_h,
    Z        = Σ_s ζ_s + Σ_n z_n.

(g_n is also defined, by the last sum alone, for parents of nodes of X that are not themselves in X.)

**Side conditions:** c_λ ≥ 0;  Z > 0 or c_λ > 0;  g_0(s) ≤ 0 for every s ∈ S.

Guarded facts are treated like hypotheses with κ = 0 (multiplier η_i ≥ 0, term η_i·coef_i in g_0); the rule then
assumes "f_i holds" for every guarded fact with η_i > 0, and the clause gets the literal ¬H_i.

> **Cut rule.** Assume all nodes of X and their ancestors exist, the hypotheses with η_h > 0 hold, and for every
> ω_{n,ij} > 0 the inequality agr(i,j) ≥ agr(u,v) holds. Then there are a node n ≠ root (in X or a parent of a node of X)
> and a type τ with (τ_u, τ_v) ∈ S, g_n(τ) > 0 and μ_n(τ) > 0.

*Proof.* Let Σ := Σ_n Σ_τ μ_n(τ) g_n(τ), summed over the root, X, and the parents of nodes of X. Expand term by term.
- α-terms. For m ∈ X with parent P: Σ_τ μ_m(τ) α_{m,P}(τ|W_P) = Σ_σ α_{m,P}(σ) μ_P(σ) by F1, and this is cancelled by the
  term −α_{m,P}(σ) inside g_P. So all α-terms cancel.
- β, γ: Σ_{a,b} D(a,b)(β_a + γ_b) = λ(Σβ + Σγ) by F2 at the root. y-terms: Σ_τ μ_n(τ) y_{n,w}(τ_w) = λ Σ_c y_{n,w}(c) by F2.
- ζ: Σ_s ζ_s D(s) ≥ Σ_s ζ_s (F3). z: z_n μ_n(req_n) ≥ z_n (F3). ω: ω·(agr(i,j) − agr(u,v)) ≥ 0. η: η_h Σ coef_h D ≥ η_h κ_h λ.

Hence Σ ≥ λ·c_λ + Z > 0 (λ ≥ 1, c_λ ≥ 0, and Z > 0 or c_λ > 0). The root contributes Σ_s D(s) g_0(s) ≤ 0, because D
vanishes outside S and g_0 ≤ 0 on S. So some n ≠ root and τ have μ_n(τ) g_n(τ) > 0; μ_n(τ) > 0 forces
(τ_u, τ_v) ∈ S. ∎

This generalises QPROOF §2 (one node, no coupling: α = 0) and L-QB's `star.py` rule (depth 1). The α's are the free
multipliers of the coupling equalities F1. Nothing depends on N: the rule is homogeneous in (μ, λ).

**As a clause.** With the Boolean variables of §3:

    ⋁_{n, τ : g_n(τ) > 0, (τ_u,τ_v) ∈ S} A_n(τ)   ∨   ⋁_{ω_{n,ij} > 0} ¬G_ij   ∨   ⋁_{m ∈ anc(X), m conditional} ¬Trig_m   ∨   ⋁_{η_i > 0, i guarded} ¬H_i .

How the integers were found (floating-point LP, rounding) is irrelevant; the verifier recomputes g, c_λ, Z and the side
conditions in exact integer arithmetic for every stored cut. A certificate stores base cuts and a list of automorphisms
of the instance; for a base cut flagged `sym` the verifier applies every automorphism to the MULTIPLIERS and verifies each
image as an ordinary cut (§2b). So the validity of an image clause never rests on a symmetry argument, only on its own
integers. (Correction, 28 Nov, after REF_28: an earlier version of the verifier re-derived only a random sample of the
images and added the others literal-wise; the images are essential for UNSAT, so every image is now re-derived.)

### 2b. Images of cuts under automorphisms of the instance

An **automorphism** of an instance is h = (π, sw, wm, nm): π ∈ S_6, sw ∈ {0,1}, wm a bijection of the words, nm a
bijection of the nodes, such that: wm exchanges u and v iff sw = 1; S is invariant under (a,b) ↦ (πa, πb) (transposed
if sw = 1); W_{nm(n)} = wm(W_n); nm maps parents to parents and wm maps the new word of n to the new word of nm(n);
with the type map (hτ)_{wm(w)} := π(τ_w), requirements go to requirements and triggers to triggers; the hypotheses are
permuted among themselves.

For a cut c let hc be the cut with all indices relabelled (β ↔ γ if sw = 1). Then g′_{nm(n)}(hτ) = g_n(τ) for every n, τ,
c_λ′ = c_λ, Z′ = Z and g′_0 ≤ 0 on S: every term of g is relabelled (α over parent types, y over colours, z at the
requirement; the ω-term because [τ_i = τ_j] is invariant under π and [τ_u = τ_v] under the swap; the η-term because the
hypotheses are permuted). So hc satisfies the side conditions and **its clause is the literal-wise image of the clause
of c**.

The verifier does not rely on this lemma: it checks that every listed h is an automorphism in this sense, relabels the
multipliers, and verifies every image hc as an ordinary cut (side conditions and g recomputed on all types). It also
asserts that the resulting clause equals the literal-wise image, as a consistency check of the lemma.

## 3. The CNF and why UNSAT refutes the configuration

Variables.
- Q_ij(a,b) for every pair of words i < j inside some node, {i,j} ≠ {0,1}.
- G_ij and 20 selectors sel_ij,m for the same pairs (only if minagr = on).
- A_n(τ) for nodes n ≠ root and types τ with (τ_u, τ_v) ∈ S (created on demand).
- Trig_m := A_P(σ) for a conditional node m = cov(P, σ, c).

Clauses.
1. RF: for words i < j < l of one node and every ordering (a,b,c,d,e,f) of the six colours:
   ¬Q_il(a,f) ∨ ¬Q_ij(b,c) ∨ ¬Q_jl(d,e), where a literal of the pair (0,1) is replaced by the constant [cell ∈ S].
2. Min-agreement: G_ij ∨ ⋁_m sel_ij,m ∨ ⋁ ¬Trig (triggers of the ancestors of the first node containing i and j);
   sel_ij,m → ¬Q_ij(a,b) for (a,b) outside mask m.
3. Presence: A_n(τ) → Q_ij(τ_i, τ_j) for all pairs of W_n other than (0,1); A_n(τ) → A_P(τ|W_P) for parents P ≠ root.
4. Requirement: A_n(req_n) ∨ ⋁ ¬Trig (triggers of n and of its ancestors).
5. Cut clauses (§2).
6. Order guards: H_i ∨ H_j for every pair (i, j) in gcl (the verifier checks coef_i = −coef_j, κ = 0).

**Truth assignment of a real configuration** (words chosen as in Lemma 1.1):
- for existing nodes: Q_ij(a,b) = [(a,b) ∈ supp D_ij], A_n(τ) = [μ_n(τ) > 0], G_ij = [agr(i,j) ≥ agr(u,v)],
  sel_ij,m = [supp D_ij ⊆ mask m];
- H_i = [Σ_s coef_i(s) D_uv(s) ≥ 0];
- every variable that mentions a word of a non-existing node, or a type of a non-existing node: false.

**Lemma 3.1.** This assignment satisfies every clause.
*Proof.*
1. RF: F5 when the three words exist; otherwise some Q-literal is false, and the clause has only negative Q-literals.
2. If the first node containing i, j exists, F4 gives G_ij or some selector. If it does not exist, one of the triggers on its
   ancestor chain is false (a node exists iff its parents exist and its trigger holds), so a literal ¬Trig is true.
   Selector implications: a true selector means supp D_ij ⊆ mask.
3. μ_n(τ) > 0 implies every pair projection is in the support and, by F1, μ_P(τ|W_P) > 0. For non-existing n, A_n(τ) is
   false.
4. F3 if n exists; otherwise a trigger on the chain is false.
5. If all nodes of X and their ancestors exist: the cut rule gives a true A_n(τ) with g_n(τ) > 0, unless some guard with
   ω > 0 is false, in which case ¬G_ij is true. If some node of anc(X) does not exist, a literal ¬Trig_m is true: take a
   minimal non-existing node m of anc(X); its parents exist, so its trigger is false, and m is conditional.
   A guarded fact with η_i > 0 either holds (then it is used like a hypothesis) or H_i is false and ¬H_i is true.
6. One of f_i ≥ 0, −f_i ≥ 0 holds. ∎

Remark on Trig_m = A_P(σ). When P exists the assignment makes it exactly "μ_P(σ) > 0", which is the trigger. The
engine treats a false trigger variable as μ_P(σ) = 0 in the LP; this is only a search heuristic and plays no role in
soundness, because every cut is re-derived from its integers.

**Theorem 3.2 (what an UNSAT instance proves).** If the CNF of an instance (S, minagr, hyps, nodes) is unsatisfiable, then for
every N there is no covering RF family Π of balanced N-words containing a pair (u, v) with
- supp D_uv = S,
- (if hyps ≠ ∅) D_uv satisfying the hypotheses,
- (if minagr = on) every two words p, q among the words of the configuration satisfying sc(p,q) or agr(p,q) ≥ agr(u,v).

In particular (minagr = on, no hyps): **S is not the support of the minimum-agreement non-sc pair of any covering RF family,
for any N.** With minagr = off: no covering RF family contains any pair with support S.
*Proof.* Lemma 1.1 gives the configuration; Lemma 3.1 gives a satisfying assignment. ∎

What is used of Π: RF only on triples of words inside one node; covering only for the cells named by the coverage
nodes (one row of each listed type, chosen after the parent words); the rule of record only for pairs of words inside
one node. The words of different branches are never compared.

## 4. What the verifier does (`dqverify.py`, no code shared with `dq.py`)

1. Checks that the node list is a legal instance in the sense of §1 (in particular: a coverage node is unconditional
   only in the two cases allowed there, and a join requirement only for words of one row group).
2. Rebuilds clauses 1–4 from the definitions.
3. For every stored cut: asserts the sign conditions, c_λ ≥ 0, (Z > 0 or c_λ > 0), g_0 ≤ 0 on S, that each α refers to a
   parent, each y to the new word of its node, each z to a node with a requirement, each ω to a pair inside the node;
   recomputes g_n on all types and writes the clause, including ¬Trig for all conditional ancestors of the nodes used.
4. Writes DIMACS, runs CaDiCaL with a DRAT proof and drat-trim; records md5, header, clause count of the file, result,
   check.

"Certified" below means: step 3 passed for every cut, CaDiCaL says UNSATISFIABLE, drat-trim says VERIFIED, header = file.

## 5. Feasible answers

FEASIBLE means: for one Boolean assignment the joint LP over all existing nodes has a solution with D > 0 on S and all
requirements positive. It is a statement about the relaxation only. A feasible answer is *realised* (`realise.py`) by
scaling a rational solution to integers and writing the words row by row; the words are then checked by brute force
(`wcheck.py`, own code): balance, supp D_uv = S, every requirement row, the conditional coverage statement for every
trigger type, RF for every triple inside a node (hexagon search on rows), and sc-or-agreement for every pair inside a node.

## 6. Instances and exact statements

Every statement below has the form of Theorem 3.2 and covers ONLY the named support S:
*for every N, no covering RF family of balanced N-words has a non-sc pair (u, v) of minimum agreement with
supp D_uv = S* (after a renaming of the colours where stated). Records (md5, header, clause count, CaDiCaL result,
drat-trim result) are in `results_dq.jsonl`; the last record of a certificate is the one of record.

### 6.1 Stars. Notation n_l := D(0,l)
For S = diag(1..5) ∪ {(0,l),(l,0) : l ∈ L} (with or without (0,0)) the line sums of D give D(l,0) = D(0,l) = n_l for l ∈ L and
D(c,c) = λ for c ∉ L ∪ {0}. A permutation of the colours that fixes 0 and maps L to L maps S to S and preserves
balance, RF, covering, sc and all agreements, hence the rule of record. So the leaves may be renamed so that an ordering
hypothesis on (n_l) holds. Each certificate lists the hypothesis twice (for D(0,·) and for D(·,0)); the second copy
follows from the first.

Common tree ("subtree (d, c2)"): p covers a (d,d)-row in colour c2; E := {1..5} ∖ {d, c2}; for g ∈ E and c3 ∈ E ∖ {g}:
IF a row of (u,v,p)-type (g,g,g) exists, q_{g,c3} covers one such row in colour c3 (six conditional words, each chosen
on its own row). Nodes: (u,v), (u,v,p), (u,v,p,q_{g,c3}). RF on every triple inside a node; rule of record on (u,p),
(v,p), (u,q), (v,q), (p,q).

| name | S | cells | hypothesis (after renaming) | subtree (d,c2) | certificate |
|---|---|---|---|---|---|
| S5 | L = {1..5}, (0,0) absent | 15 | n_1, n_2 ≤ n_3, n_4, n_5 | (1,2) | `starlem_12_12345_both_hand_vcol` |
| S5c | L = {1..5}, (0,0) present | 16 | same | (1,2) | `starlem_12_12345c_both_hand_vcol` |
| S4 | L = {1..4}, (0,0) absent | 13 | n_1 ≤ n_2, n_3, n_4 | (5,1) | `starlem_51_1234_c2_hand_vcol` (also (1,5): `starlem_15_1234_d_hand_vcol`) |
| S3 | L = {1,2,3}, (0,0) absent | 11 | n_1, n_2 ≤ n_3 | (1,2) | `starlem_12_123_both_hand_vcol` |
| S3c | L = {1,2,3}, (0,0) present | 12 | same | (1,2) | `starlem_12_123c_both_hand_vcol` |

Renaming: S5, S5c, S3, S3c: the two leaves with the smallest n are named 1 and 2 (ties arbitrary; the hypothesis is
symmetric in 1, 2). S4: a leaf with the smallest n is named 1. In S4 the colour 5 is not a leaf: all λ rows of colour 5
are agreement rows, and p covers one of them.

Not covered: the 4-leaf star with (0,0) present (the S4 instance is FEASIBLE there); every support with further cells.

### 6.2 Matching support 2+2+2: S = diag ∪ {05, 50, 14, 41, 23, 32} (12 cells)
Instance `t3_c21_00_11`, no hypothesis on D. One (0,0)-row x is covered in the colours 1..5 by five words s_1..s_5 (all
chosen at x), one (1,1)-row x′ in the colours 0,2,3,4,5 by five words s′ (all chosen at x′). Nodes: (u,v), the ten
(u,v,s), and for each of the two rows the ten join nodes (u,v,s_c,s_c′) with requirement (a,a,c,c′). RF on triples inside
nodes, rule of record on pairs inside nodes (so on (s_c, s_c′) for two words of the same row, never across rows).

### 6.3 Validation instances (L-QB's results, now certified)
| instance | S | words | hypotheses |
|---|---|---|---|
| `i4_445` (Lemma M) | identity ∪ 4-cycle (0123) | one word covering (4,4) in colour 5 | none |
| `full36_pairs` | all 36 cells | 15 words: (a,a) in colour c, a < c | none |
| `circ4_24_all` | circulant {0,1,2,3}, 24 cells | one word for each of the 102 coverage cells | none |
| `J_p031_all` | J3+J3+(0,3),(3,1), 20 cells | one word for each of the 86 coverage cells | none |

Nodes are (u,v,w) only; the words are coupled through D alone.

### 6.4 Depth-1 instances: J-type support and the class (b) sample
Design L1: one coverage word for EVERY coverage cell (a,b;c), (a,b) ∈ S, c ∉ {a,b}; nodes (u,v,w) only; the words are
coupled through D alone; rule of record on (u,w), (v,w); no hypothesis on D.

- `J_t03_14_all`: S = J3+J3 ∪ {(0,3),(3,0),(1,4),(4,1)} (22 cells), 94 words.
- `classb_<i>_L1`: support number i of `classb_sample200.json` (a stratified sample of L-QH's non-forcing full-diagonal
  non-sc list; `mksample.py`, seed 811). Each certificate is a statement about that one support.

- `classb_<i>_RG` (i = 16, 22, 94, 197): design L1 plus, for every diagonal row type (a,a), the join nodes (u,v,s_c,s_c′)
  of the words covering ONE (a,a)-row in two colours (requirement (a,a,c,c′)).
- `classb_<i>_L2g` (i = 21, 22, 197): design L1 plus, under every word p covering an (a,a)-row in colour c, the conditional
  words covering a row of (u,v,p)-type (g,g,g) in colour c3, for every g with (g,g) ∈ S, g ∉ {a,c}, and c3 ∉ {g,a,c}.

Not certified, and not claimed: J3+J3 ∪ {(0,3),(3,0)} (three designs stopped at the 600 s cap), the 4-leaf star with
(0,0) present, and the sample supports listed as FEASIBLE or UNKNOWN in the lane report.

No certificate of record uses guarded facts (ghyps); they occur only in experiments.

## 7. Design note: cuts valid for ALL supports (what a symbolic cover of class (b) needs). NOT implemented

Everything above fixes S. For a cube cover in the style of QPROOF §6b the 36 cells become Boolean variables s(a,b) =
[D_uv(a,b) > 0], and every clause must be valid for every support. The coupled cut rule extends as follows.

**Universal instance.** The node list no longer depends on S. A level-1 coverage node cov(root, (a,b), c) becomes
CONDITIONAL with trigger s(a,b) (the word exists when a row of type (a,b) exists). Types of a node range over all of
[6]^{W_n}; A_n(τ) → s(τ_u, τ_v). In the RF clauses the pair (u,v) contributes the literal ¬s(b,c) instead of a constant.

**Cut rule with S free.** Same multipliers, but ζ and g_0 are defined on all 36 cells, and there is no side condition
on g_0. Assume the nodes of X exist, the guards with ω > 0 hold and s(a,b) holds for every cell with ζ_ab > 0. Then

    Σ_n Σ_τ μ_n(τ) g_n(τ)  ≥  λ c_λ + Σ_{ζ_ab > 0} ζ_ab D(a,b) + Σ z_n μ_n(req_n)  >  0     (c_λ ≥ 0, and Z > 0 or c_λ > 0)

by the identity of §2 (the α-terms cancel by F1, which does not involve S). Hence some node n (now possibly the root)
and type τ have g_n(τ) > 0 and μ_n(τ) > 0. Clause:

    ⋁_{n ≠ root, g_n(τ) > 0} A_n(τ)  ∨  ⋁_{g_0(a,b) > 0} s(a,b)  ∨  ⋁_{ζ_ab > 0} ¬s(a,b)  ∨  ⋁ ¬G  ∨  ⋁ ¬Trig  ∨  ⋁ ¬H ,

where the triggers now include s(a,b) for the level-1 nodes used. This clause is true for every family and every pair
(u,v), whatever supp D_uv is. A cut found for one support S (g_0 ≤ 0 on S) is turned into this form by evaluating g_0 on
the cells outside S; the Farkas LP should penalise g_0 > 0 there, exactly as it penalises g > 0 on non-allowed types, so
that the clause uses few s-literals and the cubes are large.

**Kills and cubes.** With F_univ = all clauses of the universal instance and the pool of cuts: S is killed iff
F_univ ∧ [s := S] is UNSAT; an UNSAT core over the 36 assumptions is a killed cube; the master (ADM = total support,
non-sc, full diagonal; blocked images h(c), h in the group of order 1440; listed resistant supports) is as in QPROOF §6b.
The group acts on the universal instance (it is invariant), so images of cubes are killed cubes.

**Renaming hypotheses do not fit a cube** (S5, S4, S3 use "name the two smallest leaves 1, 2", a statement about D).
Replace the hypothesis by guarded facts H(s ≤ s′) with the valid clauses H(s ≤ s′) ∨ H(s′ ≤ s), and add all images of
the lemma cuts under the group. `ordlift.py` tests this on S5 (full star tree, 20 subtrees, 240 images per cut).

**Cost.**
- Verifier and Farkas LP: types over 36 cells instead of |S|: a factor 36/|S| (1.5 to 3) per node.
- Depth-1 universal design: 150 level-1 words (one per (a,b,c)), 216 types each. Cuts are shared by all supports, so
  the cost per support falls as the pool grows (as in L-QH's unified engine); today a fresh depth-1 coupled kill takes
  1 s to 60 s and 10 to 80 joint cuts.
- Unknown: the number of cubes. In the sample of §6.4 about 60 % of the depth-1 kills of class (b) need the coupling
  through D (joint cuts over 2 to 6 words), so the cubes will be longer than L-QH's 3-word cubes.
- The depth-1 survivors (about 10 % of the sample) need row groups with join nodes (as for the matching support) or
  conditional words; in the universal instance that is at most 36 row groups with at most 10 join nodes of 1296 types.
