# L-QC: soundness of the universal depth-1 instance and of the cube rule (class (b) of Q′)

Status: written by the lane, unrefereed. Labels used for results: Proved (hand proof) / Certified (standard of §6) /
Evidence / Open. Files: engine `cq.py`, cover driver `cover.py`, independent verifier `cqverify.py`, semantic tests
`cutval.py`, census `census.c`.

This document extends `LQD/DPROOF.md` (the measure-coupled engine for ONE support) to a single instance that is valid for
EVERY support. It implements DPROOF §7. Nothing here uses the "non-forcing" hypothesis.

## 0. Setting and the statement of a kill

- Words are balanced maps w : [N] → [6], N = 6λ, λ ≥ 1 (each colour on exactly λ rows).
- A family Π is **RF** if it has no rainbow hexagon: no rows x, y, z and words p, q, s ∈ Π with the six colours
  p(x), p(y), q(y), q(z), s(z), s(x) distinct. Π is **covering** if for every row x and colour c some w ∈ Π has w(x) = c.
- D_pq(a,b) = #{x : p(x) = a, q(x) = b}; agr(p,q) = Σ_a D_pq(a,a). A pair is **sc** if supp D_pq lies inside one of the 20
  masks B×B ∪ Bᶜ×Bᶜ or B×Bᶜ ∪ Bᶜ×B (|B| = 3).
- **Rule of record.** If Π has a non-sc pair, (u, v) is a non-sc pair of MINIMUM agreement among all non-sc pairs of Π.
  Then for any two words p, q of Π: sc(p,q) or agr(p,q) ≥ agr(u,v).
- A **cell** is a pair (a,b) ∈ [6]²; S = supp D_uv. A **cube** is a pair (pos, neg) of disjoint sets of cells; a support S
  **matches** the cube if pos ⊆ S and neg ∩ S = ∅.

> **Statement proved by a certified cube (pos, neg).** For every N there is no covering RF family Π of balanced N-words
> with a pair (u, v) such that (i) every two words p, q of Π satisfy sc(p,q) or agr(p,q) ≥ agr(u,v), and
> (ii) supp D_uv matches the cube.

In particular no support matching the cube is the support of the pair of record. Hypothesis (i) is used only for the pairs
(u, w) and (v, w), w one of the coverage words below.

## 1. The universal depth-1 configuration

**Labels.** There are 150 labels m = (a, b, c) with a, b, c ∈ [6], c ∉ {a, b}; (a,b) is the **base cell** of m.

**Lemma 1.1 (existence).** Let Π be covering and u, v ∈ Π. For every label m = (a,b,c) with D_uv(a,b) > 0 there is a
word w_m ∈ Π and a row x with u(x) = a, v(x) = b, w_m(x) = c.
*Proof.* Take a row x of type (a,b) and, by covering, a word of Π with colour c at x. ∎

For such m put μ_m(x,y,z) = #{rows r : u(r) = x, v(r) = y, w_m(r) = z} (a measure on the 216 **types**). We say the node m
**exists** if D_uv(a,b) > 0. No word is required to be different from another one. Nothing is assumed about N.

**Facts for an existing node m = (a,b,c).**
- F1 (marginal). Σ_z μ_m(x,y,z) = D_uv(x,y) for all 36 cells (x,y). In particular μ_m(x,y,z) > 0 implies D_uv(x,y) > 0.
- F2 (balance). Σ_{x,y} μ_m(x,y,z) = λ for every z; Σ_b D_uv(a,b) = λ and Σ_a D_uv(a,b) = λ.
- F3 (requirement). μ_m(a,b,c) ≥ 1. And D_uv(s) ≥ 1 for every cell s ∈ supp D_uv (integrality).
- F4 (rule of record). sc(u, w_m) or Σ_τ μ_m(τ)([τ_x = τ_z] − [τ_x = τ_y]) = agr(u,w_m) − agr(u,v) ≥ 0; the same for v with
  [τ_y = τ_z].
- F5 (RF on the triple u, v, w_m). For every ordering (c1,…,c6) of the six colours, not all of: (c1,c6) ∈ supp D_{u,w_m},
  (c2,c3) ∈ supp D_uv, (c4,c5) ∈ supp D_{v,w_m}. (A hexagon on three words uses one row for each pair of words.)

The pair matrix D = D_uv is the same in F1 for all nodes: this is the coupling ("through D").

## 2. The cut rule with the support free

A **cut** consists of integers
- β_a, γ_b (a, b ∈ [6]); ζ_s ≥ 0 for the 36 cells s;
- a non-empty set X of labels, and for each m ∈ X: α_m(s) for the 36 cells s (any sign), y_m(z) for z ∈ [6] (any sign),
  z_m ≥ 0, ωu_m ≥ 0, ωv_m ≥ 0.

Define, for a cell s = (x,y) and a type τ = (x,y,z), with m = (a,b,c):

    g_0(s)   = β_x + γ_y + ζ_s − Σ_{m ∈ X} α_m(s)
    g_m(τ)   = α_m(x,y) + y_m(z) + z_m·[τ = (a,b,c)] + ωu_m·([x = z] − [x = y]) + ωv_m·([y = z] − [x = y])
    c_λ      = Σ_a β_a + Σ_b γ_b + Σ_{m ∈ X} Σ_z y_m(z)
    Z        = Σ_s ζ_s + Σ_{m ∈ X} z_m

**Side conditions:** c_λ ≥ 0, and (Z > 0 or c_λ > 0). There is NO condition on g_0.

> **Cut rule.** Let u, v be balanced words and suppose: every node m ∈ X exists and has its word w_m as in Lemma 1.1;
> D_uv(s) > 0 for every cell s with ζ_s > 0; agr(u,w_m) ≥ agr(u,v) whenever ωu_m > 0; agr(v,w_m) ≥ agr(u,v) whenever
> ωv_m > 0. Then
> (a) some cell s has g_0(s) > 0 and D_uv(s) > 0, or
> (b) some m ∈ X and type τ have g_m(τ) > 0 and μ_m(τ) > 0.

*Proof.* Put Σ := Σ_s D(s) g_0(s) + Σ_{m ∈ X} Σ_τ μ_m(τ) g_m(τ) and expand.
- α: Σ_τ μ_m(τ) α_m(τ_x,τ_y) = Σ_s α_m(s) D(s) by F1; it cancels against the term −α_m(s) D(s) of the root. (F1 holds on all 36
  cells; no support is involved.)
- β, γ: Σ_s D(s)(β_x + γ_y) = λ(Σβ + Σγ) by F2. y: Σ_τ μ_m(τ) y_m(τ_z) = λ Σ_z y_m(z) by F2.
- ζ: Σ_s ζ_s D(s) ≥ Σ_s ζ_s, because D(s) ≥ 1 where ζ_s > 0 (hypothesis, F3). z: z_m μ_m(a,b,c) ≥ z_m (F3, m exists).
- ω: ωu_m (agr(u,w_m) − agr(u,v)) ≥ 0 and the same for v (hypothesis).

So Σ ≥ λ c_λ + Z > 0, because λ ≥ 1, c_λ ≥ 0 and (Z > 0 or c_λ > 0). All D(s) and μ_m(τ) are ≥ 0, so one product
D(s) g_0(s) or μ_m(τ) g_m(τ) is positive. ∎

The rule is a counting statement about balanced words. It uses neither RF nor covering nor the rule of record (these enter
through the hypotheses "the node exists" and "agr ≥ agr(u,v)", which become literals of the clause). Compared with DPROOF
§2: the condition "g_0 ≤ 0 on S" is dropped and alternative (a) is added; ζ is allowed on every cell, at the price of the
hypothesis D(s) > 0.

**The clause of a cut** (variables of §3):

    ⋁_{m ∈ X, g_m(τ) > 0} A_m(τ)  ∨  ⋁_{g_0(s) > 0} s(s)  ∨  ⋁_{ζ_s > 0} ¬s(s)  ∨  ⋁_{m ∈ X} ¬s(base cell of m)
       ∨  ⋁_{ωu_m > 0} ¬Gu_m  ∨  ⋁_{ωv_m > 0} ¬Gv_m .

It depends on the integers of the cut only. In particular it does not depend on the support for which the engine found the
cut. This is the point of the whole design: **a cut found while working on one support is a valid clause for every
support, because its guards are computed on all 36 cells from the multipliers.** A clause that contains both s(s) and
¬s(s) is a tautology (harmless).

*How the engine chooses the multipliers (irrelevant for soundness).* For the current support S and a Boolean model it solves
a Farkas LP in which g_0 ≤ 0 is required on S and g_m ≤ 0 on the types allowed by the model. On the cells outside S the
α_m(s) are free; the engine picks them so that as few cells as possible give a literal s(s) (`fix_absent`: if possible,
all types over s with g_m > 0 are types already forbidden by P or R in the model, and g_0(s) ≤ 0). This only affects how
large the learnt cubes are.

**Images.** For a colour permutation π and sw ∈ {0,1} the image of a cut relabels all indices (cells (x,y) ↦ (πx,πy),
transposed if sw = 1; labels (a,b,c) ↦ (πa,πb,πc), with a, b exchanged if sw = 1; β ↔ γ and ωu ↔ ωv if sw = 1). The image
is again a list of integers of the same form. The verifier computes the image of the MULTIPLIERS and verifies it as an
ordinary cut; no symmetry argument is used for cut clauses.

## 3. The CNF F_univ

Variables (the numbering is a convention of the certificate format; engine and verifier each implement it):

| variable | number | meaning in a real configuration |
|---|---|---|
| s(a,b) | 1 + 6a + b | D_uv(a,b) > 0 |
| P_m(x,z) | base_m + 6x + z | (x,z) ∈ supp D_{u,w_m} |
| R_m(y,z) | base_m + 36 + 6y + z | (y,z) ∈ supp D_{v,w_m} |
| Gu_m, Gv_m | base_m + 72, base_m + 73 | agr(u,w_m) ≥ agr(u,v), agr(v,w_m) ≥ agr(u,v) |
| selu_m,k, selv_m,k | base_m + 74 + k, base_m + 94 + k | supp D_{u,w_m} (resp. v) lies in sc mask k (k = 0..19) |
| A_m(x,y,z) | base_m + 114 + 36x + 6y + z | μ_m(x,y,z) > 0 |

base_m = 37 + 330·(index of m in the lexicographic list of the 150 labels). 49,536 variables.

Clauses, for every label m = (a,b,c) (313,650 in all):
1. RF (720): ¬P_m(c1,c6) ∨ ¬s(c2,c3) ∨ ¬R_m(c4,c5) for every ordering (c1..c6) of the colours.
2. Rule of record (2 × 361): Gu_m ∨ ⋁_k selu_m,k ∨ ¬s(a,b); selu_m,k → ¬P_m(x,z) for (x,z) outside mask k; the same for v, R.
3. Presence (648): A_m(x,y,z) → P_m(x,z); A_m(x,y,z) → R_m(y,z); A_m(x,y,z) → s(x,y).
4. Requirement (1): A_m(a,b,c) ∨ ¬s(a,b).
5. Cut clauses (§2), any number.

**Truth assignment of a real configuration.** Let Π be covering and RF, u, v ∈ Π, and suppose hypothesis (i) of §0. Choose
w_m for every existing node (Lemma 1.1). Set s(a,b) = [D_uv(a,b) > 0]. For an existing node m set P, R, Gu, Gv, sel, A to
the truth values in the table. For a node that does not exist set ALL its variables false.

**Lemma 3.1.** This assignment satisfies every clause of 1–5.
*Proof.* 1: for an existing node this is F5 (with s(c2,c3) = [(c2,c3) ∈ supp D_uv]); otherwise P_m(c1,c6) is false.
2: if m exists, hypothesis (i) for the pair (u, w_m) gives Gu_m or a selector (if w_m = u the support is diagonal, hence sc);
if not, ¬s(a,b) is true. A true selector means the support lies in the mask. 3: μ_m(τ) > 0 gives the two projections and,
by F1, D_uv(x,y) > 0; for a non-existing node A is false. 4: F3, or ¬s(a,b) is true. 5: if some m ∈ X does not exist, the
literal ¬s(base cell of m) is true. If some ζ_s > 0 has D(s) = 0, ¬s(s) is true. If a guard needed by ω is false, its
negative literal is true. Otherwise the hypotheses of the cut rule hold and it gives a true literal s(s) with g_0(s) > 0 or a
true A_m(τ) with g_m(τ) > 0. ∎

**Theorem 3.2 (cube kill).** Let 𝒞 be a set of cut clauses, each derived from integers satisfying the side conditions of
§2. If F_univ ∧ 𝒞 ∧ ⋀_{s ∈ pos} s(s) ∧ ⋀_{s ∈ neg} ¬s(s) is unsatisfiable, the statement of §0 holds for the cube (pos, neg).
*Proof.* A family as in the statement gives, by Lemma 3.1, an assignment satisfying F_univ ∧ 𝒞, and (ii) says that it
satisfies the cube literals. ∎

**Why a cube kill is a statement about ALL supports in the cube.** The CNF of Theorem 3.2 contains no clause that depends
on a particular support: F_univ is fixed, and each cut clause is recomputed by the verifier from its integers on all 36
cells and all 216 types (§2). The support S on which the engine was working when it found a cut enters nowhere. The cube
is the set of support literals in an UNSAT core; the certificate contains only these literals as assumptions, so the
refutation is valid for every assignment of the remaining support variables.

**Batches.** For cubes c_1..c_B the verifier writes F_univ ∧ 𝒞 ∧ (t_1 ∨ … ∨ t_B) ∧ ⋀_i ⋀_{ℓ ∈ c_i} (¬t_i ∨ ℓ) with new variables
t_i. This is unsatisfiable iff every F_univ ∧ 𝒞 ∧ c_i is (if one were satisfiable, extend its model by t_i true, the other
t false).

## 4. From cubes to classes of supports

**Symmetry of the statement (Proved, as in QPROOF §6b and REF_24).** Let π be a colour permutation. Renaming the colours
of all words by π maps covering RF families to covering RF families, preserves balance, all agreements and sc (the 20
masks are permuted), hence the rule of record, and maps supp D_uv to its image. Exchanging the names u and v transposes
supp D_uv. So the set of supports that can occur as the support of a pair satisfying (i) in a covering RF family is
invariant under the group Γ of order 1440. Consequently: **if one member of a Γ-class of supports matches a certified
cube, no member of the class is the support of the pair of record.** The cover driver marks a class as covered when some
member matches the cube, equivalently when the canonical member matches one of the (at most 1440) images of the cube. No
image of a cube is ever given to the SAT solver; this bookkeeping is redone by `covercheck.c` (own code for the group
images, driven by `final_count.py`, which keeps only cubes that lie in a certified batch).

**Engine devices that play no role in soundness.** (i) The engine adds to every clause of label m a selector literal ¬a_m
and assumes all a_m; the UNSAT core then names the labels used, and the cube is first shrunk in a small solver holding the
clauses of these labels only, then in the full solver. Certificates never contain selectors: the verifier rebuilds
F_univ and the cut clauses itself and refutes the final cubes. (ii) Images of cuts are added lazily (only images that are
violated by a model); each image that entered the solver is listed in the certificate and re-derived from integers.
(iii) The LP objective prefers cuts whose guards lie on cells already used in the current kill (`boost`).

**Class (b) and the census (Proved + computed).** Class (b) = supports that contain the six diagonal cells, have total
support and are not sc. Write E for the off-diagonal part, read as arcs a → b on the six colours.
- With the full diagonal, S has total support iff every arc of E lies on a directed cycle (complete the cycle by fixed
  points to a permutation inside S; conversely a permutation through (a,b) has a cycle through a → b), iff no arc joins
  two different strong components.
- S ⊇ diagonal is sc iff it lies in a block mask B×B ∪ Bᶜ×Bᶜ, iff no arc joins B and Bᶜ.
- S is forcing iff it contains a permutation of cycle type (6) or (3,3), iff E has a Hamiltonian cycle or two disjoint
  directed triangles.
`census.c` scans all 2³⁰ arc sets, keeps the minimum of each Γ-orbit, and counts the orbits a second time by Burnside's
lemma (fixed arc sets of each of the 1440 group elements). Both counts agree in every category (REPORT §1).
The total support of the pair matrix of two balanced words always holds (D/λ is doubly stochastic; Birkhoff), so every
non-sc pair with all six diagonal cells has a support in the list.

## 5. What the verifier does (`cqverify.py`; pure Python, no numpy, no import from the engine)

Input: base cuts (integers), a list of clause descriptors (k, π, sw), cubes, and optionally the clauses the engine used.
1. For every descriptor it applies (π, sw) to the multipliers of base cut k and checks the image as an ordinary cut: signs
   (ζ, z, ωu, ωv ≥ 0), c_λ ≥ 0, (Z > 0 or c_λ > 0); it recomputes g_0 on the 36 cells and g_m on the 216 types of every node
   and writes the clause of §2 from these numbers. If the engine's clause is supplied it must be the same set of literals
   (this catches an engine clause with a missing guard); the verifier's own clause is the one written to the CNF.
2. It rebuilds F_univ from the definitions (§3, items 1–4).
3. It writes the batch CNF, runs CaDiCaL with a DRAT proof and drat-trim, and records md5, header, the number of clauses
   in the file, both verdicts.

## 6. Standard for "Certified"

A cube is **Certified** if it belongs to a batch for which: step 1 passed for every clause descriptor, the header equals
the clause count of the file, CaDiCaL printed `s UNSATISFIABLE` and drat-trim printed `s VERIFIED`. Records:
`results_cert.jsonl`. A class of supports is Certified-killed if a member matches a Certified cube (§4).

## 7. What a FEASIBLE or UNKNOWN answer means

FEASIBLE: for one Boolean model of F_univ ∧ 𝒞 ∧ [s = S] the joint LP (all existing nodes, D shared, D > 0 on S, every
requirement positive, agreement inequality for every true guard) has a solution. It says that the depth-1 design (one word
per coverage cell, rule of record on (u,w), (v,w) only, RF on triples (u,v,w) only) cannot refute S. It is a statement
about a relaxation and it is not certified; where stated it is backed by explicit words (`realise_c.py`, checked by brute
force). UNKNOWN: time cap, or no exact integer certificate was found for an infeasible LP (the engine never adds a clause
without one).

## 8. Known limits of this document

- Depth 1 only: no word is chosen relative to another coverage word, there are no join nodes, and RF is used only on the
  triples (u, v, w_m). The deeper designs of DPROOF §6.4 are run with the engine of lane L-QD on single supports.
- The cover bookkeeping relies on the census list being complete (two counts agree; the non-forcing part equals lane
  L-QH's list after canonicalisation).
- Hypothesis (i) of §0 is used for the 300 pairs (u, w_m), (v, w_m) only.

---

## 9. Round 2: the universal depth-2 instance, design RG (row groups with join nodes)

Appended on 28 Nov 2026. Sections 0–8 above are unchanged; the file consisting of sections 0–8 alone has md5
a20980bc6f64f6c9c4944df174e39182 (copy: `old/CPROOF_round1_a20980bc.md`). Engine `cq2.py`, verifier `cqverify.py`
(the part that is active when a certificate says `design = "RG"`), unrefereed. This section universalises the design RG
of DPROOF §6.4 in the same way as §1–§3 universalise design L1. The statement proved by a certified cube is the one of
§0, word for word.

### 9.1 Configuration

Labels, words w_m, measures μ_m and facts F1–F5 are as in §1, with one change in the choice of the words:

**Lemma 9.1 (existence).** Let Π be covering and u, v ∈ Π. Words w_m can be chosen for all existing labels such that,
in addition to Lemma 1.1: for every colour a with D_uv(a,a) > 0 there is ONE row x_a with u(x_a) = v(x_a) = a and
w_(a,a,c)(x_a) = c for all five colours c ≠ a.
*Proof.* Fix a row x_a of type (a,a) and take, by covering, for each c ≠ a a word of Π with colour c at x_a. Labels with
a ≠ b are chosen as in Lemma 1.1. ∎

**Join nodes.** There are 60 joins j = (a; c1, c2), a, c1, c2 distinct colours, c1 < c2. The join j has the words
u, v, w1 := w_(a,a,c1), w2 := w_(a,a,c2); its **base cell** is (a,a); it **exists** iff D_uv(a,a) > 0 (then both labels
exist). For an existing join put ν_j(x,y,z1,z2) = #{rows r : u(r) = x, v(r) = y, w1(r) = z1, w2(r) = z2} (1296 4-types).

**Facts for an existing join j = (a; c1, c2).**
- J1 (marginals). Σ_{z2} ν_j(x,y,z1,z2) = μ_(a,a,c1)(x,y,z1) and Σ_{z1} ν_j(x,y,z1,z2) = μ_(a,a,c2)(x,y,z2) for all types.
- J2 (requirement). ν_j(a,a,c1,c2) ≥ 1 (the row x_a of Lemma 9.1).
- J3 (rule of record). sc(w1, w2) or Σ_τ ν_j(τ)([z1 = z2] − [x = y]) = agr(w1,w2) − agr(u,v) ≥ 0. (Hypothesis (i) of §0 for the
  pair (w1, w2); the two words differ at x_a, so they are distinct.)
- J4 (RF). For every ordering (d1..d6) of the colours: not all of (d1,d6) ∈ supp D_{u,w2}, (d2,d3) ∈ supp D_{u,w1},
  (d4,d5) ∈ supp D_{w1,w2}; and the same with v in place of u.

### 9.2 The cut rule with join nodes

A cut now consists of the integers of §2 (β, γ, ζ ≥ 0, a set X of labels with α_m, y_m, z_m ≥ 0, ωu_m ≥ 0, ωv_m ≥ 0; X may
be empty if Y is not) and, for a set Y of joins, for each j ∈ Y with labels m1(j) = (a,a,c1), m2(j) = (a,a,c2):
a1_j(τ) and a2_j(τ) for the 216 label types τ (any sign), z_j ≥ 0, w_j ≥ 0. Let L be X together with the labels of the
joins of Y. Define, with τ = (x,y,z) and τ4 = (x,y,z1,z2):

    g_j(τ4)  = a1_j(x,y,z1) + a2_j(x,y,z2) + z_j·[τ4 = (a,a,c1,c2)] + w_j·([z1 = z2] − [x = y])                  (j ∈ Y)
    g_m(τ)   = [m ∈ X]·( α_m(x,y) + y_m(z) + z_m·[τ = m] + ωu_m([x = z] − [x = y]) + ωv_m([y = z] − [x = y]) )
               − Σ_{j ∈ Y, m1(j) = m} a1_j(τ) − Σ_{j ∈ Y, m2(j) = m} a2_j(τ)                                      (m ∈ L)
    g_0(s)   = β_x + γ_y + ζ_s − Σ_{m ∈ X} α_m(s)
    c_λ      = Σβ + Σγ + Σ_{m ∈ X} Σ_z y_m(z)            Z = Σ_s ζ_s + Σ_{m ∈ X} z_m + Σ_{j ∈ Y} z_j

**Side conditions:** c_λ ≥ 0 and (Z > 0 or c_λ > 0).

> **Cut rule (RG).** Suppose every label of L and every join of Y exists (words chosen as in Lemma 9.1), D_uv(s) > 0
> where ζ_s > 0, and the agreement inequalities hold for every ω > 0 and every w_j > 0. Then some cell s has g_0(s) > 0 and
> D_uv(s) > 0, or some m ∈ L and τ have g_m(τ) > 0 and μ_m(τ) > 0, or some j ∈ Y and τ4 have g_j(τ4) > 0 and ν_j(τ4) > 0.

*Proof.* Σ := Σ_s D(s) g_0(s) + Σ_{m ∈ L} Σ_τ μ_m(τ) g_m(τ) + Σ_{j ∈ Y} Σ_τ4 ν_j(τ4) g_j(τ4). By J1,
Σ_τ4 ν_j(τ4) a1_j(x,y,z1) = Σ_τ a1_j(τ) μ_{m1(j)}(τ), which cancels against the term −a1_j(τ) in g_{m1(j)}; the same for a2_j.
The α-terms cancel as in §2. z_j ν_j(a,a,c1,c2) ≥ z_j by J2; w_j(agr(w1,w2) − agr(u,v)) ≥ 0 by hypothesis. The remaining terms
are those of §2. Hence Σ ≥ λ c_λ + Z > 0, and all weights D, μ, ν are ≥ 0. ∎

**Clause.** ⋁_{g_j(τ4) > 0} B_j(τ4) ∨ ⋁_{m ∈ L, g_m(τ) > 0} A_m(τ) ∨ ⋁_{g_0(s) > 0} s(s) ∨ ⋁_{ζ_s > 0} ¬s(s) ∨ ⋁_{m ∈ X} ¬s(base cell of m)
∨ ⋁_{j ∈ Y} ¬s(a_j, a_j) ∨ ⋁ ¬Gu_m ∨ ⋁ ¬Gv_m ∨ ⋁_{w_j > 0} ¬G12_j. A label of L that is not in X has the base cell of its join.
As in §2 the clause depends on the integers only. The image of a cut under (π, sw) relabels the joins
((a; c1, c2) ↦ (πa; πc1, πc2), the two words exchanged, i.e. a1 ↔ a2, if πc1 > πc2) and is verified as an ordinary cut.

### 9.3 The CNF F_univ^RG = F_univ ∧ (clauses of the 60 joins)

Variables of a join j, base_j = 49,537 + 1,353·(index of j in the lexicographic list): Q12_j(z1,z2) = base_j + 6z1 + z2
[(z1,z2) ∈ supp D_{w1,w2}]; G12_j = base_j + 36 [agr(w1,w2) ≥ agr(u,v)]; sel12_j,k = base_j + 37 + k [supp D_{w1,w2} inside
mask k]; B_j(x,y,z1,z2) = base_j + 57 + 216x + 36y + 6z1 + z2 [ν_j > 0]. 130,716 variables in all.

Clauses of a join j = (a; c1, c2), w1 = (a,a,c1), w2 = (a,a,c2) (6,122 per join, 367,320 in all; with F_univ 680,970):
1. RF (2 × 720): ¬P_{w2}(d1,d6) ∨ ¬P_{w1}(d2,d3) ∨ ¬Q12_j(d4,d5), and the same with R.
2. Rule of record (361): G12_j ∨ ⋁_k sel12_j,k ∨ ¬s(a,a); sel12_j,k → ¬Q12_j(z1,z2) outside mask k.
3. Presence (3 × 1296): B_j(x,y,z1,z2) → A_{w1}(x,y,z1), → A_{w2}(x,y,z2), → Q12_j(z1,z2).
4. Requirement (1): B_j(a,a,c1,c2) ∨ ¬s(a,a).
5. Marginals (2 × 216): ¬A_{w1}(x,y,z) ∨ ¬s(a,a) ∨ ⋁_{z2} B_j(x,y,z,z2); ¬A_{w2}(x,y,z) ∨ ¬s(a,a) ∨ ⋁_{z1} B_j(x,y,z1,z).

**Truth assignment.** As in §3, with the words of Lemma 9.1; for an existing join the variables take the truth values
in brackets; for a non-existing join all its variables are false.

**Lemma 9.2.** The assignment satisfies F_univ^RG and every cut clause of §9.2.
*Proof.* F_univ: Lemma 3.1 (the special choice of the diagonal words is a choice allowed by Lemma 1.1). Join clauses, j
existing: 1 is J4; 2 is J3; 3 holds because ν_j(τ4) > 0 gives both projections by J1 and the pair projection; 4 is J2;
5 is J1 (a positive marginal has a positive summand). For a non-existing join: 1 and 3 have a false Q12 or B on the
negative side; 2, 4, 5 contain ¬s(a,a), which is true. Cut clauses: if a label of X or a join of Y does not exist, or a
ζ-cell is absent, or a needed guard is false, a negative literal is true; otherwise the cut rule (RG) gives a true
positive literal. ∎

**Theorem 9.3.** If F_univ^RG ∧ 𝒞 ∧ (cube literals) is unsatisfiable, where every clause of 𝒞 is derived from integers
satisfying the side conditions of §2 or §9.2, the statement of §0 holds for the cube. (Proof as for Theorem 3.2, with
Lemma 9.2.) What is used of Π beyond §8: the five words of a diagonal row group are chosen at one row; RF on the triples
(u, w1, w2), (v, w1, w2); hypothesis (i) for the pairs (w1, w2) of one row group. Words of different row groups are never
compared.

### 9.4 What the verifier does for design RG (changes to `cqverify.py` in round 2)

- New: numbering of the join variables, `join_cnf()` (clauses 1–5 above, written from the definitions), the join part of
  `cut_clause` (g_j on the 1296 types, subtraction of a1, a2 on the two labels, literal ¬s(a,a), literal ¬G12 if w > 0,
  labels of L outside X), the join part of `image` (relabelling, a1 ↔ a2 when the colours change order), and in `main`:
  the join clauses and 130,716 variables are used iff the certificate says `design = "RG"`; a cut with join multipliers
  in a certificate without that flag is refused.
- Unchanged: everything a depth-1 certificate goes through. Regression: the batch `unk cubes 0..5` regenerates the CNF
  with the md5 recorded in round 1 (e883847112a1ba9db18cadca00ed5faa). The round-1 verifier is kept as
  `old/cqverify_round1.py` (md5 25c5af52a5da63ec15bfb0db67407be5).
- The join clauses produced by the verifier and by the engine were compared as sets (367,320 clauses, equal).

### 9.5 Remarks

- A depth-2 cube is a statement about every support matching it, exactly as in §3: no clause depends on the support the
  engine was working on.
- FEASIBLE at depth 2 means: for one Boolean model the joint LP over all existing labels and all existing joins has a
  solution. It is an engine verdict about the relaxation RG.

## 10. Round 2: the universal depth-2 instance, design RGL (design RG plus conditional words, "L2g")

Appended on 28 Nov 2026 after §9. Sections 0–9 above are unchanged; the file consisting of sections 0–9 alone has md5
1879551ca74584e30d331e3748d2661f (copy: `old/CPROOF_round2_sections0-9_1879551c.md`). Engine `cq3.py`, verifier
`cqverify.py` (the part that is active when a certificate says `design = "RGL"`), unrefereed. This section universalises
the design L2g of DPROOF §6.4 and adds it to the design RG of §9. The statement proved by a certified cube is the one
of §0, word for word.

### 10.1 Configuration

Labels, words w_m, joins and their measures are as in §9 (words chosen as in Lemma 9.1).

**Conditional words.** A key is k = (a, c; g; c3) with a ≠ c, g ∉ {a, c}, c3 ∉ {g, a, c} (360 keys). Put p := w_(a,a,c)
(a word of a diagonal label). The key k is **triggered** iff the label (a,a,c) exists (D_uv(a,a) > 0) and μ_p(g,g,g) > 0,
i.e. some row r has u(r) = v(r) = p(r) = g.

**Lemma 10.1 (existence).** Let Π be covering and u, v ∈ Π, the words w_m chosen as in Lemma 9.1. For every triggered key
k = (a, c; g; c3) there is a word q_k ∈ Π and a row r with u(r) = v(r) = p(r) = g and q_k(r) = c3.
*Proof.* Take a row r of (u,v,p)-type (g,g,g); by covering some word of Π has colour c3 at r. ∎

q_k differs from u, v and p (it has colour c3 ≠ g at r, where the other three have colour g).

**Nodes of a triggered key k.**
- The **conditional label node** (u, v, q_k), with the row-type measure μ_k on the 216 types (x,y,z), z the colour of q_k.
  It has the facts F1–F5 of §1 with requirement type (g,g,c3): marginal on (x,y) equal to D_uv; every colour of q_k has
  mass λ (balance); μ_k(g,g,c3) ≥ 1; sc(u,q_k) or agr(u,q_k) ≥ agr(u,v), and the same for v (hypothesis (i) of §0, the words
  being distinct); RF on the triple (u, v, q_k).
- The **conditional join node** (u, v, p, q_k), with the measure ν_k on the 1296 types (x,y,z1,z2), z1 the colour of p,
  z2 the colour of q_k. Facts, in the numbering of §9.1 with w1 := p, w2 := q_k: J1 (the marginals of ν_k are μ_(a,a,c) and
  μ_k), J2 (ν_k(g,g,g,c3) ≥ 1, the row r), J3 (sc(p,q_k) or agr(p,q_k) ≥ agr(u,v)), J4 (RF on (u,p,q_k) and on (v,p,q_k)).

A key that is not triggered has no word and no nodes.

### 10.2 The cut rule

The cut rule (RG) of §9.2 is used verbatim with two enlargements of the index sets:
- X (labels with multipliers α, y, z, ωu, ωv) may contain conditional label nodes; for such a node the requirement
  type in g_m is (g,g,c3);
- Y (joins with multipliers a1, a2, z, w) may contain conditional join nodes; for such a node m1 = (a,a,c) (the label
  of p), m2 = the conditional label node of the same key, and the requirement type in g_j is (g,g,g,c3).
L is X together with the two labels of every join of Y, as before.

> **Cut rule (RGL).** Suppose every node of L and Y exists (for a conditional node: its key is triggered), D_uv(s) > 0
> where ζ_s > 0, and the agreement inequalities hold for every ω > 0 and every w_j > 0. Then the conclusion of the cut rule
> (RG) holds.

*Proof.* The proof of §9.2 uses of a label node only F1–F5 and of a join node only J1–J3; these hold for the conditional
nodes by §10.1. ∎

**Clause.** As in §9.2, where the existence literal of a conditional node (label or join) of key (a, c; g; c3) is the
pair ¬s(a,a) ∨ ¬A_(a,a,c)(g,g,g). (If the same variable A_(a,a,c)(g,g,g) also occurs positively the clause is a tautology,
which is harmless; the engine does not produce such cuts.) The image of a cut under (π, sw) sends the key (a, c; g; c3)
to (πa, πc; πg; πc3); the two words of a conditional join are never exchanged.

### 10.3 The CNF F_univ^RGL = F_univ^RG ∧ (clauses of the 360 conditional words)

Numbering: the keys in lexicographic order of (a, c, g, c3), index i = 0..359. The conditional label node has the
variable layout of a label (§3) at base 130,717 + 330·i; the conditional join node has the layout of a join (§9.3) at
base 249,517 + 1,353·i. 736,596 variables in all.

Clauses of a key k = (a, c; g; c3), T := ¬s(a,a) ∨ ¬A_(a,a,c)(g,g,g) (8,213 per key, 2,956,680 in all; with F_univ^RG
3,637,650):
- conditional label node (2,091): the clauses of a label in §3, with the word q_k, requirement type (g,g,c3), and with T
  in place of the literal ¬s(base cell) in the rule of record (2 clauses) and in the requirement (1 clause);
- conditional join node (6,122): the clauses 1–5 of §9.3 with w1 = (a,a,c), w2 = q_k, requirement type (g,g,g,c3), and
  with T in place of ¬s(a,a) in clauses 2, 4, 5.

**Truth assignment.** As in §9.3; for a triggered key the variables of its two nodes take the truth values of the
corresponding supports, guards and measures; for a key that is not triggered all variables of its two nodes are false.
(For an existing label (a,a,c) the variable A_(a,a,c)(g,g,g) is true iff μ_p(g,g,g) > 0; for a non-existing label it is
false. Hence T is false exactly for the triggered keys.)

**Lemma 10.2.** The assignment satisfies F_univ^RGL and every cut clause of §10.2.
*Proof.* F_univ^RG: Lemma 9.2. Clauses of a triggered key: as in Lemma 3.1 and Lemma 9.2, by the facts of §10.1. Clauses
of a key that is not triggered: the RF clauses and the presence clauses have a false variable of the key on the negative
side; all other clauses contain T, which is true. Cut clauses: if a node of the cut does not exist, its existence
literal (¬s of its base cell, or T) is true; if a ζ-cell is absent or a needed guard is false, a negative literal is
true; otherwise the cut rule (RGL) gives a true positive literal. ∎

**Theorem 10.3.** If F_univ^RGL ∧ 𝒞 ∧ (cube literals) is unsatisfiable, where every clause of 𝒞 is derived from integers
satisfying the side conditions of §2 / §9.2, the statement of §0 holds for the cube. (Proof as for Theorem 3.2, with
Lemma 10.2.) What is used of Π beyond §9: covering at one row of (u,v,p)-type (g,g,g) for every triggered key; RF on the
triples (u,v,q), (u,p,q), (v,p,q); hypothesis (i) for the pairs (u,q), (v,q), (p,q). Conditional words of different keys
are never compared, and a conditional word is not compared with a level-1 word other than its own p.

### 10.4 What the verifier does for design RGL (second change to `cqverify.py` in round 2)

- New: the key list and numbering (`CLIST`, `CNUM`, `NVARS3`; `v_base` and `vj_base` accept a key), `label_info` and
  `join_info` (requirement type and existence literals of a node), `cond_cnf()` (the 8,213 clauses of every key, written
  from the definitions), and in `main`: these clauses and 736,596 variables are used iff the certificate says
  `design = "RGL"`; a cut that names a conditional node in a certificate without that flag is refused.
- Changed: `cut_clause` and `image` read the requirement type and the existence literals of a node from `label_info` /
  `join_info` instead of from the label triple; for the labels and joins of §3 and §9 these are the same literals as
  before.
- Regression: the batches `unk cubes 0..5` (depth 1) and `rgtest cubes 0..8` (design RG) regenerate CNFs with the md5 of
  record (`regress.py`; e883847112a1ba9db18cadca00ed5faa and 05296f4e38ab21dfe50340c5c4e09af0). The verifier of §9 is
  kept as `old/cqverify_round2_rg.py` (md5 5bd28be88e02136b2a87b24334bbdec8).

### 10.5 Remarks

- Size: 3,637,650 base clauses and 736,596 variables, against 680,970 and 130,716 for design RG and 313,650 and 49,536
  for depth 1.
- Supports restricted to a family (for instance "all off-diagonal cells in two rows and two columns") need no separate
  instance: a cube is a partial assignment of the 36 support variables, and the negative literals of the cells outside
  the family are satisfied by every support of the family.
- FEASIBLE under design RGL means: for one Boolean model (including one choice of which keys are triggered) the joint LP
  over all existing nodes has a solution. It is an engine verdict about the relaxation RGL.

### 10.6 Checks made on the first certificate of design RGL (28 Nov 2026)

- Batch `rgl cubes 0..0` (class 4073, shape {6}, two hubs, FEASIBLE at depth 1 and not killed by design RG within the cap):
  22,406 base cuts, 27,739 cut images re-derived from the integers, every derived clause equal as a set to the clause the
  engine used (`expect`); CNF `p cnf 736597 3665423`, md5 2882c5c820da1fb4eec5ef4a8a0f952a; CaDiCaL UNSATISFIABLE,
  drat-trim VERIFIED. Of the 794 cuts that use a conditional node and more than a single label, 755 use the requirement
  of a conditional node (z > 0).
- Word-level test (`cutval.py`, random balanced words, conditional words built for every triggered key): 1,664,340 clause
  evaluations on 60 configurations with 14,166 conditional words, 0 false. With the trigger literals removed 117,791
  evaluations are false, so the trigger literal is needed. The control in which the conditional word avoids its colour
  on all rows with u = v = g gave 0 false clauses: on random words the positive literals of these clauses are true
  anyway, so this control is NOT sensitive to the requirement; the requirement rests on Lemma 10.1 alone.
- Data-level negative controls (`negctl2.py`), all rejected by the verifier: existence literal of a join deleted, guard
  ¬G12 deleted, a1 raised on one type, a1 and a2 exchanged, negative w, design flag removed, trigger literal ¬A_p(g,g,g)
  deleted, a conditional node renamed to another key.

### 10.7 Other key sets: designs S and SP (added after a message of the lead, 28 Nov 2026)

Nothing in §10.1–§10.3 uses g ∉ {a, c} or c3 ∉ {a, c}. Lemma 10.1 needs a row r with u(r) = v(r) = p(r) = g (the trigger)
and c3 ≠ g (so that q differs from u, v and p at r); the facts of the two nodes and Lemma 10.2 follow as written. Hence
for every set K of keys (a, c; g; c3) with a ≠ c, g ≠ a, c3 ≠ g the CNF F_univ^RG ∧ (clauses of the keys of K) is sound in
the sense of Theorem 10.3. K must be closed under colour permutations for the images of cuts to stay inside the instance.
The verifier knows three key sets, chosen by the design flag of the certificate (keys in lexicographic order, index i;
conditional label node at base 130,717 + 330·i, conditional join node at base 130,717 + 330·|K| + 1,353·i):
- `RGL`: g ∉ {a, c}, c3 ∉ {g, a, c} (360 keys; §10.3 unchanged, regression md5 2882c5c820da1fb4eec5ef4a8a0f952a reproduced);
- `S`: g = c (150 keys): under every first word p = w_(a,a,c), "if p has its own colour c on a row with u = v = c, some
  word has colour c3 on one such row", for the five colours c3 ≠ c. This is the 7-node tree of lane L-QR
  (`LQR/certs/b1055_*`: first word, five conditional words with trigger type (c,c,c)) for all 30 first words at once
  and with the support free. 383,166 variables, 1,912,920 base clauses;
- `SP`: g = c or g ∉ {a, c}, every c3 ≠ g (750 keys; contains RGL, S and the 4-node tree T° of lane L-QT).
The join clauses of §9 stay in the CNF for all three. The engine run "design S" (`KEYS=S JOINS=0`) never uses a row-group
join in a cut, so its cuts use labels, conditional label nodes and conditional join nodes only.

### 10.8 Certificates of record of round 2 (28 Nov 2026)

| batch | design | cubes | base cuts / cut images re-derived | CNF header | md5 of the CNF | CaDiCaL | drat-trim |
|---|---|---|---|---|---|---|---|
| rgtest 0..8 | RG | 9 | 6,919 / 21,063 | p cnf 130725 702273 | 05296f4e38ab21dfe50340c5c4e09af0 | UNSAT | VERIFIED |
| rg 0..92 | RG | 93 | 9,345 / 53,713 | p cnf 130809 736751 | f2e6b951a1ad21b351371e85c8a5483e | UNSAT | VERIFIED |
| rgl 0..0 | RGL | 1 | 22,406 / 27,739 | p cnf 736597 3665423 | 2882c5c820da1fb4eec5ef4a8a0f952a | UNSAT | VERIFIED |
| rgl 0..6 | RGL | 7 | 24,538 / 39,423 | p cnf 736603 3677287 | 5d1902186234eac8b56aa44aea3fe1d3 | UNSAT | VERIFIED |
| s6 0..59 | S | 60 | 13,548 / 28,492 | p cnf 383226 1942954 | e70e216f1efdca2fd5276960b603ccfc | UNSAT | VERIFIED |
| s6 60..89 | S | 30 | 14,093 / 40,356 | p cnf 383196 1953996 | c9056857e86bc361b1310bc84679c2ad | UNSAT | VERIFIED |

In every batch the header equals the clause count of the file, and every clause derived by the verifier equals the
clause the engine used. The batch `rg 0..92` contains cuts produced by `cq2.py` and by `cq3.py` (run with the conditional
words switched off); both are re-derived in the same way.
Checks on the RG batch: all 53,713 cut clauses and all 680,970 base clauses are true on the 11 word files
`words/c_*_RG*_N*.json` (explicit words for 10 supports that satisfy everything design RG uses; `cutval.py --rgwords`), and
the CNF with the cube replaced by one of these supports is satisfiable (`negctl2.py`, control P).
Checks on the S batch `s6 0..59`: `negctl2.py` all controls rejected; `cutval.py` 1,139,680 clause evaluations on 40
random configurations, 0 false; 50,664 false without the trigger literals.
| s7 60..91 | S | 32 | 14,878 / 54,362 | p cnf 383198 1968040 | a21f1ba18062cab238dcf323410d520f | UNSAT | VERIFIED |

(Run `s7` is run `s6` continued with the engine of the note below; its cubes 60..89 are the cubes 60..89 of `s6`.)

**Engine defect found and fixed on 28 Nov 2026 (FEASIBLE verdicts only).** Until 11:20 UTC the feasibility LP of `cq3.py`
allowed mass on a trigger type (g,g,g) of a first word p whose Boolean A_p(g,g,g) was false in the model, i.e. rows with
u = v = p = g without the conditional words of that trigger. Cut clauses were not affected (each is re-derived and the
kills are DRAT-checked), but FEASIBLE verdicts of the designs with conditional words could be false: two classes with a
FEASIBLE verdict under design S were inside certified S cubes. The LP now forces such a type to mass 0. All 13 FEASIBLE
verdicts under S were rerun: 2 KILLED (the two classes above), 6 FEASIBLE, 5 UNKNOWN at 200 CPU-s. Design RGL had produced
no FEASIBLE verdict; designs L1 and RG have no triggers.
