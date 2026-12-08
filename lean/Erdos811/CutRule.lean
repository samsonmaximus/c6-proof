/-
The cut rule (paper `paper/rainbow_c6.tex`, Lemma 5.2 "cut rule"; `prover/lanes/LQD/DPROOF.md` §2),
in an abstract finite form.

## The abstract setting

* `N` : a finite set of *nodes*, with a distinguished `root`.
* `T` : one finite set of *types*, common to all nodes.  (In the application a node `n` is a set
  `W_n` of words and its types are the elements of `[6]^{W_n}`; one takes for `T` a set that
  contains all of them, e.g. partial assignments `W → Option (Fin 6)` or a sigma type, and lets
  `μ n` vanish outside the types of `n`.  A common `T` avoids dependent types in the sums.)
* `μ n τ ≥ 0` : the mass of the type `τ` at the node `n`; `lam > 0` : the mass of a colour class.
* `E` : the *parent links*.  A link `e` has a child node, a parent node and a restriction map
  `res e : T → T`.  A coverage node has one link, a join node one link for each parent.
  **(F1)** `∑_{τ : res e τ = σ} μ (child e) τ = μ (parent e) σ`.
* `B` : the *balance functionals*.  `b : B` names a node `bnode b` and a map `bcol b : T → C`
  ("the colour of the word `w` in the type `τ`").  **(F2)** `∑_{τ : bcol b τ = c} μ (bnode b) τ = lam`.
  The root words `u, v` give the multipliers `β, γ` of the paper, the new word of a node gives `y`.
* **(F3)** requirements: a multiplier `z n τ ≥ 0` may be positive only where `μ n τ > 0` is known
  (cells of `S` at the root: `ζ`; the requirement type of a node: `z_n`).
* `I` : *linear rows*.  Row `i` is `∑_{n,τ} a i n τ * μ n τ ≥ κ i * lam`, with a multiplier
  `η i ≥ 0`, and it is only used when it holds or `η i = 0`.  This one family covers
  - the agreement inequalities (rule of record, F4): `a i n τ = [τ_i = τ_j] - [τ_u = τ_v]` on one
    node, `κ = 0`, multiplier `ω_{n,ij}` (see `agrRow`);
  - the hypotheses on the table: `a i root = coef_h`, `κ = κ_h`, multiplier `η_h`;
  - mixed rows (§5.4 of the paper): `a i n = a`, `a i root = -b`, `κ = 0`, multiplier `θ`;
  - guarded order facts (`ghyps`): as hypotheses with `κ = 0`.

A *cut* is a choice of multipliers `α e σ` (free sign), `y b c` (free sign), `z n τ ≥ 0`,
`η i ≥ 0`.  The function `g` is defined from them as in the paper; the side conditions are
`c_lam ≥ 0`, (`Z > 0` or `c_lam > 0`) and `g root τ ≤ 0` wherever `μ root τ > 0`.

**Conclusion** (`cut_rule`): there are a node `n ≠ root` and a type `τ` with `g n τ > 0` and
`μ n τ > 0`.

Existence of nodes.  The facts (F1), (F2) are only assumed where the corresponding multiplier is
nonzero, (F3) where `z > 0`, a row where `η > 0`.  So the lemma applies as soon as "the nodes of
`X` and their ancestors exist" in the sense of the paper: put `μ n = 0` for all other nodes.

## What is not covered here

* The construction of the configuration from a `d`-covering family (paper Lemma 5.1) and the
  derivation of (F1)–(F3) from words on a probability space.
* The passage from the conclusion to a clause, and the other clause families of the encoding.
* The certificate file format and the integer arithmetic of the verifier (here multipliers are
  real numbers; integers and rationals embed).
* Images of cuts under automorphisms (each image is an ordinary cut, so nothing is needed).
-/
import Mathlib

open Finset

namespace Erdos811

variable {N E T B C I : Type*}
  [Fintype N] [Fintype E] [Fintype T] [Fintype B] [Fintype C] [Fintype I]
  [DecidableEq N] [DecidableEq T] [DecidableEq C]

/-- The data of a coupled system of type measures (see the file header). -/
structure CutSystem (N E T B C I : Type*) where
  /-- the root node -/
  root : N
  /-- mass of a type at a node -/
  μ : N → T → ℝ
  /-- mass of a colour class (`λ`) -/
  lam : ℝ
  /-- child node of a parent link -/
  child : E → N
  /-- parent node of a parent link -/
  parent : E → N
  /-- restriction of a type of the child to the parent -/
  res : E → T → T
  /-- node of a balance functional -/
  bnode : B → N
  /-- colour read off a type by a balance functional -/
  bcol : B → T → C
  /-- coefficients of the linear rows -/
  a : I → N → T → ℝ
  /-- right-hand sides of the linear rows, in units of `lam` -/
  κ : I → ℝ

/-- The multipliers of a cut. -/
structure Cut (N E T B C I : Type*) where
  /-- multipliers of the marginal relations (F1); free sign -/
  α : E → T → ℝ
  /-- multipliers of the balance relations (F2); free sign -/
  y : B → C → ℝ
  /-- multipliers of the positivity requirements (F3) -/
  z : N → T → ℝ
  /-- multipliers of the linear rows -/
  η : I → ℝ

namespace CutSystem

variable (S : CutSystem N E T B C I) (c : Cut N E T B C I)

/-- The function `g_n(τ)` of the cut rule. -/
def g (n : N) (τ : T) : ℝ :=
  (∑ e, if S.child e = n then c.α e (S.res e τ) else 0)
    - (∑ e, if S.parent e = n then c.α e τ else 0)
    + (∑ b, if S.bnode b = n then c.y b (S.bcol b τ) else 0)
    + c.z n τ
    + ∑ i, c.η i * S.a i n τ

/-- The constant `c_λ` of the cut rule. -/
def cLam : ℝ := (∑ b, ∑ k, c.y b k) + ∑ i, c.η i * S.κ i

/-- The constant `Z` of the cut rule. -/
def Z (c : Cut N E T B C I) : ℝ := ∑ n, ∑ τ, c.z n τ

/-- (F1) for the link `e` and the parent type `σ`. -/
def Marginal (e : E) (σ : T) : Prop :=
  (∑ τ with S.res e τ = σ, S.μ (S.child e) τ) = S.μ (S.parent e) σ

/-- (F2) for the balance functional `b` and the colour `k`. -/
def Balance (b : B) (k : C) : Prop :=
  (∑ τ with S.bcol b τ = k, S.μ (S.bnode b) τ) = S.lam

/-- The linear row `i` holds. -/
def RowHolds (i : I) : Prop :=
  S.κ i * S.lam ≤ ∑ n, ∑ τ, S.a i n τ * S.μ n τ

omit [Fintype N] [Fintype E] [Fintype B] [Fintype C] [Fintype I] [DecidableEq N] [DecidableEq C] in
/-- Presence passes to parents: if (F1) holds for `e` then a type of positive mass at the child
restricts to a type of positive mass at the parent.  (Clause family (3) of the encoding.) -/
theorem pos_parent_of_pos_child (hμ : ∀ n τ, 0 ≤ S.μ n τ) (e : E) (τ : T)
    (hF1 : S.Marginal e (S.res e τ)) (hτ : 0 < S.μ (S.child e) τ) :
    0 < S.μ (S.parent e) (S.res e τ) := by
  rw [← hF1]
  refine lt_of_lt_of_le hτ ?_
  exact Finset.single_le_sum (f := fun τ' => S.μ (S.child e) τ') (fun τ' _ => hμ _ τ')
    (by simp)

omit [Fintype T] [DecidableEq T] in
private theorem sum_ite_node (F : N → ℝ) (G : E → ℝ) (node : E → N) :
    ∑ n, F n * (∑ e, if node e = n then G e else 0) = ∑ e, F (node e) * G e := by
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_ite_eq]
  simp

omit [Fintype N] [Fintype E] [Fintype B] [Fintype C] [Fintype I] [DecidableEq N] [DecidableEq C]
  [DecidableEq T] in
private theorem sum_mul_comp {T' : Type*} [Fintype T'] [DecidableEq T'] (f : T → ℝ) (h : T' → ℝ)
    (r : T → T') :
    ∑ τ, f τ * h (r τ) = ∑ σ, h σ * ∑ τ with r τ = σ, f τ := by
  rw [← Finset.sum_fiberwise (s := univ) (g := r)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  rw [(Finset.mem_filter.mp hτ).2]
  ring

/-- The weighted sum `∑_{n,τ} μ_n(τ) g_n(τ)` computed term by term (the identity behind the cut
rule): the `α`-terms cancel by (F1) and the `y`-terms give `lam * ∑ y` by (F2). -/
theorem sum_mul_g
    (hF1 : ∀ e σ, c.α e σ ≠ 0 → S.Marginal e σ)
    (hF2 : ∀ b k, c.y b k ≠ 0 → S.Balance b k) :
    ∑ n, ∑ τ, S.μ n τ * S.g c n τ =
      S.lam * (∑ b, ∑ k, c.y b k) + (∑ n, ∑ τ, S.μ n τ * c.z n τ)
        + ∑ i, c.η i * ∑ n, ∑ τ, S.a i n τ * S.μ n τ := by
  -- the α-terms at the child
  have hA1 : ∑ n, ∑ τ, S.μ n τ * (∑ e, if S.child e = n then c.α e (S.res e τ) else 0)
      = ∑ e, ∑ σ, c.α e σ * S.μ (S.parent e) σ := by
    have : ∀ τ, ∑ n, S.μ n τ * (∑ e, if S.child e = n then c.α e (S.res e τ) else 0)
        = ∑ e, S.μ (S.child e) τ * c.α e (S.res e τ) := fun τ =>
      sum_ite_node (fun n => S.μ n τ) (fun e => c.α e (S.res e τ)) S.child
    rw [Finset.sum_comm]
    simp_rw [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [sum_mul_comp (fun τ => S.μ (S.child e) τ) (c.α e) (S.res e)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases h0 : c.α e σ = 0
    · simp [h0]
    · rw [← hF1 e σ h0]
  -- the α-terms at the parent
  have hA2 : ∑ n, ∑ τ, S.μ n τ * (∑ e, if S.parent e = n then c.α e τ else 0)
      = ∑ e, ∑ σ, c.α e σ * S.μ (S.parent e) σ := by
    have : ∀ τ, ∑ n, S.μ n τ * (∑ e, if S.parent e = n then c.α e τ else 0)
        = ∑ e, S.μ (S.parent e) τ * c.α e τ := fun τ =>
      sum_ite_node (fun n => S.μ n τ) (fun e => c.α e τ) S.parent
    rw [Finset.sum_comm]
    simp_rw [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun σ _ => mul_comm _ _
  -- the y-terms
  have hY : ∑ n, ∑ τ, S.μ n τ * (∑ b, if S.bnode b = n then c.y b (S.bcol b τ) else 0)
      = S.lam * ∑ b, ∑ k, c.y b k := by
    have : ∀ τ, ∑ n, S.μ n τ * (∑ b, if S.bnode b = n then c.y b (S.bcol b τ) else 0)
        = ∑ b, S.μ (S.bnode b) τ * c.y b (S.bcol b τ) := fun τ =>
      sum_ite_node (fun n => S.μ n τ) (fun b => c.y b (S.bcol b τ)) S.bnode
    rw [Finset.sum_comm]
    simp_rw [this]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [sum_mul_comp (fun τ => S.μ (S.bnode b) τ) (c.y b) (S.bcol b), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h0 : c.y b k = 0
    · simp [h0]
    · have := hF2 b k h0
      unfold Balance at this
      rw [this, mul_comm]
  -- the row terms
  have hR : ∑ n, ∑ τ, S.μ n τ * (∑ i, c.η i * S.a i n τ)
      = ∑ i, c.η i * ∑ n, ∑ τ, S.a i n τ * S.μ n τ := by
    calc ∑ n, ∑ τ, S.μ n τ * (∑ i, c.η i * S.a i n τ)
        = ∑ n, ∑ τ, ∑ i, c.η i * (S.a i n τ * S.μ n τ) := by
          refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun τ _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ n, ∑ i, ∑ τ, c.η i * (S.a i n τ * S.μ n τ) :=
          Finset.sum_congr rfl fun n _ => Finset.sum_comm
      _ = ∑ i, ∑ n, ∑ τ, c.η i * (S.a i n τ * S.μ n τ) := Finset.sum_comm
      _ = ∑ i, c.η i * ∑ n, ∑ τ, S.a i n τ * S.μ n τ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.mul_sum]
  have hsplit : ∑ n, ∑ τ, S.μ n τ * S.g c n τ =
      (∑ n, ∑ τ, S.μ n τ * (∑ e, if S.child e = n then c.α e (S.res e τ) else 0))
      - (∑ n, ∑ τ, S.μ n τ * (∑ e, if S.parent e = n then c.α e τ else 0))
      + (∑ n, ∑ τ, S.μ n τ * (∑ b, if S.bnode b = n then c.y b (S.bcol b τ) else 0))
      + (∑ n, ∑ τ, S.μ n τ * c.z n τ)
      + (∑ n, ∑ τ, S.μ n τ * (∑ i, c.η i * S.a i n τ)) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun τ _ => ?_
    unfold g
    ring
  rw [hsplit, hA1, hA2, hY, hR]
  ring

/-- **The cut rule** (paper Lemma 5.2, DPROOF §2), abstract form.

Assume: masses are nonnegative and `lam > 0`; (F1) and (F2) hold wherever the cut uses them;
`z ≥ 0`, and `z n τ > 0` only at types known to have positive mass (F3); `η ≥ 0` and every row with
`η i > 0` holds; the side conditions `c_lam ≥ 0`, (`Z > 0` or `c_lam > 0`), and `g root ≤ 0` on the
support of `μ root`.

Then some node `n ≠ root` and some type `τ` satisfy `g n τ > 0` and `μ n τ > 0`. -/
theorem cut_rule
    (hμ : ∀ n τ, 0 ≤ S.μ n τ) (hlam : 0 < S.lam)
    (hF1 : ∀ e σ, c.α e σ ≠ 0 → S.Marginal e σ)
    (hF2 : ∀ b k, c.y b k ≠ 0 → S.Balance b k)
    (hz : ∀ n τ, 0 ≤ c.z n τ)
    (hF3 : ∀ n τ, 0 < c.z n τ → 0 < S.μ n τ)
    (hη : ∀ i, 0 ≤ c.η i)
    (hrow : ∀ i, 0 < c.η i → S.RowHolds i)
    (hc : 0 ≤ S.cLam c)
    (hZ : 0 < Z c ∨ 0 < S.cLam c)
    (hroot : ∀ τ, 0 < S.μ S.root τ → S.g c S.root τ ≤ 0) :
    ∃ n, n ≠ S.root ∧ ∃ τ, 0 < S.g c n τ ∧ 0 < S.μ n τ := by
  -- the total is positive
  have hzterm : 0 ≤ ∑ n, ∑ τ, S.μ n τ * c.z n τ :=
    Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun τ _ => mul_nonneg (hμ n τ) (hz n τ)
  have hrows : ∑ i, c.η i * (S.κ i * S.lam) ≤ ∑ i, c.η i * ∑ n, ∑ τ, S.a i n τ * S.μ n τ := by
    refine Finset.sum_le_sum fun i _ => ?_
    rcases (hη i).eq_or_lt with h0 | hpos
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_left (hrow i hpos) (hη i)
  have hlow : S.lam * S.cLam c + (∑ n, ∑ τ, S.μ n τ * c.z n τ)
      ≤ ∑ n, ∑ τ, S.μ n τ * S.g c n τ := by
    rw [S.sum_mul_g c hF1 hF2]
    have : S.lam * S.cLam c = S.lam * (∑ b, ∑ k, c.y b k) + ∑ i, c.η i * (S.κ i * S.lam) := by
      have h' : S.lam * ∑ i, c.η i * S.κ i = ∑ i, c.η i * (S.κ i * S.lam) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      unfold cLam
      rw [mul_add, h']
    rw [this]
    linarith
  have hpos : 0 < ∑ n, ∑ τ, S.μ n τ * S.g c n τ := by
    refine lt_of_lt_of_le ?_ hlow
    rcases hZ with hZ | hcl
    · -- some `z n τ` is positive, and there the mass is positive
      have h1 : 0 ≤ S.lam * S.cLam c := mul_nonneg hlam.le hc
      have h2 : 0 < ∑ n, ∑ τ, S.μ n τ * c.z n τ := by
        unfold Z at hZ
        obtain ⟨n, -, hn⟩ := Finset.exists_lt_of_sum_lt (s := univ)
          (f := fun _ : N => (0 : ℝ)) (g := fun n => ∑ τ, c.z n τ) (by simpa using hZ)
        obtain ⟨τ, -, hτ⟩ := Finset.exists_lt_of_sum_lt (s := univ)
          (f := fun _ : T => (0 : ℝ)) (g := fun τ => c.z n τ) (by simpa using hn)
        have hterm : 0 < S.μ n τ * c.z n τ := mul_pos (hF3 n τ hτ) hτ
        calc 0 < S.μ n τ * c.z n τ := hterm
          _ ≤ ∑ τ', S.μ n τ' * c.z n τ' :=
            Finset.single_le_sum (f := fun τ' => S.μ n τ' * c.z n τ')
              (fun τ' _ => mul_nonneg (hμ n τ') (hz n τ')) (mem_univ τ)
          _ ≤ ∑ n', ∑ τ', S.μ n' τ' * c.z n' τ' :=
            Finset.single_le_sum (f := fun n' => ∑ τ', S.μ n' τ' * c.z n' τ')
              (fun n' _ => Finset.sum_nonneg fun τ' _ => mul_nonneg (hμ n' τ') (hz n' τ'))
              (mem_univ n)
      linarith
    · have h1 : 0 < S.lam * S.cLam c := mul_pos hlam hcl
      linarith
  -- the root contributes at most zero
  have hrootle : ∑ τ, S.μ S.root τ * S.g c S.root τ ≤ 0 := by
    refine Finset.sum_nonpos fun τ _ => ?_
    rcases (hμ S.root τ).eq_or_lt with h0 | hp
    · simp [← h0]
    · exact mul_nonpos_of_nonneg_of_nonpos hp.le (hroot τ hp)
  -- so some other node contributes a positive term
  by_contra hcon
  push Not at hcon
  have hall : ∀ n, ∑ τ, S.μ n τ * S.g c n τ ≤ 0 := by
    intro n
    by_cases hn : n = S.root
    · rw [hn]; exact hrootle
    · refine Finset.sum_nonpos fun τ _ => ?_
      rcases (hμ n τ).eq_or_lt with h0 | hp
      · simp [← h0]
      · by_contra hlt
        push Not at hlt
        have hg : 0 < S.g c n τ := by
          by_contra hg
          push Not at hg
          exact absurd hlt (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hp.le hg))
        exact absurd hp (not_lt.mpr (hcon n hn τ hg))
  exact absurd hpos (not_lt.mpr (Finset.sum_nonpos fun n _ => hall n))

end CutSystem

/-! ### The agreement rows (rule of record, F4)

For a node `m`, two words read off a type by `ci cj : T → C`, and the two words of the pair of
record read off by `cu cv : T → C`, the row of the rule of record has the coefficients
`[ci τ = cj τ] - [cu τ = cv τ]` at the node `m` and `0` elsewhere, and right-hand side `0`.  The
row holds iff the agreement of `(i, j)` is at least the agreement of `(u, v)`, both computed from
the measure of the node `m`. -/

/-- Coefficients of the agreement row at node `m`. -/
def agrRow (m : N) (ci cj cu cv : T → C) (n : N) (τ : T) : ℝ :=
  if n = m then ((if ci τ = cj τ then 1 else 0) - (if cu τ = cv τ then 1 else 0) : ℝ) else 0

omit [Fintype C] [DecidableEq T] in
/-- The agreement row evaluates to `agr(i,j) - agr(u,v)`, both read at the node `m`. -/
theorem sum_agrRow (μ : N → T → ℝ) (m : N) (ci cj cu cv : T → C) :
    ∑ n, ∑ τ, agrRow m ci cj cu cv n τ * μ n τ
      = (∑ τ with ci τ = cj τ, μ m τ) - ∑ τ with cu τ = cv τ, μ m τ := by
  have : ∀ n, ∑ τ, agrRow m ci cj cu cv n τ * μ n τ
      = if n = m then (∑ τ with ci τ = cj τ, μ m τ) - ∑ τ with cu τ = cv τ, μ m τ else 0 := by
    intro n
    by_cases h : n = m
    · subst h
      simp only [agrRow, ite_true, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
        Finset.sum_filter]
    · simp [agrRow, h]
  simp_rw [this]
  simp

end Erdos811
