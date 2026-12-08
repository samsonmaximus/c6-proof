/-
Semantics of the certificate engine, part 3: the cut rule (paper Lemma 5.2;
`prover/lanes/LQD/DPROOF.md` §2; `prover/lanes/LBR/BRIDGE.md` Lemma 3.2) for the multipliers of
`Erdos811/Engine/Defs.lean`, and the soundness of the clause of a cut (clause family (5)).

The proof is the one of the paper: the weighted sum `∑_n ∑_τ μ_n(τ) g_n(τ)` is computed multiplier
by multiplier.  A marginal multiplier contributes `0` (F1), a balance multiplier `λ ∑ f` (F2), a
positivity multiplier `a μ_n(l) ≥ 0`, an agreement multiplier `a (agr(i,j) - agr(u,v)) ≥ 0`, a row
multiplier at least `a κ λ`.  So the sum is positive, and some type of some node (the root
included: paper Lemma 5.9, "cut rule with the support free") has `g > 0` and positive mass.
-/
import Erdos811.Engine.Sound

open MeasureTheory

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Erdos811.Engine

variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {J : Set (Ω → Fin 6)} {u v : Ω → Fin 6}
  {I : Inst k} {wd : Wd k → Ω → Fin 6}

/-- The weighted sum `∑_n ∑_τ F_n(τ) μ_n(τ)` over all nodes of the instance. -/
noncomputable def wsum (μ : Measure Ω) (I : Inst k) (wd : Wd k → Ω → Fin 6)
    (F : ℕ → Ty k → ℝ) : ℝ :=
  ∑ m ∈ Finset.range I.nodes.size, ∑ τ, F m τ * mass μ wd (I.W m) τ

theorem wsum_node {n : ℕ} (hn : n < I.nodes.size) (A : Ty k → ℝ) :
    wsum μ I wd (fun m τ => if m = n then A τ else 0) = ∑ τ, A τ * mass μ wd (I.W n) τ := by
  unfold wsum
  have : ∀ m, ∑ τ, (if m = n then A τ else 0) * mass μ wd (I.W m) τ
      = if m = n then ∑ τ, A τ * mass μ wd (I.W m) τ else 0 := by
    intro m
    split_ifs <;> simp
  simp_rw [this]
  rw [Finset.sum_ite_eq']
  simp [hn]

theorem wsum_add (F G : ℕ → Ty k → ℝ) :
    wsum μ I wd (fun m τ => F m τ + G m τ) = wsum μ I wd F + wsum μ I wd G := by
  simp [wsum, add_mul, Finset.sum_add_distrib]

theorem wsum_sub (F G : ℕ → Ty k → ℝ) :
    wsum μ I wd (fun m τ => F m τ - G m τ) = wsum μ I wd F - wsum μ I wd G := by
  simp [wsum, sub_mul, Finset.sum_sub_distrib]

theorem wsum_list {α : Type*} (L : List α) (c : α → ℕ → Ty k → ℝ) :
    wsum μ I wd (fun m τ => (L.map fun t => c t m τ).sum)
      = (L.map fun t => wsum μ I wd (c t)).sum := by
  induction L with
  | nil => simp [wsum]
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [wsum_add (fun m τ => c a m τ) (fun m τ => (L.map fun t => c t m τ).sum), ih]

theorem cast_list_sum_map {α : Type*} (L : List α) (f : α → ℤ) :
    (((L.map f).sum : ℤ) : ℝ) = (L.map fun t => (f t : ℝ)).sum := by
  induction L <;> simp [*]

/-! ### The value of each multiplier -/

theorem marg_val (C : Ctx μ J u v I wd) (t : MargT k) (hn : t.n < I.nodes.size)
    (hP : t.P < I.nodes.size) (hW : I.W t.P = t.wsP) (hsub : ∀ w ∈ t.wsP, w ∈ I.W t.n) :
    wsum μ I wd (fun m τ => (t.coef m τ : ℝ)) = 0 := by
  have : (fun (m : ℕ) (τ : Ty k) => ((t.coef m τ : ℤ) : ℝ))
      = fun m τ => (if m = t.n then ((t.f (res t.wsP τ) : ℤ) : ℝ) else 0)
          - (if m = t.P then ((t.f τ : ℤ) : ℝ) else 0) := by
    funext m τ
    simp only [MargT.coef]
    push_cast
    rfl
  rw [this, wsum_sub, wsum_node hn, wsum_node hP, hW,
    sum_res_mass C.meas hsub (fun σ => ((t.f σ : ℤ) : ℝ)), sub_self]

theorem bal_val (C : Ctx μ J u v I wd) (t : BalT k) (hn : t.n < I.nodes.size)
    (hw : t.w ∈ I.W t.n) :
    wsum μ I wd (fun m τ => (t.coef m τ : ℝ)) = (sum6 t.f : ℝ) / 6 := by
  have : (fun (m : ℕ) (τ : Ty k) => ((t.coef m τ : ℤ) : ℝ))
      = fun m τ => if m = t.n then ((t.f (τ t.w) : ℤ) : ℝ) else 0 := by
    funext m τ
    simp only [BalT.coef]
    push_cast
    rfl
  rw [this, wsum_node hn,
    sum_bal_mass C.meas hw (C.bal _ (C.mem t.w)) (fun c => ((t.f c : ℤ) : ℝ))]
  simp [sum6, Fin.sum_univ_six]

theorem pt_val (C : Ctx μ J u v I wd) (n : ℕ) (l : List Col) (c : ℤ) (hn : n < I.nodes.size)
    (hl : l.length = (I.W n).length) :
    wsum μ I wd (fun m τ => (ptCoef I n l c m τ : ℝ))
      = (c : ℝ) * μ.real (cls wd ((I.W n).zip l)) := by
  have : (fun (m : ℕ) (τ : Ty k) => ((ptCoef I n l c m τ : ℤ) : ℝ))
      = fun m τ => if m = n then (if (I.W n).map τ = l then (c : ℝ) else 0) else 0 := by
    funext m τ
    simp only [ptCoef]
    by_cases h1 : m = n <;> by_cases h2 : (I.W n).map τ = l <;> simp [h1, h2]
  rw [this, wsum_node hn, sum_ind_mass C.meas (I.W n) (fun τ => (I.W n).map τ = l) (c : ℝ),
    setOf_map_typ_eq (I.W n) l hl]

theorem agr_val (C : Ctx μ J u v I wd) (t : AgrT k) (hn : t.n < I.nodes.size)
    (hi : t.i ∈ I.W t.n) (hj : t.j ∈ I.W t.n) (h0 : (0 : Wd k) ∈ I.W t.n)
    (h1 : (1 : Wd k) ∈ I.W t.n) :
    wsum μ I wd (fun m τ => (t.coef m τ : ℝ))
      = (t.a : ℝ) * (agr μ (wd t.i) (wd t.j) - agr μ (wd 0) (wd 1)) := by
  have : (fun (m : ℕ) (τ : Ty k) => ((t.coef m τ : ℤ) : ℝ))
      = fun m τ => if m = t.n then
          ((t.a : ℝ) * ((if τ t.i = τ t.j then (1 : ℝ) else 0) - (if τ 0 = τ 1 then 1 else 0)))
        else 0 := by
    funext m τ
    simp only [AgrT.coef]
    push_cast
    rfl
  rw [this, wsum_node hn]
  have e1 := sum_ind_mass (μ := μ) C.meas (I.W t.n) (fun τ => τ t.i = τ t.j) (1 : ℝ)
  have e2 := sum_ind_mass (μ := μ) C.meas (I.W t.n) (fun τ => τ 0 = τ 1) (1 : ℝ)
  have s1 : {x | typ wd (I.W t.n) x t.i = typ wd (I.W t.n) x t.j} = {x | wd t.i x = wd t.j x} := by
    ext x; simp [typ, hi, hj]
  have s2 : {x | typ wd (I.W t.n) x 0 = typ wd (I.W t.n) x 1} = {x | wd 0 x = wd 1 x} := by
    ext x; simp [typ, h0, h1]
  rw [s1] at e1
  rw [s2] at e2
  simp only [one_mul] at e1 e2
  unfold agr
  rw [← e1, ← e2, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  ring

theorem row_val (C : Ctx μ J u v I wd) (t : RowT)
    (hleg : ∀ e ∈ (I.row t).entries, e.1 < I.nodes.size ∧ e.2.1.length = (I.W e.1).length) :
    wsum μ I wd (fun m τ => (rowCoef I t m τ : ℝ)) = (t.a : ℝ) * rowVal μ I wd (I.row t) := by
  have : (fun (m : ℕ) (τ : Ty k) => ((rowCoef I t m τ : ℤ) : ℝ))
      = fun m τ => ((I.row t).entries.map fun e =>
          ((ptCoef I e.1 e.2.1 (t.a * e.2.2) m τ : ℤ) : ℝ)).sum := by
    funext m τ
    simp only [rowCoef, cast_list_sum_map]
  rw [this, wsum_list, rowVal, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun e he => ?_
  rw [pt_val C e.1 e.2.1 _ (hleg e he).1 (hleg e he).2]
  push_cast
  ring

/-- The weighted sum of `g`, multiplier by multiplier. -/
theorem wsum_g (c : Cut k) :
    wsum μ I wd (fun m τ => (c.g I m τ : ℝ))
      = (c.margs.map fun t => wsum μ I wd (fun m τ => (t.coef m τ : ℝ))).sum
        + (c.bals.map fun t => wsum μ I wd (fun m τ => (t.coef m τ : ℝ))).sum
        + (c.poss.map fun t => wsum μ I wd (fun m τ => (ptCoef I t.n t.l t.a m τ : ℝ))).sum
        + (c.agrs.map fun t => wsum μ I wd (fun m τ => (t.coef m τ : ℝ))).sum
        + (c.rows.map fun t => wsum μ I wd (fun m τ => (rowCoef I t m τ : ℝ))).sum := by
  have : (fun (m : ℕ) (τ : Ty k) => ((c.g I m τ : ℤ) : ℝ))
      = fun m τ => (c.margs.map fun t => (t.coef m τ : ℝ)).sum
        + (c.bals.map fun t => (t.coef m τ : ℝ)).sum
        + (c.poss.map fun t => (ptCoef I t.n t.l t.a m τ : ℝ)).sum
        + (c.agrs.map fun t => (t.coef m τ : ℝ)).sum
        + (c.rows.map fun t => (rowCoef I t m τ : ℝ)).sum := by
    funext m τ
    simp only [Cut.g, Int.cast_add, cast_list_sum_map]
  rw [this]
  rw [wsum_add (fun m τ => (c.margs.map fun t => (t.coef m τ : ℝ)).sum
        + (c.bals.map fun t => (t.coef m τ : ℝ)).sum
        + (c.poss.map fun t => (ptCoef I t.n t.l t.a m τ : ℝ)).sum
        + (c.agrs.map fun t => (t.coef m τ : ℝ)).sum)
      (fun m τ => (c.rows.map fun t => (rowCoef I t m τ : ℝ)).sum),
    wsum_add (fun m τ => (c.margs.map fun t => (t.coef m τ : ℝ)).sum
        + (c.bals.map fun t => (t.coef m τ : ℝ)).sum
        + (c.poss.map fun t => (ptCoef I t.n t.l t.a m τ : ℝ)).sum)
      (fun m τ => (c.agrs.map fun t => (t.coef m τ : ℝ)).sum),
    wsum_add (fun m τ => (c.margs.map fun t => (t.coef m τ : ℝ)).sum
        + (c.bals.map fun t => (t.coef m τ : ℝ)).sum)
      (fun m τ => (c.poss.map fun t => (ptCoef I t.n t.l t.a m τ : ℝ)).sum),
    wsum_add (fun m τ => (c.margs.map fun t => (t.coef m τ : ℝ)).sum)
      (fun m τ => (c.bals.map fun t => (t.coef m τ : ℝ)).sum)]
  rw [wsum_list c.margs (fun t m τ => (t.coef m τ : ℝ)),
    wsum_list c.bals (fun t m τ => (t.coef m τ : ℝ)),
    wsum_list c.poss (fun t m τ => (ptCoef I t.n t.l t.a m τ : ℝ)),
    wsum_list c.agrs (fun t m τ => (t.coef m τ : ℝ)),
    wsum_list c.rows (fun t m τ => (rowCoef I t m τ : ℝ))]

/-- `g` vanishes at the nodes the cut does not touch. -/
theorem g_eq_zero_of_not_touched (c : Cut k) {m : ℕ} (hm : m ∉ c.touched I) (τ : Ty k) :
    c.g I m τ = 0 := by
  simp only [Cut.touched, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false, not_or, not_exists, not_and] at hm
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hm
  have z1 : (c.margs.map fun t => t.coef m τ).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    have := h1 t ht
    simp [MargT.coef, this.1, this.2]
  have z2 : (c.bals.map fun t => t.coef m τ).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    simp only [BalT.coef]
    rw [if_neg (fun h => h2 t ht h.symm)]
  have z3 : (c.poss.map fun t => ptCoef I t.n t.l t.a m τ).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    simp only [ptCoef]
    rw [if_neg (fun h => h3 t ht h.1.symm)]
  have z4 : (c.agrs.map fun t => t.coef m τ).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    simp only [AgrT.coef]
    rw [if_neg (fun h => h4 t ht h.symm)]
  have z5 : (c.rows.map fun t => rowCoef I t m τ).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    simp only [rowCoef]
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
    simp only [ptCoef]
    rw [if_neg (fun h => h5 t ht e he h.1.symm)]
  simp only [Cut.g, z1, z2, z3, z4, z5, add_zero]

/-- A type of positive mass at a node: its colour list is among the enumerated types of the
node. -/
theorem mem_types_of_mass_pos (C : Ctx μ J u v I wd) {m : ℕ} {rest : List (Wd k)}
    (hW : I.W m = 0 :: 1 :: rest) {τ : Ty k} (h : 0 < mass μ wd (I.W m) τ) :
    (I.W m).map τ ∈ I.types (I.W m).length := by
  have hS : (τ 0, τ 1) ∈ I.S := by
    refine C.supp _ _ (lt_of_lt_of_le h (measureReal_mono ?_))
    intro x hx
    have hx' : typ wd (I.W m) x = τ := hx
    rw [← hx']
    simp [typ, hW, C.w0, C.w1]
  simp only [Inst.types, List.mem_flatMap, List.mem_map]
  refine ⟨(τ 0, τ 1), hS, rest.map τ, ?_, by simp [hW]⟩
  have := mem_allLists (rest.map τ)
  simpa [hW] using this

/-- Legality of the multipliers, unpacked. -/
theorem Cut.legal_unpack {c : Cut k} (h : c.legal I = true) :
    (∀ t ∈ c.margs, t.n < I.nodes.size ∧ t.P < I.nodes.size ∧ I.W t.P = t.wsP
        ∧ ∀ w ∈ t.wsP, w ∈ I.W t.n)
    ∧ (∀ t ∈ c.bals, t.n < I.nodes.size ∧ t.w ∈ I.W t.n)
    ∧ (∀ t ∈ c.poss, t.n < I.nodes.size ∧ 0 ≤ t.a ∧ t.l.length = (I.W t.n).length
        ∧ posCond I t = true)
    ∧ (∀ t ∈ c.agrs, t.n < I.nodes.size ∧ 0 ≤ t.a ∧ t.i ∈ I.W t.n ∧ t.j ∈ I.W t.n)
    ∧ (∀ t ∈ c.rows, 0 ≤ t.a ∧ ∀ e ∈ (I.row t).entries,
        e.1 < I.nodes.size ∧ e.2.1.length = (I.W e.1).length) := by
  simp only [Cut.legal, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨fun t ht => ?_, fun t ht => h2 t ht, fun t ht => ?_, fun t ht => ?_, fun t ht => h5 t ht⟩
  · obtain ⟨⟨⟨a, b⟩, c'⟩, d'⟩ := h1 t ht
    exact ⟨a, b, c', d'⟩
  · obtain ⟨⟨⟨a, b⟩, c'⟩, d'⟩ := h3 t ht
    exact ⟨a, b, c', d'⟩
  · obtain ⟨⟨⟨a, b⟩, c'⟩, d'⟩ := h4 t ht
    exact ⟨a, b, c', d'⟩

/-- The type of a legal positivity multiplier is present, unless one of its guard literals is
true. -/
theorem pos_present (C : Ctx μ J u v I wd) {d : ℕ} (hl : I.legal d = true) (t : PosT)
    (hc : posCond I t = true) :
    (∃ lit ∈ posGuard I t, litVal μ I wd lit) ∨ Present μ wd ((I.W t.n).zip t.l) := by
  unfold posCond at hc
  unfold posGuard
  by_cases h0 : t.n = 0
  · rw [if_pos h0]
    by_cases hp : Present μ wd ((I.W t.n).zip t.l)
    · exact Or.inr hp
    · left
      unfold rootGuard
      split_ifs with hpos
      · exfalso
        split at hpos
        · rename_i a b heq
          simp only [List.contains_iff_mem] at hpos
          rw [h0, Inst.legal_root hl, heq] at hp
          exact hp (C.present_root hpos)
        · cases hpos
      · refine ⟨(false, Var.A 0 t.l), by simp, ?_⟩
        rw [h0] at hp
        simpa [litVal, val] using hp
  · rw [if_neg h0] at hc ⊢
    split at hc
    · rename_i nd hn
      split at hc
      · rename_i l y hr
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        rcases req_present C hl hn hr hc.2 with hg | hp
        · exact Or.inl hg
        · right
          rw [← hc.1]
          exact hp
      · cases hc
    · cases hc

theorem exists_pos_of_sum_pos : ∀ (L : List ℤ), 0 < L.sum → ∃ x ∈ L, 0 < x
  | [], h => by simp at h
  | a :: L, h => by
    by_cases ha : 0 < a
    · exact ⟨a, by simp, ha⟩
    · have : 0 < L.sum := by
        simp only [List.sum_cons] at h
        omega
      obtain ⟨x, hx, hx'⟩ := exists_pos_of_sum_pos L this
      exact ⟨x, List.mem_cons_of_mem _ hx, hx'⟩

theorem le_sum_of_mem_nonneg : ∀ (L : List ℝ), (∀ x ∈ L, 0 ≤ x) → ∀ x ∈ L, x ≤ L.sum
  | [], _, x, hx => by simp at hx
  | a :: L, h, x, hx => by
    have ha : 0 ≤ a := h a (by simp)
    have hL : 0 ≤ L.sum := List.sum_nonneg fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · linarith
    · have := le_sum_of_mem_nonneg L (fun y hy => h y (List.mem_cons_of_mem _ hy)) x hx
      linarith

theorem list_sum_div {α : Type*} (L : List α) (f : α → ℝ) :
    (L.map fun t => f t / 6).sum = (L.map f).sum / 6 := by
  induction L <;> simp [*, add_div]

/-- **Soundness of the clause of a cut** (paper Lemma 5.2 and clause family (5)). -/
theorem cut_sound (C : Ctx μ J u v I wd) {d : ℕ} (hl : I.legal d = true) (c : Cut k)
    {cl : List (Lit k)} (h : cutClause I c = some cl) : Sat μ I wd cl := by
  unfold cutClause at h
  split_ifs at h with hc
  cases h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hleg, hclam⟩, hZ⟩ := hc
  obtain ⟨hmarg, hbal, hpos, hagr, hrow⟩ := Cut.legal_unpack hleg
  by_contra hns
  unfold Sat at hns
  push Not at hns
  simp only [List.mem_append] at hns
  -- the agreement inequalities used by the cut hold
  have hG : ∀ t ∈ c.agrs, 0 < t.a → agr μ (wd 0) (wd 1) ≤ agr μ (wd t.i) (wd t.j) := by
    intro t ht hta
    by_contra hcon
    exact hns (false, Var.G t.i t.j)
      (Or.inl (Or.inr (List.mem_filterMap.mpr ⟨t, ht, by simp [hta]⟩)))
      (by simpa [litVal, val] using hcon)
  -- the types with a positive positivity multiplier are present
  have hP : ∀ t ∈ c.poss, 0 < t.a → Present μ wd ((I.W t.n).zip t.l) := by
    intro t ht hta
    obtain ⟨-, -, -, hcnd⟩ := hpos t ht
    rcases pos_present C hl t hcnd with ⟨lit, hlit, hv⟩ | hp
    · exact absurd hv (hns lit (Or.inr (List.mem_flatMap.mpr ⟨t, ht, by simp [hta, hlit]⟩)))
    · exact hp
  -- the weighted sum of g is positive
  have hsum : 0 < wsum μ I wd (fun m τ => (c.g I m τ : ℝ)) := by
    rw [wsum_g]
    have e1 : (c.margs.map fun t => wsum μ I wd (fun m τ => (t.coef m τ : ℝ))).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      obtain ⟨a, b, c', d'⟩ := hmarg t ht
      exact marg_val C t a b c' d'
    have e2 : (c.bals.map fun t => wsum μ I wd (fun m τ => (t.coef m τ : ℝ))).sum
        = (c.bals.map fun t => (sum6 t.f : ℝ)).sum / 6 := by
      rw [← list_sum_div]
      congr 1
      exact List.map_congr_left fun t ht => bal_val C t (hbal t ht).1 (hbal t ht).2
    have e3 : (c.poss.map fun t => wsum μ I wd (fun m τ => (ptCoef I t.n t.l t.a m τ : ℝ)))
        = c.poss.map fun t => (t.a : ℝ) * μ.real (cls wd ((I.W t.n).zip t.l)) :=
      List.map_congr_left fun t ht => pt_val C t.n t.l t.a (hpos t ht).1 (hpos t ht).2.2.1
    have e3n : ∀ x ∈ c.poss.map fun t => (t.a : ℝ) * μ.real (cls wd ((I.W t.n).zip t.l)),
        0 ≤ x := by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      exact mul_nonneg (by exact_mod_cast (hpos t ht).2.1) measureReal_nonneg
    have e3p : 0 < c.Z →
        0 < (c.poss.map fun t => (t.a : ℝ) * μ.real (cls wd ((I.W t.n).zip t.l))).sum := by
      intro hz
      obtain ⟨x, hx, hxp⟩ := exists_pos_of_sum_pos _ hz
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      have hv : 0 < (t.a : ℝ) * μ.real (cls wd ((I.W t.n).zip t.l)) :=
        mul_pos (by exact_mod_cast hxp) (hP t ht hxp)
      exact lt_of_lt_of_le hv (le_sum_of_mem_nonneg _ e3n _ (List.mem_map.mpr ⟨t, ht, rfl⟩))
    have e4 : 0 ≤ (c.agrs.map fun t => wsum μ I wd (fun m τ => (t.coef m τ : ℝ))).sum := by
      apply List.sum_nonneg
      intro x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      obtain ⟨hn, ha, hi, hj⟩ := hagr t ht
      obtain ⟨rest, hW⟩ := Inst.legal_node hl hn
      rw [agr_val C t hn hi hj (by simp [hW]) (by simp [hW])]
      rcases ha.eq_or_lt with h0 | hp
      · simp [← h0]
      · exact mul_nonneg (by exact_mod_cast ha) (sub_nonneg.mpr (hG t ht hp))
    have e5 : (c.rows.map fun t => ((t.a * (I.row t).kappa : ℤ) : ℝ)).sum / 6
        ≤ (c.rows.map fun t => wsum μ I wd (fun m τ => (rowCoef I t m τ : ℝ))).sum := by
      rw [← list_sum_div]
      apply List.sum_le_sum
      intro t ht
      rw [row_val C t (hrow t ht).2]
      have h1 := C.row_holds t
      unfold RowHolds at h1
      have h2 : (0 : ℝ) ≤ (t.a : ℝ) := by exact_mod_cast (hrow t ht).1
      have := mul_le_mul_of_nonneg_left h1 h2
      push_cast
      linarith
    have hcl : (c.clam I : ℝ) = (c.bals.map fun t => (sum6 t.f : ℝ)).sum
        + (c.rows.map fun t => ((t.a * (I.row t).kappa : ℤ) : ℝ)).sum := by
      simp only [Cut.clam, Int.cast_add, cast_list_sum_map]
    have hclam' : (0 : ℝ) ≤ (c.clam I : ℝ) := by exact_mod_cast hclam
    rw [e1, e2, e3]
    have e3nn := List.sum_nonneg e3n
    rcases hZ with hz | hcp
    · have := e3p hz
      linarith
    · have : (0 : ℝ) < (c.clam I : ℝ) := by exact_mod_cast hcp
      linarith
  -- so some type has a positive contribution
  have hex : ∃ m ∈ Finset.range I.nodes.size, ∃ τ,
      0 < (c.g I m τ : ℝ) * mass μ wd (I.W m) τ := by
    by_contra hcon
    push Not at hcon
    exact absurd hsum (not_lt.mpr
      (Finset.sum_nonpos fun m hm => Finset.sum_nonpos fun τ _ => hcon m hm τ))
  obtain ⟨m, hm, τ, hpos'⟩ := hex
  have hm' := Finset.mem_range.mp hm
  have hmass : 0 < mass μ wd (I.W m) τ := by
    rcases (mass_nonneg (μ := μ) (wd := wd) (I.W m) τ).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at hpos'
      exact absurd hpos' (lt_irrefl _)
    · exact h0
  have hg : 0 < c.g I m τ := by
    have : 0 < (c.g I m τ : ℝ) := by
      by_contra hcon
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hcon) hmass.le
      linarith
    exact_mod_cast this
  have hτ := eq_ofList_of_mass_pos hmass
  obtain ⟨rest, hW⟩ := Inst.legal_node hl hm'
  -- the literal of this type is in the clause and true
  have hty := mem_types_of_mass_pos C hW hmass
  have htouched : m ∈ c.touched I := by
    by_contra hnt
    rw [g_eq_zero_of_not_touched c hnt] at hg
    exact lt_irrefl _ hg
  refine hns (true, Var.A m ((I.W m).map τ)) (Or.inl (Or.inl ?_)) ?_
  · refine List.mem_flatMap.mpr ⟨m, ?_, List.mem_filterMap.mpr ⟨(I.W m).map τ, hty, ?_⟩⟩
    · simp [hm', htouched]
    · rw [← hτ]
      simp [hg]
  · simp only [litVal, val, true_iff]
    exact lt_of_lt_of_le hmass (measureReal_mono (typ_preimage_subset_cls _ _))

end Erdos811.Engine
