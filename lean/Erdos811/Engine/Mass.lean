/-
Semantics of the certificate engine, part 1: type classes of words, masses of types at a node,
and the linear relations between them — marginals (F1), balance (F2), agreement — in the form
"weighted sum of a multiplier over all types of a node".

Sources: `paper/rainbow_c6.tex` §5.1 (facts (F1)–(F4)); `prover/lanes/LQD/DPROOF.md` §1.
-/
import Mathlib
import Erdos811.Words
import Erdos811.Engine.Defs

open MeasureTheory

set_option linter.unusedSectionVars false

namespace Erdos811.Engine

variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}

/-- The class of rows on which the words listed in `L` take the listed colours. -/
def cls (wd : Wd k → Ω → Fin 6) (L : List (Wd k × Col)) : Set Ω := {x | ∀ p ∈ L, wd p.1 x = p.2}

/-- The class has positive mass ("the type is present"). -/
def Present (μ : Measure Ω) (wd : Wd k → Ω → Fin 6) (L : List (Wd k × Col)) : Prop :=
  0 < μ.real (cls wd L)

/-- The type of a row at a node with word list `ws`. -/
def typ (wd : Wd k → Ω → Fin 6) (ws : List (Wd k)) (x : Ω) : Ty k :=
  fun w => if w ∈ ws then wd w x else 0

/-- The mass `μ_n(τ)` of the type `τ` at a node with word list `ws`.  It is `0` unless `τ`
vanishes outside `ws`. -/
noncomputable def mass (μ : Measure Ω) (wd : Wd k → Ω → Fin 6) (ws : List (Wd k)) (τ : Ty k) : ℝ :=
  μ.real (typ wd ws ⁻¹' {τ})

variable {μ : Measure Ω} {wd : Wd k → Ω → Fin 6}

theorem Present.mono [IsFiniteMeasure μ] {L₁ L₂ : List (Wd k × Col)} (h : ∀ p ∈ L₁, p ∈ L₂)
    (h2 : Present μ wd L₂) : Present μ wd L₁ :=
  lt_of_lt_of_le h2 (measureReal_mono fun _ hx p hp => hx p (h p hp))

theorem mass_nonneg (ws : List (Wd k)) (τ : Ty k) : 0 ≤ mass μ wd ws τ := measureReal_nonneg

theorem measurableSet_typ (hm : ∀ w, Measurable (wd w)) (ws : List (Wd k)) (τ : Ty k) :
    MeasurableSet (typ wd ws ⁻¹' {τ}) := by
  have : typ wd ws ⁻¹' {τ} = ⋂ w, {x | (if w ∈ ws then wd w x else 0) = τ w} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h w => by rw [← h]; rfl, fun h => funext h⟩
  rw [this]
  refine MeasurableSet.iInter fun w => ?_
  by_cases hw : w ∈ ws
  · simp only [hw, ite_true]
    exact hm w (measurableSet_singleton _)
  · simp only [hw, ite_false]
    exact MeasurableSet.const _

/-- The masses of the types with a property add up to the mass of the rows whose type has the
property. -/
theorem sum_ite_mass [IsFiniteMeasure μ] (hm : ∀ w, Measurable (wd w)) (ws : List (Wd k))
    (P : Ty k → Prop) [DecidablePred P] :
    ∑ τ, (if P τ then mass μ wd ws τ else 0) = μ.real {x | P (typ wd ws x)} := by
  rw [← Finset.sum_filter]
  have := sum_measureReal_preimage_singleton (μ := μ) (Finset.univ.filter P) (f := typ wd ws)
    (fun τ _ => measurableSet_typ hm ws τ)
  unfold mass
  rw [this]
  congr 1
  ext x
  simp

/-- Change of variables: a weighted sum over the types, for a weight that depends on the type
through a map `h`. -/
theorem sum_comp_mass [IsFiniteMeasure μ] (hm : ∀ w, Measurable (wd w)) (ws : List (Wd k))
    {β : Type*} [Fintype β] [DecidableEq β] (h : Ty k → β) (f : β → ℝ) :
    ∑ τ, f (h τ) * mass μ wd ws τ = ∑ b, f b * μ.real {x | h (typ wd ws x) = b} := by
  have : ∀ b, μ.real {x | h (typ wd ws x) = b} = ∑ τ, (if h τ = b then mass μ wd ws τ else 0) :=
    fun b => (sum_ite_mass hm ws (fun τ => h τ = b)).symm
  simp_rw [this, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp [mul_ite]

/-- (F1) Marginals, in weighted form: for word lists `wsP ⊆ ws` and any multiplier `f`,
`∑_τ f(τ|wsP) μ_n(τ) = ∑_σ f(σ) μ_P(σ)`. -/
theorem sum_res_mass [IsFiniteMeasure μ] (hm : ∀ w, Measurable (wd w)) {ws wsP : List (Wd k)}
    (hsub : ∀ w ∈ wsP, w ∈ ws) (f : Ty k → ℝ) :
    ∑ τ, f (res wsP τ) * mass μ wd ws τ = ∑ σ, f σ * mass μ wd wsP σ := by
  rw [sum_comp_mass hm ws (res wsP) f]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 2
  ext x
  have : res wsP (typ wd ws x) = typ wd wsP x := by
    funext w
    by_cases hw : w ∈ wsP
    · simp [res, typ, hw, hsub w hw]
    · simp [res, typ, hw]
  simp [this]

/-- (F2) Balance, in weighted form: for a balanced word `w` of the node and any multiplier `f`,
`∑_τ f(τ_w) μ_n(τ) = λ ∑_c f(c)`. -/
theorem sum_bal_mass [IsFiniteMeasure μ] (hm : ∀ w, Measurable (wd w)) {ws : List (Wd k)}
    {w : Wd k} (hw : w ∈ ws) (hb : IsBalancedWord μ (wd w)) (f : Col → ℝ) :
    ∑ τ, f (τ w) * mass μ wd ws τ = (∑ c, f c) / 6 := by
  rw [sum_comp_mass hm ws (fun τ => τ w) f, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  have : {x | typ wd ws x w = c} = wd w ⁻¹' {c} := by
    ext x
    simp [typ, hw]
  rw [this, hb.2]
  ring

/-- Weighted sum of an indicator. -/
theorem sum_ind_mass [IsFiniteMeasure μ] (hm : ∀ w, Measurable (wd w)) (ws : List (Wd k))
    (P : Ty k → Prop) [DecidablePred P] (c : ℝ) :
    ∑ τ, (if P τ then c else 0) * mass μ wd ws τ = c * μ.real {x | P (typ wd ws x)} := by
  rw [← sum_ite_mass hm ws P, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  split_ifs <;> simp

theorem map_eq_of_zip {α β : Type*} (f : α → β) :
    ∀ (ws : List α) (l : List β), l.length = ws.length →
      (ws.map f = l ↔ ∀ p ∈ ws.zip l, f p.1 = p.2)
  | [], [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: ws, b :: l, h => by
    have ih := map_eq_of_zip f ws l (by simpa using h)
    simp only [List.map_cons, List.cons.injEq, List.zip_cons_cons, List.mem_cons, forall_eq_or_imp,
      ih]

/-- The rows whose type at the node `ws` has the colour list `l` form the class of `ws.zip l`. -/
theorem setOf_map_typ_eq (ws : List (Wd k)) (l : List Col) (hl : l.length = ws.length) :
    {x | ws.map (typ wd ws x) = l} = cls wd (ws.zip l) := by
  ext x
  simp only [Set.mem_ofPred_eq, cls]
  rw [map_eq_of_zip _ ws l hl]
  refine forall_congr' fun p => forall_congr' fun hp => ?_
  have : p.1 ∈ ws := (List.of_mem_zip hp).1
  simp [typ, this]

/-- The class of the type `τ` at the node `ws` contains the fibre of `τ`. -/
theorem typ_preimage_subset_cls (ws : List (Wd k)) (τ : Ty k) :
    typ wd ws ⁻¹' {τ} ⊆ cls wd (ws.zip (ws.map τ)) := by
  intro x hx
  have hx' : typ wd ws x = τ := hx
  have : ws.map (typ wd ws x) = ws.map τ := by rw [hx']
  rw [← setOf_map_typ_eq ws (ws.map τ) (by simp)]
  exact this

/-- A type of positive mass vanishes outside the word list and is determined by its colour
list. -/
theorem eq_ofList_of_mass_pos {ws : List (Wd k)} {τ : Ty k} (h : 0 < mass μ wd ws τ) :
    τ = ofList ws (ws.map τ) := by
  have hne : (typ wd ws ⁻¹' {τ}).Nonempty := by
    by_contra hcon
    rw [Set.not_nonempty_iff_eq_empty] at hcon
    rw [mass, hcon, measureReal_empty] at h
    exact lt_irrefl _ h
  obtain ⟨x, hx⟩ := hne
  have hx' : typ wd ws x = τ := hx
  funext w
  by_cases hw : w ∈ ws
  · have hi : ws.idxOf w < ws.length := List.idxOf_lt_length_of_mem hw
    simp [ofList, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
  · have h0 : τ w = 0 := by rw [← hx']; simp [typ, hw]
    have hi : ws.length ≤ ws.idxOf w := by
      rw [List.idxOf_eq_length_iff.mpr hw]
    simp [ofList, List.getD_eq_getElem?_getD, h0, hi]

end Erdos811.Engine
