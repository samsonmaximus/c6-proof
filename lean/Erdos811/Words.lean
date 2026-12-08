/-
Words, tables and families of words on a probability space: the definitions of
`paper/rainbow_c6.tex`, Section 3 ("Words, tables and sample families"), and basic facts.

Conventions.
* Colours are `Fin 6`.  A word is a function `w : Ω → Fin 6`; "measurable" is part of
  `IsBalancedWord`.  The paper takes words up to null sets; here a word is a function, and every
  notion below depends on the word only through measures of sets, so it is invariant under
  changes on null sets.
* All masses are real numbers `μ.real s`.
-/
import Mathlib
import Erdos811.Masks

open MeasureTheory

namespace Erdos811

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Paper, Section 3.1: "A *word* is a measurable map `w : Ω → [6]`, up to null sets; it is
*balanced* if `μ(w⁻¹(c)) = λ` for every colour `c`", with `λ = 1/6`. -/
def IsBalancedWord (μ : Measure Ω) (w : Ω → Fin 6) : Prop :=
  Measurable w ∧ ∀ a : Fin 6, μ.real (w ⁻¹' {a}) = 1 / 6

/-- Paper, Section 3.1: "For two words `p, q` the *table* is the `6 × 6` matrix
`D_pq = ν_(p,q)`", the distribution of the type `x ↦ (p x, q x)`:
`table μ p q a b = μ {x | p x = a ∧ q x = b}`.  "Its *support* is the set of present cells":
the cells `(a, b)` with `0 < table μ p q a b`. -/
def table (μ : Measure Ω) (p q : Ω → Fin 6) (a b : Fin 6) : ℝ :=
  μ.real {x | p x = a ∧ q x = b}

/-- Paper, Section 3.1: "`agr(p,q) = ∑_a D_pq(a,a) = μ{p = q}` is the *agreement*." -/
def agr (μ : Measure Ω) (p q : Ω → Fin 6) : ℝ := μ.real {x | p x = q x}

/-- Paper, Definition 3.1: "A pair `(p, q)` of balanced words is *split-compatible* (sc) if for
some 3-set `B ⊆ [6]` the support of `D_pq` lies in `B × B ∪ Bᶜ × Bᶜ` or in
`B × Bᶜ ∪ Bᶜ × B`."  (The 20 masks: see `isSC_iff_mask`.) -/
def IsSC (μ : Measure Ω) (p q : Ω → Fin 6) : Prop :=
  ∃ B : Finset (Fin 6), B.card = 3 ∧
    ((∀ a b, 0 < table μ p q a b → (a ∈ B ↔ b ∈ B)) ∨
     (∀ a b, 0 < table μ p q a b → ¬(a ∈ B ↔ b ∈ B)))

/-- Paper, Section 3.1: for a tuple `P = (w_1, …, w_k)` of words, "the *type* of a row `x` is
`t_P(x) = (w_1(x), …, w_k(x))`, and `ν_P` is the distribution of the type".
`typeMass μ P σ = ν_P(σ)`.  "A type `σ` is *present* if `ν_P(σ) > 0`." -/
def typeMass (μ : Measure Ω) {n : ℕ} (P : Fin n → Ω → Fin 6) (σ : Fin n → Fin 6) : ℝ :=
  μ.real {x | ∀ i, P i x = σ i}

/-- Paper, Definition 3.2: "A family `J` of balanced words is *rainbow-free* (at type level) if
for any three words `p, q, s ∈ J` there are no cells `(a,f) ∈ supp D_ps`, `(b,c) ∈ supp D_pq`,
`(d,e) ∈ supp D_qs` with `a, b, c, d, e, f` six distinct colours." -/
def RainbowFree (μ : Measure Ω) (J : Set (Ω → Fin 6)) : Prop :=
  ∀ p ∈ J, ∀ q ∈ J, ∀ s ∈ J, ∀ a b c d e f : Fin 6, [a, b, c, d, e, f].Nodup →
    ¬(0 < table μ p s a f ∧ 0 < table μ p q b c ∧ 0 < table μ q s d e)

/-- Paper, Definition 3.2: "`J` is *`d`-covering* if for every tuple `P` of at most `d` words of
`J`, every present type `σ` of `P` and every colour `a` there is `w ∈ J` such that the type
`(σ, a)` is present in `(P, w)`."

The tuple may repeat words.  (A tuple with a repeated word has the same type classes as the
tuple without the repetition, so this is the same notion; that equivalence is not proved
here.) -/
def Covering (μ : Measure Ω) (d : ℕ) (J : Set (Ω → Fin 6)) : Prop :=
  ∀ n : ℕ, n ≤ d → ∀ P : Fin n → Ω → Fin 6, (∀ i, P i ∈ J) → ∀ σ : Fin n → Fin 6,
    0 < μ.real {x | ∀ i, P i x = σ i} →
      ∀ a : Fin 6, ∃ w ∈ J, 0 < μ.real {x | (∀ i, P i x = σ i) ∧ w x = a}

/-- Paper, Definition 3.3: "If a finite family `J` contains a pair that is not sc, a *pair of
record* of `J` is a non-sc pair `(u, v)` of minimum agreement among the non-sc pairs of `J`.
Then every two words `p, q ∈ J` are sc or satisfy `agr(p,q) ≥ agr(u,v)`."  The definition here is
the stated consequence, which is all that is used (and is equivalent to minimality). -/
def IsRecord (μ : Measure Ω) (J : Set (Ω → Fin 6)) (u v : Ω → Fin 6) : Prop :=
  u ∈ J ∧ v ∈ J ∧ ¬IsSC μ u v ∧ ∀ p ∈ J, ∀ q ∈ J, IsSC μ p q ∨ agr μ u v ≤ agr μ p q

/-- Paper, Definition 3.1: "A family `J` of balanced words is *split* if there are a measurable
`R ⊆ Ω` and a 3-set `B` with `w⁻¹(B) ∈ {R, Rᶜ}` up to null sets for every `w ∈ J`." -/
def IsSplitFamily (μ : Measure Ω) (J : Set (Ω → Fin 6)) : Prop :=
  ∃ (R : Set Ω) (B : Finset (Fin 6)), MeasurableSet R ∧ B.card = 3 ∧
    ∀ w ∈ J, (w ⁻¹' (B : Set (Fin 6)) =ᵐ[μ] R) ∨ (w ⁻¹' (B : Set (Fin 6)) =ᵐ[μ] Rᶜ)

/-! ### Averaging (`prover/proofs/TOP_v2.md` §1.3; paper §6.1) -/

/-- TOP_v2 §1.3 (paper §6.1): "For a k-tuple `P` of words, a word `w` and `g : [6]^{k+1} → ℚ`:
`G^g_P(w) := Σ_{σ,a} g(σ,a) ν_(P,w)(σ,a)`".  The argument `(σ, a) ∈ [6]^{k+1}` of `g` is written
as two arguments, `σ : Fin k → Fin 6` and `a : Fin 6`. -/
noncomputable def avgG (μ : Measure Ω) {k : ℕ} (g : (Fin k → Fin 6) → Fin 6 → ℚ)
    (P : Fin k → Ω → Fin 6) (w : Ω → Fin 6) : ℝ :=
  ∑ σ : Fin k → Fin 6, ∑ a : Fin 6, (g σ a : ℝ) * μ.real {x | (∀ i, P i x = σ i) ∧ w x = a}

/-- TOP_v2 §1.3: "`ḡ(σ) := (1/6) Σ_a g(σ,a)`". -/
def gBar {k : ℕ} (g : (Fin k → Fin 6) → Fin 6 → ℚ) (σ : Fin k → Fin 6) : ℚ :=
  (1 / 6) * ∑ a : Fin 6, g σ a

/-- TOP_v2 §1.3: "`Ḡ^g_P := Σ_σ ν_P(σ) ḡ(σ)`". -/
noncomputable def avgGBar (μ : Measure Ω) {k : ℕ} (g : (Fin k → Fin 6) → Fin 6 → ℚ)
    (P : Fin k → Ω → Fin 6) : ℝ :=
  ∑ σ : Fin k → Fin 6, typeMass μ P σ * (gBar g σ : ℝ)

/-- A triple `(k, g, κ)` of TOP_v2 §1.3: "`k ≥ 0`, `g : [6]^{k+1} → ℚ`, `κ > 0` rational".
(The condition `κ > 0` is not part of the structure; it is needed where averaging families are
produced, TOP_v2 Lemma D′, not where the property is used.) -/
structure AvgTriple where
  k : ℕ
  g : (Fin k → Fin 6) → Fin 6 → ℚ
  κ : ℚ

/-- TOP_v2 §1.3, **Definition (𝒢-averaging)**: "Let 𝒢 be a finite set of triples `(k, g, κ)` […].
A family `J` of words is *𝒢-averaging* if for every `(k,g,κ) ∈ 𝒢` and every k-tuple `P` of members
of `J` (ordered, repetitions allowed) there is `w ∈ J` with `G^g_P(w) ≤ Ḡ^g_P + κλ`", `λ = 1/6`.
Here `𝒢` is any set of triples; its finiteness is a hypothesis of the lemma that produces
averaging families, not of the definition. -/
def Averaging (μ : Measure Ω) (𝒢 : Set AvgTriple) (J : Set (Ω → Fin 6)) : Prop :=
  ∀ t ∈ 𝒢, ∀ P : Fin t.k → Ω → Fin 6, (∀ i, P i ∈ J) →
    ∃ w ∈ J, avgG μ t.g P w ≤ avgGBar μ t.g P + (t.κ : ℝ) * (1 / 6)

/-- Paper §6.1: "`(g∘ρ)(σ,a) = g(ρσ, ρa)`, with `ρ` applied to every coordinate". -/
def AvgTriple.rename (t : AvgTriple) (ρ : Equiv.Perm (Fin 6)) : AvgTriple :=
  ⟨t.k, fun σ a => t.g (fun i => ρ (σ i)) (ρ a), t.κ⟩

/-- The functional on `[6]^3` given by `g : Fin 6 → Fin 6 → Fin 6 → ℤ`, as a functional for
pairs of words (`k = 2`). -/
def g2 (g : Fin 6 → Fin 6 → Fin 6 → ℤ) : (Fin 2 → Fin 6) → Fin 6 → ℚ :=
  fun σ a => (g (σ 0) (σ 1) a : ℚ)

/-! ### Basic facts -/

variable {μ : Measure Ω} {p q : Ω → Fin 6}

theorem table_nonneg (a b : Fin 6) : 0 ≤ table μ p q a b := measureReal_nonneg

/-- The table of `(q, p)` is the transpose of the table of `(p, q)`. -/
theorem table_comm (a b : Fin 6) : table μ p q a b = table μ q p b a := by
  unfold table
  congr 1
  ext x
  exact and_comm

/-- A repeated word gives a diagonal table. -/
theorem table_self_of_ne {a b : Fin 6} (h : a ≠ b) : table μ p p a b = 0 := by
  have : {x | p x = a ∧ p x = b} = (∅ : Set Ω) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    exact h (h1.symm.trans h2)
  rw [table, this, measureReal_empty]

theorem measurableSet_cell (hp : Measurable p) (hq : Measurable q) (a b : Fin 6) :
    MeasurableSet {x | p x = a ∧ q x = b} :=
  (hp (measurableSet_singleton a)).inter (hq (measurableSet_singleton b))

/-- Row sums of a table: `∑_b D_pq(a, b) = μ(p⁻¹(a))`. -/
theorem sum_table_row [IsFiniteMeasure μ] (hp : Measurable p) (hq : Measurable q) (a : Fin 6) :
    ∑ b, table μ p q a b = μ.real (p ⁻¹' {a}) := by
  have hmeas : MeasurableSet (p ⁻¹' {a}) := hp (measurableSet_singleton a)
  have key : ∀ b, {x | p x = a ∧ q x = b} = (p ⁻¹' {a}) ∩ (q ⁻¹' {b}) := fun b => rfl
  have hd : (↑(Finset.univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint
      (fun b => (p ⁻¹' {a}) ∩ (q ⁻¹' {b})) := by
    intro b _ c _ hbc
    refine Set.disjoint_left.mpr fun x hx hx' => hbc ?_
    exact hx.2.symm.trans hx'.2
  have hU : (⋃ b ∈ (Finset.univ : Finset (Fin 6)), (p ⁻¹' {a}) ∩ (q ⁻¹' {b})) = p ⁻¹' {a} := by
    ext x
    simp
  have := measureReal_biUnion_finset (μ := μ) hd
    (fun b _ => hmeas.inter (hq (measurableSet_singleton b)))
  rw [hU] at this
  simp only [table, key]
  exact this.symm

/-- Row sums of the table of balanced words are `λ = 1/6`. -/
theorem sum_table_row_balanced [IsFiniteMeasure μ] (hp : IsBalancedWord μ p)
    (hq : IsBalancedWord μ q) (a : Fin 6) : ∑ b, table μ p q a b = 1 / 6 := by
  rw [sum_table_row hp.1 hq.1, hp.2]

/-- Column sums of the table of balanced words are `λ = 1/6`. -/
theorem sum_table_col_balanced [IsFiniteMeasure μ] (hp : IsBalancedWord μ p)
    (hq : IsBalancedWord μ q) (b : Fin 6) : ∑ a, table μ p q a b = 1 / 6 := by
  simp_rw [table_comm (p := p) (q := q)]
  exact sum_table_row_balanced hq hp b

/-- `agr(p, q) = ∑_a D_pq(a, a)`. -/
theorem agr_eq_sum_diag [IsFiniteMeasure μ] (hp : Measurable p) (hq : Measurable q) :
    agr μ p q = ∑ a, table μ p q a a := by
  have hd : (↑(Finset.univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint
      (fun a => {x | p x = a ∧ q x = a}) := by
    intro b _ c _ hbc
    refine Set.disjoint_left.mpr fun x hx hx' => hbc ?_
    exact hx.1.symm.trans hx'.1
  have hU : (⋃ a ∈ (Finset.univ : Finset (Fin 6)), {x | p x = a ∧ q x = a}) = {x | p x = q x} := by
    ext x
    simp [eq_comm]
  have := measureReal_biUnion_finset (μ := μ) hd (fun a _ => measurableSet_cell hp hq a a)
  rw [hU] at this
  simpa [agr, table] using this

/-- Every 3-set of colours, or its complement, is one of the ten sets of `maskSets`. -/
theorem exists_inB : ∀ B : Finset (Fin 6), B.card = 3 →
    ∃ m : Fin 10, ∀ a b : Fin 6, (a ∈ B ↔ b ∈ B) ↔ inB m a = inB m b := by
  decide +kernel

/-- A pair is sc iff the support of its table lies in one of the 20 masks. -/
theorem isSC_iff_mask : IsSC μ p q ↔
    ∃ m < 20, ∀ a b, 0 < table μ p q a b → inMask m a b = true := by
  constructor
  · rintro ⟨B, hB, h | h⟩
    · obtain ⟨m, hm⟩ := exists_inB B hB
      refine ⟨m, by omega, fun a b hab => ?_⟩
      have := (hm a b).mp (h a b hab)
      simp [inMask, m.isLt, this]
    · obtain ⟨m, hm⟩ := exists_inB B hB
      refine ⟨m + 10, by omega, fun a b hab => ?_⟩
      have := mt (hm a b).mpr (h a b hab)
      simp [inMask, this]
  · rintro ⟨m, hm, h⟩
    by_cases h10 : m < 10
    · refine ⟨(Finset.univ.filter fun a => inB m a = true), ?_, Or.inl fun a b hab => ?_⟩
      · interval_cases m <;> decide
      · have := h a b hab
        simp only [inMask, h10, ite_true, beq_iff_eq] at this
        simp [this]
    · refine ⟨(Finset.univ.filter fun a => inB (m - 10) a = true), ?_, Or.inr fun a b hab => ?_⟩
      · have : m - 10 < 10 := by omega
        generalize m - 10 = m' at this
        interval_cases m' <;> decide
      · have := h a b hab
        simp only [inMask, h10, ite_false, bne_iff_ne, ne_eq] at this
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro hiff
        apply this
        cases h1 : inB (m - 10) a <;> cases h2 : inB (m - 10) b <;> simp_all

/-- A balanced word is sc with itself (its table is diagonal). -/
theorem isSC_self : IsSC μ p p := by
  refine ⟨{0, 1, 2}, by decide, Or.inl fun a b hab => ?_⟩
  by_cases h : a = b
  · rw [h]
  · rw [table_self_of_ne h] at hab
    exact absurd hab (lt_irrefl _)

/-- A finite family with a non-sc pair has a pair of record. -/
theorem exists_record (J : Finset (Ω → Fin 6)) (h : ∃ p ∈ J, ∃ q ∈ J, ¬IsSC μ p q) :
    ∃ u v, IsRecord μ (↑J) u v := by
  classical
  obtain ⟨p, hp, q, hq, hpq⟩ := h
  let N := (J ×ˢ J).filter fun pq => ¬IsSC μ pq.1 pq.2
  have hN : N.Nonempty := ⟨(p, q), by simp [N, hp, hq, hpq]⟩
  obtain ⟨⟨u, v⟩, huv, hmin⟩ := Finset.exists_min_image N (fun pq => agr μ pq.1 pq.2) hN
  simp only [N, Finset.mem_filter, Finset.mem_product] at huv
  refine ⟨u, v, huv.1.1, huv.1.2, huv.2, fun p' hp' q' hq' => ?_⟩
  by_cases hsc : IsSC μ p' q'
  · exact Or.inl hsc
  · exact Or.inr (hmin (p', q') (by simp [N, Finset.mem_coe.mp hp', Finset.mem_coe.mp hq', hsc]))

end Erdos811
