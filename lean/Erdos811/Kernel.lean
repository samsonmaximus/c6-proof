/-
Kernels on a probability space: coverage has mass (paper Lemma 3.5 `lem:B`) and the mean part of
the averaging lemma (paper Lemma 6.1 (i) `lem:D`).

A *kernel* here is a measurable `c : Ω × Ω → Fin 6` (first coordinate: rows `x`, second: columns
`y`) on a probability space `(Ω, μ)`.  The two lemmas use only the row balance

  (Br)  for almost every row `x` and every colour `a`:  `μ {y | c (x, y) = a} = 1/6`.

Neither the column balance (Bc) nor rainbow-freeness (RF) is used.
-/
import Mathlib

open MeasureTheory Set
open scoped ENNReal

namespace Erdos811

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Row balance (Br) of a kernel. -/
def RowBalanced (c : Ω × Ω → Fin 6) : Prop :=
  ∀ᵐ x ∂μ, ∀ a : Fin 6, μ {y | c (x, y) = a} = 1 / 6

variable {μ} {c : Ω × Ω → Fin 6}

/-- The set of pairs (row in `E`, column) with colour `a` is measurable. -/
theorem measurableSet_colour (hc : Measurable c) {E : Set Ω} (hE : MeasurableSet E) (a : Fin 6) :
    MeasurableSet {p : Ω × Ω | p.1 ∈ E ∧ c p = a} :=
  (measurable_fst hE).inter (hc (measurableSet_singleton a))

/-- **Fubini step** common to Lemma 3.5 and Lemma 6.1 (i): for a measurable set `E` of rows and a
colour `a`, the mean over the columns `y` of `μ {x ∈ E | c (x, y) = a}` is `μ E / 6`. -/
theorem lintegral_measure_colour (hc : Measurable c) (hBr : RowBalanced μ c)
    {E : Set Ω} (hE : MeasurableSet E) (a : Fin 6) :
    ∫⁻ y, μ {x | x ∈ E ∧ c (x, y) = a} ∂μ = μ E / 6 := by
  have hs := measurableSet_colour hc hE a
  have h1 : ∫⁻ y, μ {x | x ∈ E ∧ c (x, y) = a} ∂μ
      = (μ.prod μ) {p : Ω × Ω | p.1 ∈ E ∧ c p = a} := (Measure.prod_apply_symm hs).symm
  rw [h1, Measure.prod_apply hs]
  have h2 : ∀ x, μ (Prod.mk x ⁻¹' {p : Ω × Ω | p.1 ∈ E ∧ c p = a})
      = E.indicator (fun x => μ {y | c (x, y) = a}) x := by
    intro x
    by_cases hx : x ∈ E
    · simp [preimage, hx]
    · simp [preimage, hx]
  simp_rw [h2]
  rw [lintegral_indicator hE]
  have h3 : ∫⁻ x in E, μ {y | c (x, y) = a} ∂μ = ∫⁻ _ in E, (1 / 6 : ℝ≥0∞) ∂μ := by
    refine setLIntegral_congr_fun_ae hE ?_
    filter_upwards [hBr] with x hx _ using hx a
  rw [h3, setLIntegral_const, one_div, mul_comm, ENNReal.div_eq_inv_mul, mul_comm]

/-- **Coverage has mass** (paper Lemma 3.5).  Let `E` be a set of rows of positive measure and `a`
a colour.  The set of columns `y` that have colour `a` on a part of `E` of positive measure has
measure at least `1/6`.  The bound does not depend on `μ E`. -/
theorem coverage_has_mass (hc : Measurable c) (hBr : RowBalanced μ c)
    {E : Set Ω} (hE : MeasurableSet E) (hpos : 0 < μ E) (a : Fin 6) :
    1 / 6 ≤ μ {y | 0 < μ {x | x ∈ E ∧ c (x, y) = a}} := by
  have hs := measurableSet_colour hc hE a
  set X : Ω → ℝ≥0∞ := fun y => μ {x | x ∈ E ∧ c (x, y) = a} with hX
  have hXmeas : Measurable X := measurable_measure_prodMk_right hs
  set A : Set Ω := {y | 0 < X y} with hA
  have hAmeas : MeasurableSet A := measurableSet_lt measurable_const hXmeas
  -- `X ≤ μ E` on `A` and `X = 0` outside `A`
  have hle : ∀ y, X y ≤ A.indicator (fun _ => μ E) y := by
    intro y
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy]
      exact measure_mono fun x hx => hx.1
    · rw [indicator_of_notMem hy]
      exact not_lt.mp hy
  have hint : μ E / 6 ≤ μ E * μ A := by
    calc μ E / 6 = ∫⁻ y, X y ∂μ := (lintegral_measure_colour hc hBr hE a).symm
      _ ≤ ∫⁻ y, A.indicator (fun _ => μ E) y ∂μ := lintegral_mono hle
      _ = μ E * μ A := lintegral_indicator_const hAmeas _
  -- divide by `μ E`
  have hfin : μ E ≠ ∞ := measure_ne_top μ E
  have h0 : μ E ≠ 0 := hpos.ne'
  have : μ E * (1 / 6) ≤ μ E * μ A := by
    simpa [div_eq_mul_inv] using hint
  exact (ENNReal.mul_le_mul_iff_right h0 hfin).mp this

/-! ### The mean part of the averaging lemma (paper Lemma 6.1 (i)) -/

/-- The class of the type `σ` of a tuple `P` of columns: the rows `x` with `c (x, P i) = σ i` for
all `i`. -/
def typeClass (c : Ω × Ω → Fin 6) {k : ℕ} (P : Fin k → Ω) (σ : Fin k → Fin 6) : Set Ω :=
  {x | ∀ i, c (x, P i) = σ i}

theorem measurableSet_typeClass (hc : Measurable c) {k : ℕ} (P : Fin k → Ω) (σ : Fin k → Fin 6) :
    MeasurableSet (typeClass c P σ) := by
  have : typeClass c P σ = ⋂ i, (fun x => c (x, P i)) ⁻¹' {σ i} := by
    ext x; simp [typeClass]
  rw [this]
  exact MeasurableSet.iInter fun i =>
    (hc.comp (measurable_id.prodMk measurable_const)) (measurableSet_singleton _)

/-- The linear statistic `G_P(w) = ∑_{σ,a} g(σ,a) ν_{(P,w)}(σ,a)` of a column `w`. -/
noncomputable def Gstat (μ : Measure Ω) (c : Ω × Ω → Fin 6) {k : ℕ} (P : Fin k → Ω)
    (g : (Fin k → Fin 6) → Fin 6 → ℝ) (w : Ω) : ℝ :=
  ∑ σ, ∑ a, g σ a * μ.real {x | x ∈ typeClass c P σ ∧ c (x, w) = a}

/-- Its mean `Ḡ_P = ∑_σ ν_P(σ) ḡ(σ)`, `ḡ(σ) = (1/6) ∑_a g(σ,a)`. -/
noncomputable def Gbar (μ : Measure Ω) (c : Ω × Ω → Fin 6) {k : ℕ} (P : Fin k → Ω)
    (g : (Fin k → Fin 6) → Fin 6 → ℝ) : ℝ :=
  ∑ σ, μ.real (typeClass c P σ) * ((1 / 6) * ∑ a, g σ a)

/-- Mean of one type mass: `∫ ν_{(P,w)}(σ,a) dμ(w) = ν_P(σ) / 6`. -/
theorem integral_real_colour (hc : Measurable c) (hBr : RowBalanced μ c)
    {E : Set Ω} (hE : MeasurableSet E) (a : Fin 6) :
    ∫ w, μ.real {x | x ∈ E ∧ c (x, w) = a} ∂μ = μ.real E / 6 := by
  have hs := measurableSet_colour hc hE a
  have hmeas : Measurable fun w => μ {x | x ∈ E ∧ c (x, w) = a} :=
    measurable_measure_prodMk_right hs
  have h1 : ∫ w, μ.real {x | x ∈ E ∧ c (x, w) = a} ∂μ
      = (∫⁻ w, μ {x | x ∈ E ∧ c (x, w) = a} ∂μ).toReal :=
    integral_toReal hmeas.aemeasurable (Filter.Eventually.of_forall fun w => measure_lt_top μ _)
  rw [h1, lintegral_measure_colour hc hBr hE a, ENNReal.toReal_div]
  rfl

theorem integrable_real_colour (hc : Measurable c) {E : Set Ω} (hE : MeasurableSet E)
    (a : Fin 6) : Integrable (fun w => μ.real {x | x ∈ E ∧ c (x, w) = a}) μ := by
  have hs := measurableSet_colour hc hE a
  have hmeas : Measurable fun w => μ {x | x ∈ E ∧ c (x, w) = a} :=
    measurable_measure_prodMk_right hs
  refine Integrable.of_bound (C := 1) hmeas.ennreal_toReal.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun w => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

/-- **Averaging lemma, mean part** (paper Lemma 6.1 (i)): `∫ G_P(w) dμ(w) = Ḡ_P`, for every tuple
`P` of columns (not only for almost every tuple) and every `g`. -/
theorem integral_Gstat (hc : Measurable c) (hBr : RowBalanced μ c) {k : ℕ} (P : Fin k → Ω)
    (g : (Fin k → Fin 6) → Fin 6 → ℝ) :
    ∫ w, Gstat μ c P g w ∂μ = Gbar μ c P g := by
  unfold Gstat Gbar
  rw [integral_finsetSum _]
  · refine Finset.sum_congr rfl fun σ _ => ?_
    rw [integral_finsetSum _]
    · have : ∀ a, ∫ w, g σ a * μ.real {x | x ∈ typeClass c P σ ∧ c (x, w) = a} ∂μ
          = g σ a * (μ.real (typeClass c P σ) / 6) := by
        intro a
        rw [integral_const_mul, integral_real_colour hc hBr (measurableSet_typeClass hc P σ) a]
      simp_rw [this]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    · intro a _
      exact (integrable_real_colour hc (measurableSet_typeClass hc P σ) a).const_mul _
  · intro σ _
    refine integrable_finsetSum _ fun a _ => ?_
    exact (integrable_real_colour hc (measurableSet_typeClass hc P σ) a).const_mul _

end Erdos811
