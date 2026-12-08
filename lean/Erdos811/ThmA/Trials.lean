/-
General lemmas on finite product measures used in Theorem A (`prover/proofs/TOP_v2.md`, Part A).
They are the Lean form of the "only facts about product measures used" (TOP_v2 A.1, (P1), (P2))
and of the Tonelli step of A.6 and A.7 ("given `y_I`, the `y_j`, `j ∉ I`, are i.i.d. uniform").

* `measurePreserving_comp_injective`: for an injective `e : κ → ι`, the map `y ↦ y ∘ e` pushes
  the product measure on `ι → α` to the product measure on `κ → α` (marginals of a product);
* `trials`: independent trials, see the docstring;
* `tendsto_pow_mul_pow_sub`: `C · m^k · r^(m−d) → 0` for `0 < r < 1`.

Nothing here mentions colourings or graphons.
-/
import Mathlib

open MeasureTheory Set Filter Topology
open scoped unitInterval ENNReal

namespace Erdos811.ThmA

/-- Marginals of a finite product of copies of a probability measure: for an injective map
`e : κ → ι` of index types, `y ↦ y ∘ e` is measure preserving.  (TOP_v2 A.1: "for a finite `I`
the map `y ↦ y_I` pushes ℙ to `Leb^I`".) -/
theorem measurePreserving_comp_injective {ι κ α : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {e : κ → ι}
    (he : Function.Injective e) :
    MeasurePreserving (fun y : ι → α => y ∘ e) (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  classical
  have hm : Measurable (fun y : ι → α => y ∘ e) :=
    Measurable.of_eval fun k => measurable_pi_apply (e k)
  refine ⟨hm, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun y : ι → α => y ∘ e) ⁻¹' (Set.pi univ s) =
      Set.pi univ (Function.extend e s fun _ => univ) := by
    ext y
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_imp_iff, Function.comp_apply]
    constructor
    · intro h j
      by_cases hj : ∃ k, e k = j
      · obtain ⟨k, rfl⟩ := hj
        rw [he.extend_apply]
        exact h k
      · rw [Function.extend_apply' _ _ _ hj]
        trivial
    · intro h k
      have := h (e k)
      rwa [he.extend_apply] at this
  rw [hpre, Measure.pi_pi]
  symm
  refine Fintype.prod_of_injective e he _ _ (fun j hj => ?_) (fun k => ?_)
  · rw [Function.extend_apply' _ _ _ (by simpa using hj)]
    exact measure_univ
  · rw [he.extend_apply]

/-- The same for `volume`. -/
theorem volume_preserving_comp_injective {ι κ α : Type*} [Fintype ι] [Fintype κ]
    [MeasureSpace α] [IsProbabilityMeasure (volume : Measure α)] {e : κ → ι}
    (he : Function.Injective e) :
    MeasurePreserving (fun y : ι → α => y ∘ e) volume volume :=
  measurePreserving_comp_injective volume he

/-- **Independent trials.**  Let `S` be a set of coordinates and, for every `y : ι → I`, let
`Φ y ⊆ I` be a set that depends on `y` only through the coordinates in `S`, jointly measurable in
`(y, t)`, with `volume (Φ y) ≤ c` for every `y`.  Then the event "every coordinate `y j`, `j ∉ S`,
lies in `Φ y`" has probability at most `c ^ (card ι − card S)`.

This is the Tonelli step of TOP_v2 A.6 and A.7 (`ℙ(F_m) = ∫ (Leb{…})^{m−k} dy_I`): the coordinates
`y j`, `j ∉ S`, are independent of `y|_S` and of each other, and uniform. -/
theorem trials {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) (Φ : (ι → I) → Set I)
    (hdep : ∀ y y' : ι → I, (∀ j ∈ S, y j = y' j) → Φ y = Φ y')
    (hmeas : MeasurableSet {p : (ι → I) × I | p.2 ∈ Φ p.1})
    (c : ℝ≥0∞) (hc : ∀ y, volume (Φ y) ≤ c) :
    volume {y : ι → I | ∀ j, j ∉ S → y j ∈ Φ y} ≤ c ^ (Fintype.card ι - S.card) := by
  classical
  let p : ι → Prop := fun j => j ∈ S
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => I) p
  have he := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => (volume : Measure I)) p
  let ext : ({j // p j} → I) → (ι → I) := fun u j => if h : j ∈ S then u ⟨j, h⟩ else 0
  have hext : Measurable ext := by
    refine Measurable.of_eval fun j => ?_
    by_cases h : j ∈ S
    · have : (fun u : {j // p j} → I => ext u j) = fun u => u ⟨j, h⟩ := by
        funext u; simp [ext, h]
      rw [this]
      exact measurable_pi_apply _
    · have : (fun u : {j // p j} → I => ext u j) = fun _ => 0 := by
        funext u; simp [ext, h]
      rw [this]
      exact measurable_const
  let T : Set (({j // p j} → I) × ({j // ¬ p j} → I)) :=
    {q | ∀ j : {j // ¬ p j}, q.2 j ∈ Φ (ext q.1)}
  have hT : MeasurableSet T := by
    have hTeq : T = ⋂ j : {j // ¬ p j},
        (fun q : ({j // p j} → I) × ({j // ¬ p j} → I) => (ext q.1, q.2 j)) ⁻¹'
          {p | p.2 ∈ Φ p.1} := by
      ext q; simp [T]
    rw [hTeq]
    exact MeasurableSet.iInter fun j => hmeas.preimage
      ((hext.comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd))
  have hpre : {y : ι → I | ∀ j, j ∉ S → y j ∈ Φ y} = e ⁻¹' T := by
    ext y
    have hΦ : Φ (ext (e y).1) = Φ y := by
      refine hdep _ _ fun j hj => ?_
      simp only [ext, hj, dite_true]
      rfl
    change (∀ j, j ∉ S → y j ∈ Φ y) ↔ ∀ j : {j // ¬ p j}, (e y).2 j ∈ Φ (ext (e y).1)
    rw [hΦ]
    constructor
    · intro h j
      exact h j.1 j.2
    · intro h j hj
      exact h ⟨j, hj⟩
  rw [hpre, volume_pi, he.measure_preimage hT.nullMeasurableSet, Measure.prod_apply hT]
  have hsec : ∀ u, Prod.mk u ⁻¹' T = Set.pi univ fun _ : {j // ¬ p j} => Φ (ext u) := by
    intro u
    ext v; simp [T]
  have hcard : Fintype.card {j // ¬ p j} = Fintype.card ι - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have hle : ∀ u : {j // p j} → I, (Measure.pi fun _ : {j // ¬ p j} => (volume : Measure I)) (Prod.mk u ⁻¹' T)
      ≤ c ^ (Fintype.card ι - S.card) := by
    intro u
    rw [hsec, Measure.pi_pi]
    simp only [Finset.prod_const, Finset.card_univ]
    rw [hcard]
    exact pow_le_pow_left' (hc _) _
  refine (lintegral_mono hle).trans ?_
  simp

/-- `trials` for real numbers. -/
theorem trials_real {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) (Φ : (ι → I) → Set I)
    (hdep : ∀ y y' : ι → I, (∀ j ∈ S, y j = y' j) → Φ y = Φ y')
    (hmeas : MeasurableSet {p : (ι → I) × I | p.2 ∈ Φ p.1})
    (c : ℝ) (hc0 : 0 ≤ c) (hc : ∀ y, volume.real (Φ y) ≤ c) :
    volume.real {y : ι → I | ∀ j, j ∉ S → y j ∈ Φ y} ≤ c ^ (Fintype.card ι - S.card) := by
  have h := trials S Φ hdep hmeas (ENNReal.ofReal c) fun y => by
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (hc y)
  rw [← ENNReal.ofReal_pow hc0] at h
  exact ENNReal.toReal_le_of_le_ofReal (pow_nonneg hc0 _) h

/-- `C · m^k · r^(m−d) → 0` for `0 < r < 1` (truncated subtraction in the exponent). -/
theorem tendsto_pow_mul_pow_sub (C : ℝ) (k d : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun m : ℕ => C * (m : ℝ) ^ k * r ^ (m - d)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun m : ℕ => (C / r ^ d) * ((m : ℝ) ^ k * r ^ m)) atTop (𝓝 0) := by
    have := (tendsto_pow_const_mul_const_pow_of_abs_lt_one k
      (show |r| < 1 by rw [abs_of_pos hr0]; exact hr1)).const_mul (C / r ^ d)
    simpa using this
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop d] with m hm
  rw [pow_sub₀ _ hr0.ne' hm]
  field_simp

end Erdos811.ThmA
