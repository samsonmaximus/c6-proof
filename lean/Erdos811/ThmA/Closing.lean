/-
TOP_v2 A.9: the closing step (Lemma A.9 and Theorem F′), in the "weak law" form explained in
`lean/CORE_PLAN.md` §1.1.

* `dSame G B (y, y′) = δ_B(y, y′)`, `dOpp G B (y, y′) = 1 − δ_B(y, y′)` (as integrals over `ξ`);
  `AB G B = {(y, y*) : δ_B(y, y*) ∈ {0,1}}`, the set `A_B` of the source (with the coordinates in
  the order `(y, y*)`); `secMeas G B y* = Leb((A_B)_{y*})`;
* `lemma_A9_same`, `lemma_A9_opp`: Lemma A.9;
* `mem_AB_of_split`: Step 1 of Theorem F′ for one sample: if `fam G y` is split, then for some
  3-set `B`, `(y_j, y_{j₀}) ∈ A_B` for all `j ≠ j₀` (uses (T3));
* `volume_EB_le`: `ℙ{y : (y_j, y_{j₀}) ∈ A_B for all j ≠ j₀} ≤ Leb{φ_B > c} + c^{m−1}` (Step 2);
* `exists_full_section`: if the sample is split with probability `> 3/4` for arbitrarily large
  `m`, some 3-set `B` and some column `y*` have `Leb((A_B)_{y*}) = 1` (Step 2);
* `isSplit_of_full_section`: Steps 3–5;
* `isSplit_of_samples`: the closing theorem.

Difference to the source.  Theorem F′ assumes "almost surely, `J_m(y)` is split for all large `m`"
on the infinite product; here the hypothesis is `∀ M, ∃ m ≥ M, ℙ_m{y : fam G y not split} < 1/4`
for the finite samples with `m + 1` columns.  Steps 1–2 are changed accordingly: the pigeonhole
over infinitely many `m` and the limit `ℙ(E_B) = lim ∫ Leb((A_B)_{y_1})^{m−1} dy_1` are replaced by
the estimate `volume_EB_le` and continuity from above of `Leb` along `{φ_B > 1 − 1/(n+1)}`.
Steps 3–5 follow the source.
-/
import Erdos811.ThmA.Sample
import Erdos811.ThmA.Trials
import Erdos811.Top.Sanity

open Finset MeasureTheory Filter Topology
open scoped unitInterval

namespace Erdos811.ThmA

variable (G : ColourGraphon)

/-! ### `δ_B`, `A_B` -/

/-- TOP_v2 (T3): `δ_B(y, y′) := ∫ [W_B(ξ,y)(1 − W_B(ξ,y′)) + (1 − W_B(ξ,y)) W_B(ξ,y′)] dξ`. -/
noncomputable def dSame (B : Finset (Fin 6)) (p : I × I) : ℝ :=
  ∫ ξ : I, (WS G B (ξ, p.1) * (1 - WS G B (ξ, p.2)) + (1 - WS G B (ξ, p.1)) * WS G B (ξ, p.2))

/-- `1 − δ_B(y, y′) = ∫ [W_B(ξ,y) W_B(ξ,y′) + (1 − W_B(ξ,y))(1 − W_B(ξ,y′))] dξ`. -/
noncomputable def dOpp (B : Finset (Fin 6)) (p : I × I) : ℝ :=
  ∫ ξ : I, (WS G B (ξ, p.1) * WS G B (ξ, p.2) + (1 - WS G B (ξ, p.1)) * (1 - WS G B (ξ, p.2)))

/-- TOP_v2 A.9: `A_B := {(y_1, y) : δ_B(y, y_1) ∈ {0,1}}`; here a pair is `(y, y_1)`. -/
def AB (B : Finset (Fin 6)) : Set (I × I) := {p | dSame G B p = 0 ∨ dOpp G B p = 0}

theorem measurable_dSame (B : Finset (Fin 6)) : Measurable (dSame G B) := by
  have h1 : Measurable fun r : (I × I) × I => WS G B (r.2, r.1.1) :=
    (measurable_WS G B).comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
  have h2 : Measurable fun r : (I × I) × I => WS G B (r.2, r.1.2) :=
    (measurable_WS G B).comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hF : Measurable fun r : (I × I) × I => WS G B (r.2, r.1.1) * (1 - WS G B (r.2, r.1.2)) +
      (1 - WS G B (r.2, r.1.1)) * WS G B (r.2, r.1.2) :=
    (h1.mul (measurable_const.sub h2)).add ((measurable_const.sub h1).mul h2)
  exact hF.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_dOpp (B : Finset (Fin 6)) : Measurable (dOpp G B) := by
  have h1 : Measurable fun r : (I × I) × I => WS G B (r.2, r.1.1) :=
    (measurable_WS G B).comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
  have h2 : Measurable fun r : (I × I) × I => WS G B (r.2, r.1.2) :=
    (measurable_WS G B).comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hF : Measurable fun r : (I × I) × I => WS G B (r.2, r.1.1) * WS G B (r.2, r.1.2) +
      (1 - WS G B (r.2, r.1.1)) * (1 - WS G B (r.2, r.1.2)) :=
    (h1.mul h2).add ((measurable_const.sub h1).mul (measurable_const.sub h2))
  exact hF.stronglyMeasurable.integral_prod_right'.measurable

theorem measurableSet_AB (B : Finset (Fin 6)) : MeasurableSet (AB G B) :=
  (measurableSet_eq_fun (measurable_dSame G B) measurable_const).union
    (measurableSet_eq_fun (measurable_dOpp G B) measurable_const)

/-- `φ_B(y*) = Leb((A_B)_{y*}) = Leb{y : (y, y*) ∈ A_B}`. -/
noncomputable def secMeas (B : Finset (Fin 6)) (t : I) : ℝ :=
  (volume : Measure I).real {s : I | (s, t) ∈ AB G B}

theorem measurable_secMeas (B : Finset (Fin 6)) : Measurable (secMeas G B) :=
  (measurable_measure_prodMk_right (μ := (volume : Measure I)) (measurableSet_AB G B)).ennreal_toReal

theorem measurableSet_section (B : Finset (Fin 6)) (t : I) :
    MeasurableSet {s : I | (s, t) ∈ AB G B} :=
  (measurableSet_AB G B).preimage (measurable_id.prodMk measurable_const)

variable {G}

section Sum

variable (hsum : ∀ p, ∑ c, G.W c p = 1)
include hsum

omit hsum in
theorem measurable_WS_left (B : Finset (Fin 6)) (t : I) :
    Measurable fun ξ : I => WS G B (ξ, t) :=
  (measurable_WS G B).comp (measurable_id.prodMk measurable_const)

theorem integrable_WS_mul (B B' : Finset (Fin 6)) (s t : I) :
    Integrable fun ξ : I => WS G B (ξ, s) * WS G B' (ξ, t) :=
  integrable_of_unit ((measurable_WS_left B s).mul (measurable_WS_left B' t))
    (fun _ => mul_nonneg (WS_nonneg G _ _) (WS_nonneg G _ _))
    (fun _ => (mul_le_of_le_one_left (WS_nonneg G _ _) (WS_le_one hsum _ _)).trans
      (WS_le_one hsum _ _))

/-- `δ_B + (1 − δ_B) = 1`: the two integrals `dSame` and `dOpp` add up to 1 (TOP_v2 (T3): "the
four products sum to 1").  Not used in the proof; it justifies reading `dOpp` as `1 − δ_B`. -/
theorem dSame_add_dOpp (B : Finset (Fin 6)) (p : I × I) : dSame G B p + dOpp G B p = 1 := by
  unfold dSame dOpp
  have e1 : ∀ ξ : I, WS G B (ξ, p.1) * (1 - WS G B (ξ, p.2)) +
      (1 - WS G B (ξ, p.1)) * WS G B (ξ, p.2) =
      WS G B (ξ, p.1) * WS G Bᶜ (ξ, p.2) + WS G Bᶜ (ξ, p.1) * WS G B (ξ, p.2) := fun ξ => by
    rw [WS_compl hsum, WS_compl hsum]
  have e2 : ∀ ξ : I, WS G B (ξ, p.1) * WS G B (ξ, p.2) +
      (1 - WS G B (ξ, p.1)) * (1 - WS G B (ξ, p.2)) =
      WS G B (ξ, p.1) * WS G B (ξ, p.2) + WS G Bᶜ (ξ, p.1) * WS G Bᶜ (ξ, p.2) := fun ξ => by
    rw [WS_compl hsum, WS_compl hsum]
  simp only [e1, e2]
  have i1 : Integrable fun ξ : I => WS G B (ξ, p.1) * WS G Bᶜ (ξ, p.2) +
      WS G Bᶜ (ξ, p.1) * WS G B (ξ, p.2) :=
    (integrable_WS_mul hsum _ _ _ _).add (integrable_WS_mul hsum _ _ _ _)
  have i2 : Integrable fun ξ : I => WS G B (ξ, p.1) * WS G B (ξ, p.2) +
      WS G Bᶜ (ξ, p.1) * WS G Bᶜ (ξ, p.2) :=
    (integrable_WS_mul hsum _ _ _ _).add (integrable_WS_mul hsum _ _ _ _)
  rw [← integral_add i1 i2]
  have e3 : ∀ ξ : I, WS G B (ξ, p.1) * WS G Bᶜ (ξ, p.2) + WS G Bᶜ (ξ, p.1) * WS G B (ξ, p.2) +
      (WS G B (ξ, p.1) * WS G B (ξ, p.2) + WS G Bᶜ (ξ, p.1) * WS G Bᶜ (ξ, p.2)) = 1 := fun ξ => by
    rw [WS_compl hsum, WS_compl hsum]
    ring
  simp only [e3, integral_const, probReal_univ, smul_eq_mul, mul_one]

/-! ### Lemma A.9 -/

/-- TOP_v2 Lemma A.9, first case: "If `δ_B(y, y*) = 0`, then for a.e. ξ: `W_B(ξ,y*) ∈ {0,1}` and
`W_B(ξ,y) = W_B(ξ,y*)`." -/
theorem lemma_A9_same (B : Finset (Fin 6)) (s t : I) (h : dSame G B (s, t) = 0) :
    ∀ᵐ ξ : I, (WS G B (ξ, t) = 0 ∨ WS G B (ξ, t) = 1) ∧ WS G B (ξ, s) = WS G B (ξ, t) := by
  have hnn : ∀ ξ : I, 0 ≤ WS G B (ξ, s) * (1 - WS G B (ξ, t)) +
      (1 - WS G B (ξ, s)) * WS G B (ξ, t) := fun ξ =>
    add_nonneg (mul_nonneg (WS_nonneg G _ _) (sub_nonneg.mpr (WS_le_one hsum _ _)))
      (mul_nonneg (sub_nonneg.mpr (WS_le_one hsum _ _)) (WS_nonneg G _ _))
  have hint : Integrable fun ξ : I => WS G B (ξ, s) * (1 - WS G B (ξ, t)) +
      (1 - WS G B (ξ, s)) * WS G B (ξ, t) := by
    have e : ∀ ξ : I, WS G B (ξ, s) * (1 - WS G B (ξ, t)) + (1 - WS G B (ξ, s)) * WS G B (ξ, t) =
        WS G B (ξ, s) * WS G Bᶜ (ξ, t) + WS G Bᶜ (ξ, s) * WS G B (ξ, t) := fun ξ => by
      rw [WS_compl hsum, WS_compl hsum]
    simp only [e]
    exact (integrable_WS_mul hsum _ _ _ _).add (integrable_WS_mul hsum _ _ _ _)
  have hae := (integral_eq_zero_iff_of_nonneg hnn hint).mp h
  filter_upwards [hae] with ξ hξ
  have hu0 := WS_nonneg G B (ξ, s)
  have hu1 := WS_le_one hsum B (ξ, s)
  have hv0 := WS_nonneg G B (ξ, t)
  have hv1 := WS_le_one hsum B (ξ, t)
  have hξ' : WS G B (ξ, s) * (1 - WS G B (ξ, t)) + (1 - WS G B (ξ, s)) * WS G B (ξ, t) = 0 := hξ
  have e1 : WS G B (ξ, s) * (1 - WS G B (ξ, t)) = 0 :=
    le_antisymm (by nlinarith [mul_nonneg (sub_nonneg.mpr hu1) hv0])
      (mul_nonneg hu0 (sub_nonneg.mpr hv1))
  have e2 : (1 - WS G B (ξ, s)) * WS G B (ξ, t) = 0 := by linarith
  rcases mul_eq_zero.mp e1 with hu | hv <;> rcases mul_eq_zero.mp e2 with hu' | hv'
  · exfalso; linarith
  · exact ⟨Or.inl hv', by rw [hu, hv']⟩
  · exact ⟨Or.inr (by linarith), by linarith⟩
  · exfalso; linarith

/-- TOP_v2 Lemma A.9, second case: "If `δ_B(y, y*) = 1`, then for a.e. ξ: `W_B(ξ,y*) ∈ {0,1}` and
`W_B(ξ,y) = 1 − W_B(ξ,y*)`." -/
theorem lemma_A9_opp (B : Finset (Fin 6)) (s t : I) (h : dOpp G B (s, t) = 0) :
    ∀ᵐ ξ : I, (WS G B (ξ, t) = 0 ∨ WS G B (ξ, t) = 1) ∧ WS G B (ξ, s) = 1 - WS G B (ξ, t) := by
  have hnn : ∀ ξ : I, 0 ≤ WS G B (ξ, s) * WS G B (ξ, t) +
      (1 - WS G B (ξ, s)) * (1 - WS G B (ξ, t)) := fun ξ =>
    add_nonneg (mul_nonneg (WS_nonneg G _ _) (WS_nonneg G _ _))
      (mul_nonneg (sub_nonneg.mpr (WS_le_one hsum _ _)) (sub_nonneg.mpr (WS_le_one hsum _ _)))
  have hint : Integrable fun ξ : I => WS G B (ξ, s) * WS G B (ξ, t) +
      (1 - WS G B (ξ, s)) * (1 - WS G B (ξ, t)) := by
    have e : ∀ ξ : I, WS G B (ξ, s) * WS G B (ξ, t) + (1 - WS G B (ξ, s)) * (1 - WS G B (ξ, t)) =
        WS G B (ξ, s) * WS G B (ξ, t) + WS G Bᶜ (ξ, s) * WS G Bᶜ (ξ, t) := fun ξ => by
      rw [WS_compl hsum, WS_compl hsum]
    simp only [e]
    exact (integrable_WS_mul hsum _ _ _ _).add (integrable_WS_mul hsum _ _ _ _)
  have hae := (integral_eq_zero_iff_of_nonneg hnn hint).mp h
  filter_upwards [hae] with ξ hξ
  have hu0 := WS_nonneg G B (ξ, s)
  have hu1 := WS_le_one hsum B (ξ, s)
  have hv0 := WS_nonneg G B (ξ, t)
  have hv1 := WS_le_one hsum B (ξ, t)
  have hξ' : WS G B (ξ, s) * WS G B (ξ, t) + (1 - WS G B (ξ, s)) * (1 - WS G B (ξ, t)) = 0 := hξ
  have e1 : WS G B (ξ, s) * WS G B (ξ, t) = 0 :=
    le_antisymm (by nlinarith [mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr hv1)])
      (mul_nonneg hu0 hv0)
  have e2 : (1 - WS G B (ξ, s)) * (1 - WS G B (ξ, t)) = 0 := by linarith
  rcases mul_eq_zero.mp e1 with hu | hv <;> rcases mul_eq_zero.mp e2 with hu' | hv'
  · exfalso; linarith
  · exact ⟨Or.inr (by linarith), by linarith⟩
  · exact ⟨Or.inl hv, by linarith⟩
  · exfalso; linarith

/-! ### Step 1 for one sample -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If almost every row satisfies `P`, and no row with `w_j ∈ B₁`, `w_{j₀} ∈ B₂` satisfies `P`,
then `∫ W_{B₁}(ξ, y_j) W_{B₂}(ξ, y_{j₀}) dξ = 0` (the mass of that set of rows, by (T2)). -/
theorem integral_pair_eq_zero (y : ι → I) {j j₀ : ι} (hj : j ≠ j₀) {P : Row ι → Prop}
    (hP : ∀ᵐ x ∂(volume : Measure (Row ι)), P x) (B₁ B₂ : Finset (Fin 6))
    (hcontra : ∀ x, word G y j x ∈ B₁ → word G y j₀ x ∈ B₂ → ¬ P x) :
    ∫ ξ : I, WS G B₁ (ξ, y j) * WS G B₂ (ξ, y j₀) = 0 := by
  rw [← measureReal_word_mem_pair hsum y hj B₁ B₂, measureReal_def]
  have h0 : (volume : Measure (Row ι)) {x | word G y j x ∈ B₁ ∧ word G y j₀ x ∈ B₂} = 0 :=
    measure_mono_null (fun x hx => hcontra x hx.1 hx.2) (ae_iff.mp hP)
  rw [h0]
  rfl

/-- TOP_v2 A.9, Step 1 of Theorem F′, for one sample: if `fam G y` is split with the 3-set `B`,
then `δ_B(y_j, y_{j₀}) ∈ {0,1}` for every `j ≠ j₀`.  ("By (T3) this says […]".)  No balance is
used (erratum 3). -/
theorem mem_AB_of_split (y : ι → I) (j₀ : ι)
    (h : IsSplitFamily (volume : Measure (Row ι)) (fam G y)) :
    ∃ B : Finset (Fin 6), B.card = 3 ∧ ∀ j, j ≠ j₀ → (y j, y j₀) ∈ AB G B := by
  obtain ⟨R, B, -, hB, hJ⟩ := h
  refine ⟨B, hB, fun j hj => ?_⟩
  have hsame_or : (∀ᵐ x ∂(volume : Measure (Row ι)), (word G y j x ∈ B ↔ word G y j₀ x ∈ B)) ∨
      (∀ᵐ x ∂(volume : Measure (Row ι)), ¬ (word G y j x ∈ B ↔ word G y j₀ x ∈ B)) := by
    rcases hJ _ ⟨j, rfl⟩ with h1 | h1 <;> rcases hJ _ ⟨j₀, rfl⟩ with h2 | h2
    · left
      filter_upwards [h1.mem_iff, h2.mem_iff] with x hx1 hx2
      exact hx1.trans hx2.symm
    · right
      filter_upwards [h1.mem_iff, h2.mem_iff] with x hx1 hx2
      simp only [Set.mem_preimage, Finset.mem_coe, Set.mem_compl_iff] at hx1 hx2
      tauto
    · right
      filter_upwards [h1.mem_iff, h2.mem_iff] with x hx1 hx2
      simp only [Set.mem_preimage, Finset.mem_coe, Set.mem_compl_iff] at hx1 hx2
      tauto
    · left
      filter_upwards [h1.mem_iff, h2.mem_iff] with x hx1 hx2
      simp only [Set.mem_preimage, Finset.mem_coe, Set.mem_compl_iff] at hx1 hx2
      tauto
  rcases hsame_or with hP | hP
  · left
    have e1 := integral_pair_eq_zero hsum y hj hP B Bᶜ
      (fun x h1 h2 hx => (Finset.mem_compl.mp h2) (hx.mp h1))
    have e2 := integral_pair_eq_zero hsum y hj hP Bᶜ B
      (fun x h1 h2 hx => (Finset.mem_compl.mp h1) (hx.mpr h2))
    unfold dSame
    have e : ∀ ξ : I, WS G B (ξ, y j) * (1 - WS G B (ξ, y j₀)) +
        (1 - WS G B (ξ, y j)) * WS G B (ξ, y j₀) =
        WS G B (ξ, y j) * WS G Bᶜ (ξ, y j₀) + WS G Bᶜ (ξ, y j) * WS G B (ξ, y j₀) := fun ξ => by
      rw [WS_compl hsum, WS_compl hsum]
    simp only [e]
    rw [integral_add (integrable_WS_mul hsum _ _ _ _) (integrable_WS_mul hsum _ _ _ _), e1, e2,
      add_zero]
  · right
    have e1 := integral_pair_eq_zero hsum y hj hP B B
      (fun x h1 h2 hx => hx ⟨fun _ => h2, fun _ => h1⟩)
    have e2 := integral_pair_eq_zero hsum y hj hP Bᶜ Bᶜ
      (fun x h1 h2 hx => hx ⟨fun h => absurd h (Finset.mem_compl.mp h1),
        fun h => absurd h (Finset.mem_compl.mp h2)⟩)
    unfold dOpp
    have e : ∀ ξ : I, WS G B (ξ, y j) * WS G B (ξ, y j₀) +
        (1 - WS G B (ξ, y j)) * (1 - WS G B (ξ, y j₀)) =
        WS G B (ξ, y j) * WS G B (ξ, y j₀) + WS G Bᶜ (ξ, y j) * WS G Bᶜ (ξ, y j₀) := fun ξ => by
      rw [WS_compl hsum, WS_compl hsum]
    simp only [e]
    rw [integral_add (integrable_WS_mul hsum _ _ _ _) (integrable_WS_mul hsum _ _ _ _), e1, e2,
      add_zero]

omit hsum in
/-- TOP_v2 A.9, Step 2 (the estimate that replaces "`ℙ(E_{B,m}) = ∫ Leb((A_B)_{y_1})^{m−1} dy_1`"):
for every `c ≥ 0`,
`ℙ{y : (y_j, y_{j₀}) ∈ A_B for all j ≠ j₀} ≤ Leb{t : φ_B(t) > c} + c^{m−1}`, `m = card ι`. -/
theorem volume_EB_le (B : Finset (Fin 6)) (j₀ : ι) {c : ℝ} (hc0 : 0 ≤ c) :
    (volume : Measure (ι → I)).real {y | ∀ j, j ≠ j₀ → (y j, y j₀) ∈ AB G B} ≤
      (volume : Measure I).real {t : I | c < secMeas G B t} + c ^ (Fintype.card ι - 1) := by
  have hsub : {y : ι → I | ∀ j, j ≠ j₀ → (y j, y j₀) ∈ AB G B} ⊆
      (Function.eval j₀) ⁻¹' {t : I | c < secMeas G B t} ∪
      {y : ι → I | ∀ j, j ∉ ({j₀} : Finset ι) →
        y j ∈ {s : I | secMeas G B (y j₀) ≤ c ∧ (s, y j₀) ∈ AB G B}} := by
    intro y hy
    by_cases hlt : c < secMeas G B (y j₀)
    · exact Or.inl hlt
    · refine Or.inr fun j hj => ⟨not_lt.mp hlt, hy j ?_⟩
      simpa using hj
  refine le_trans (measureReal_mono hsub (measure_ne_top _ _)) ?_
  refine le_trans (measureReal_union_le _ _) (add_le_add ?_ ?_)
  · have hms : MeasurableSet {t : I | c < secMeas G B t} :=
      measurableSet_lt measurable_const (measurable_secMeas G B)
    exact ((measurePreserving_eval (fun _ : ι => (volume : Measure I)) j₀).measureReal_preimage
      hms.nullMeasurableSet).le
  · have key := trials_real ({j₀} : Finset ι)
      (fun y => {s : I | secMeas G B (y j₀) ≤ c ∧ (s, y j₀) ∈ AB G B})
      (fun y y' hyy' => by rw [hyy' j₀ (Finset.mem_singleton_self j₀)])
      (by
        have h1 : MeasurableSet {q : (ι → I) × I | secMeas G B (q.1 j₀) ≤ c} :=
          measurableSet_le ((measurable_secMeas G B).comp
            ((measurable_pi_apply j₀).comp measurable_fst)) measurable_const
        have h2 : MeasurableSet {q : (ι → I) × I | (q.2, q.1 j₀) ∈ AB G B} :=
          (measurableSet_AB G B).preimage
            (measurable_snd.prodMk ((measurable_pi_apply j₀).comp measurable_fst))
        exact h1.inter h2)
      c hc0
      (fun y => by
        by_cases hle : secMeas G B (y j₀) ≤ c
        · refine le_trans (measureReal_mono (fun s hs => ?_) (measure_ne_top _ _)) hle
          exact hs.2
        · have : {s : I | secMeas G B (y j₀) ≤ c ∧ (s, y j₀) ∈ AB G B} = ∅ := by
            ext s
            simp [hle]
          rw [this, measureReal_empty]
          exact hc0)
    simpa using key

/-! ### Step 2: a class `B` and a column `y*` with a full section -/

/-- TOP_v2 A.9, Step 2 of Theorem F′ (weak form).  If, for arbitrarily large `m`, the sample with
`m + 1` columns is split with probability more than `3/4`, then there are a 3-set `B` and a column
`t = y*` with `Leb((A_B)_{y*}) = 1`. -/
theorem exists_full_section
    (hsamples : ∀ M : ℕ, ∃ m ≥ M, (volume : Measure (Fin (m + 1) → I)).real
      {y | ¬ IsSplitFamily (volume : Measure (Row (Fin (m + 1)))) (fam G y)} < 1 / 4) :
    ∃ B : Finset (Fin 6), B.card = 3 ∧ ∃ t : I, secMeas G B t = 1 := by
  by_contra hcon
  have hlt : ∀ B : Finset (Fin 6), B.card = 3 → ∀ t : I, secMeas G B t < 1 := by
    intro B hB t
    refine lt_of_le_of_ne measureReal_le_one fun h => hcon ⟨B, hB, t, h⟩
  -- for every class a threshold `c_B < 1` exceeded with probability at most `1/256`
  have hthr : ∀ B : Finset (Fin 6), ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
      (B.card = 3 → (volume : Measure I).real {t : I | c < secMeas G B t} ≤ 1 / 256) := by
    intro B
    by_cases hB : B.card = 3
    · let S : ℕ → Set I := fun n => {t : I | 1 - 1 / ((n : ℝ) + 1) < secMeas G B t}
      have hSm : ∀ n, MeasurableSet (S n) := fun n =>
        measurableSet_lt measurable_const (measurable_secMeas G B)
      have hanti : Antitone S := by
        intro n n' hnn' t ht
        have h1 : (1 : ℝ) / ((n' : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
          apply one_div_le_one_div_of_le (by positivity)
          have : (n : ℝ) ≤ n' := by exact_mod_cast hnn'
          linarith
        have ht' : 1 - 1 / ((n' : ℝ) + 1) < secMeas G B t := ht
        change 1 - 1 / ((n : ℝ) + 1) < secMeas G B t
        linarith
      have hinter : ⋂ n, S n = ∅ := by
        ext t
        simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (hlt B hB t))
        refine ⟨n, fun ht => ?_⟩
        have ht' : 1 - 1 / ((n : ℝ) + 1) < secMeas G B t := ht
        linarith
      have htend := tendsto_measure_iInter_atTop (μ := (volume : Measure I))
        (fun n => (hSm n).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
      rw [hinter, measure_empty] at htend
      have hev := (tendsto_order.1 htend).2 (ENNReal.ofReal (1 / 256)) (by norm_num)
      obtain ⟨n, hn⟩ := hev.exists
      refine ⟨1 - 1 / ((n : ℝ) + 1), ?_, ?_, fun _ => ?_⟩
      · have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith
        linarith
      · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      · exact (ENNReal.toReal_lt_of_lt_ofReal hn).le
    · exact ⟨0, le_rfl, zero_lt_one, fun h => absurd h hB⟩
  choose cB hcB0 hcB1 hcB using hthr
  obtain ⟨B₀, -, hB₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset (Fin 6))) cB
    ⟨∅, Finset.mem_univ _⟩
  set c : ℝ := cB B₀ with hc_def
  have hc1 : c < 1 := hcB1 B₀
  have hc0 : 0 ≤ c := hcB0 B₀
  have hcle : ∀ B, cB B ≤ c := fun B => hB₀ B (Finset.mem_univ B)
  -- choose `m` large
  have hpow : Tendsto (fun m : ℕ => 64 * c ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).const_mul 64
  obtain ⟨M, hM⟩ := (hpow.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))).exists_forall_of_atTop
  obtain ⟨m, hmM, hm⟩ := hsamples M
  have hcm : 64 * c ^ m < 1 / 4 := hM m hmM
  -- the event "split" is covered by the events `E_B`
  have hsub : {y : Fin (m + 1) → I |
      IsSplitFamily (volume : Measure (Row (Fin (m + 1)))) (fam G y)} ⊆
      ⋃ B ∈ (Finset.univ.filter fun B : Finset (Fin 6) => B.card = 3),
        {y : Fin (m + 1) → I | ∀ j, j ≠ 0 → (y j, y 0) ∈ AB G B} := by
    intro y hy
    obtain ⟨B, hB, hBy⟩ := mem_AB_of_split hsum y 0 hy
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨B, hB, hBy⟩
  have hEB : ∀ B ∈ (Finset.univ.filter fun B : Finset (Fin 6) => B.card = 3),
      (volume : Measure (Fin (m + 1) → I)).real
        {y : Fin (m + 1) → I | ∀ j, j ≠ 0 → (y j, y 0) ∈ AB G B} ≤ 1 / 256 + c ^ m := by
    intro B hB
    have hB3 : B.card = 3 := (Finset.mem_filter.mp hB).2
    have h1 := volume_EB_le (G := G) B (0 : Fin (m + 1)) hc0
    simp only [Fintype.card_fin, Nat.add_sub_cancel] at h1
    have h2 : (volume : Measure I).real {t : I | c < secMeas G B t} ≤ 1 / 256 :=
      le_trans (measureReal_mono (fun t ht => lt_of_le_of_lt (hcle B) ht) (measure_ne_top _ _))
        (hcB B hB3)
    linarith
  have hsplit : (volume : Measure (Fin (m + 1) → I)).real {y : Fin (m + 1) → I |
      IsSplitFamily (volume : Measure (Row (Fin (m + 1)))) (fam G y)} ≤ 64 * (1 / 256 + c ^ m) := by
    refine le_trans (measureReal_mono hsub (measure_ne_top _ _)) ?_
    refine le_trans (measureReal_biUnion_finset_le _ _) ?_
    refine le_trans (Finset.sum_le_sum hEB) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcardN : (Finset.univ.filter fun B : Finset (Fin 6) => B.card = 3).card ≤ 64 := by
      refine le_trans (Finset.card_le_univ _) ?_
      rw [Fintype.card_finset, Fintype.card_fin]
      norm_num
    have hcard : ((Finset.univ.filter fun B : Finset (Fin 6) => B.card = 3).card : ℝ) ≤ 64 := by
      exact_mod_cast hcardN
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have hone : (1 : ℝ) ≤ (volume : Measure (Fin (m + 1) → I)).real {y : Fin (m + 1) → I |
        IsSplitFamily (volume : Measure (Row (Fin (m + 1)))) (fam G y)} +
      (volume : Measure (Fin (m + 1) → I)).real {y : Fin (m + 1) → I |
        ¬ IsSplitFamily (volume : Measure (Row (Fin (m + 1)))) (fam G y)} := by
    have hU : {y : Fin (m + 1) → I |
          IsSplitFamily (volume : Measure (Row (Fin (m + 1)))) (fam G y)} ∪
        {y : Fin (m + 1) → I |
          ¬ IsSplitFamily (volume : Measure (Row (Fin (m + 1)))) (fam G y)} = Set.univ := by
      ext y
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact em _
    have h := measureReal_union_le (μ := (volume : Measure (Fin (m + 1) → I)))
      {y : Fin (m + 1) → I | IsSplitFamily (volume : Measure (Row (Fin (m + 1)))) (fam G y)}
      {y : Fin (m + 1) → I | ¬ IsSplitFamily (volume : Measure (Row (Fin (m + 1)))) (fam G y)}
    rw [hU, probReal_univ] at h
    exact h
  linarith

/-! ### Steps 3–5 -/

omit hsum in
theorem W_eq_zero_of_WS_eq_zero {B : Finset (Fin 6)} {c : Fin 6} (hc : c ∈ B) {p : I × I}
    (h : WS G B p = 0) : G.W c p = 0 :=
  le_antisymm (h ▸ W_le_WS G hc p) (G.nonneg c p)

theorem W_eq_zero_of_WS_eq_one {B : Finset (Fin 6)} {c : Fin 6} (hc : c ∉ B) {p : I × I}
    (h : WS G B p = 1) : G.W c p = 0 := by
  have h' : WS G Bᶜ p = 0 := by rw [WS_compl hsum, h, sub_self]
  exact W_eq_zero_of_WS_eq_zero (Finset.mem_compl.mpr hc) h'

/-- TOP_v2 A.9, Steps 3–5 of Theorem F′: if for some 3-set `B` and some column `t = y*` the
section `(A_B)_{y*}` has measure 1, then `W` is split.  With `R = {ξ : W_B(ξ,y*) = 1}` and
`T = {y : δ_B(y, y*) = 0}` (so `τ = 1_{Tᶜ}`): (A.9.1) `W_B(y, ξ) = [y ∈ T ↔ ξ ∈ R]` a.e.;
by symmetry `h := 1_T ⊕ 1_R` is a.e. constant; if `h = 1` a.e. (`T = R`), `W` is split w.r.t.
`(R, B)`, and if `h = 0` a.e. (`T = Rᶜ`), w.r.t. `(R, Bᶜ)`. -/
theorem isSplit_of_full_section (B : Finset (Fin 6)) (hB : B.card = 3) (t : I)
    (ht : secMeas G B t = 1) : G.IsSplit := by
  classical
  -- almost every `s` lies in the section
  have hae : ∀ᵐ s : I, (s, t) ∈ AB G B := by
    have hS := measurableSet_section G B t
    have h1 : (volume : Measure I) {s : I | (s, t) ∈ AB G B} = 1 := by
      have h := ht
      unfold secMeas at h
      rw [measureReal_def] at h
      exact (ENNReal.toReal_eq_one_iff _).mp h
    exact mem_ae_iff.mpr ((prob_compl_eq_zero_iff hS).mpr h1)
  -- Step 3: `W_B(·, y*)` is 0/1-valued a.e.
  set R : Set I := {ξ | WS G B (ξ, t) = 1} with hR_def
  have hR : MeasurableSet R := measurableSet_eq_fun (measurable_WS_left B t) measurable_const
  set T : Set I := {s | dSame G B (s, t) = 0} with hT_def
  have hT : MeasurableSet T := measurableSet_eq_fun
    ((measurable_dSame G B).comp (measurable_id.prodMk measurable_const)) measurable_const
  have key1 : ∀ᵐ s : I, ∀ᵐ ξ : I, WS G B (s, ξ) = if (s ∈ T ↔ ξ ∈ R) then 1 else 0 := by
    filter_upwards [hae] with s hs
    by_cases hsT : s ∈ T
    · filter_upwards [lemma_A9_same hsum B s t hsT] with ξ hξ
      rw [WS_symm G B s ξ, hξ.2]
      by_cases hξR : ξ ∈ R
      · have h1 : WS G B (ξ, t) = 1 := hξR
        simp [hsT, hξR, h1]
      · have h0 : WS G B (ξ, t) = 0 := hξ.1.resolve_right hξR
        simp [hsT, hξR, h0]
    · have hopp : dOpp G B (s, t) = 0 := hs.resolve_left hsT
      filter_upwards [lemma_A9_opp hsum B s t hopp] with ξ hξ
      rw [WS_symm G B s ξ, hξ.2]
      by_cases hξR : ξ ∈ R
      · have h1 : WS G B (ξ, t) = 1 := hξR
        simp [hsT, hξR, h1]
      · have h0 : WS G B (ξ, t) = 0 := hξ.1.resolve_right hξR
        simp [hsT, hξR, h0]
  -- (A.9.1) on the product
  have hSx : MeasurableSet {p : I × I | p.1 ∈ T ↔ p.2 ∈ R} := by
    have : {p : I × I | p.1 ∈ T ↔ p.2 ∈ R} = (T ×ˢ R) ∪ (Tᶜ ×ˢ Rᶜ) := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_compl_iff]
      tauto
    rw [this]
    exact (hT.prod hR).union (hT.compl.prod hR.compl)
  have hmeasP : MeasurableSet
      {p : I × I | WS G B p = if (p.1 ∈ T ↔ p.2 ∈ R) then 1 else 0} :=
    measurableSet_eq_fun (measurable_WS G B) (Measurable.ite hSx measurable_const measurable_const)
  have key2 : ∀ᵐ p ∂((volume : Measure I).prod (volume : Measure I)),
      WS G B p = if (p.1 ∈ T ↔ p.2 ∈ R) then 1 else 0 :=
    (Measure.ae_prod_iff_ae_ae hmeasP).mpr key1
  -- Step 4: symmetry
  have key3 : ∀ᵐ p ∂((volume : Measure I).prod (volume : Measure I)),
      WS G B p = if (p.2 ∈ T ↔ p.1 ∈ R) then 1 else 0 := by
    have h := (Measure.measurePreserving_swap (μ := (volume : Measure I))
      (ν := (volume : Measure I))).quasiMeasurePreserving.ae key2
    filter_upwards [h] with p hp
    exact (WS_symm G B p.1 p.2).trans hp
  set H : Set I := {s | s ∈ T ↔ s ∈ R} with hH_def
  have hH : MeasurableSet H := by
    have : H = (T ∩ R) ∪ (Tᶜ ∩ Rᶜ) := by
      ext s
      simp only [hH_def, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
      tauto
    rw [this]
    exact (hT.inter hR).union (hT.compl.inter hR.compl)
  have key4 : ∀ᵐ p ∂((volume : Measure I).prod (volume : Measure I)), (p.1 ∈ H ↔ p.2 ∈ H) := by
    filter_upwards [key2, key3] with p h2 h3
    have heq : (if (p.1 ∈ T ↔ p.2 ∈ R) then (1 : ℝ) else 0) =
        if (p.2 ∈ T ↔ p.1 ∈ R) then 1 else 0 := h2.symm.trans h3
    have hiff : (p.1 ∈ T ↔ p.2 ∈ R) ↔ (p.2 ∈ T ↔ p.1 ∈ R) := by
      by_cases a : (p.1 ∈ T ↔ p.2 ∈ R) <;> by_cases b : (p.2 ∈ T ↔ p.1 ∈ R) <;>
        simp [a, b] at heq ⊢
    change (p.1 ∈ T ↔ p.1 ∈ R) ↔ (p.2 ∈ T ↔ p.2 ∈ R)
    tauto
  have hprod : ((volume : Measure I).prod (volume : Measure I)) (H ×ˢ Hᶜ) = 0 := by
    have hsub : H ×ˢ Hᶜ ⊆ {p : I × I | ¬ (p.1 ∈ H ↔ p.2 ∈ H)} :=
      fun p hp hiff => hp.2 (hiff.mp hp.1)
    exact measure_mono_null hsub (ae_iff.mp key4)
  rw [Measure.prod_prod] at hprod
  rcases mul_eq_zero.mp hprod with hH0 | hHc0
  · -- `T = Rᶜ` a.e.: split w.r.t. `(R, Bᶜ)`
    have hfst : ∀ᵐ p ∂((volume : Measure I).prod (volume : Measure I)), p.1 ∉ H :=
      Measure.quasiMeasurePreserving_fst.ae (measure_eq_zero_iff_ae_notMem.mp hH0)
    refine ⟨R, hR, Bᶜ, ?_, ?_⟩
    · rw [Finset.card_compl, hB]
      rfl
    · rw [ColourGraphon.isSplitWrt_iff_ae _ hR]
      intro c
      filter_upwards [key2, hfst] with p h2 hpH hcond
      have hpH' : ¬ (p.1 ∈ T ↔ p.1 ∈ R) := hpH
      by_cases hc : c ∈ B
      · have hsame : (p.1 ∈ R ↔ p.2 ∈ R) := by
          by_contra hne
          exact (Finset.mem_compl.mp (hcond.mpr hne)) hc
        have hno : ¬ (p.1 ∈ T ↔ p.2 ∈ R) := by tauto
        simp only [hno, ite_false] at h2
        exact W_eq_zero_of_WS_eq_zero hc h2
      · have hacross : ¬ (p.1 ∈ R ↔ p.2 ∈ R) := hcond.mp (Finset.mem_compl.mpr hc)
        have hyes : (p.1 ∈ T ↔ p.2 ∈ R) := by tauto
        simp only [hyes, ite_true] at h2
        exact W_eq_zero_of_WS_eq_one hsum hc h2
  · -- `T = R` a.e.: split w.r.t. `(R, B)`
    have hfst : ∀ᵐ p ∂((volume : Measure I).prod (volume : Measure I)), p.1 ∈ H := by
      have h := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure I))
        (ν := (volume : Measure I))).ae (measure_eq_zero_iff_ae_notMem.mp hHc0)
      filter_upwards [h] with p hp
      exact Set.notMem_compl_iff.mp hp
    refine ⟨R, hR, B, hB, ?_⟩
    rw [ColourGraphon.isSplitWrt_iff_ae _ hR]
    intro c
    filter_upwards [key2, hfst] with p h2 hpH hcond
    have hpH' : (p.1 ∈ T ↔ p.1 ∈ R) := hpH
    by_cases hc : c ∈ B
    · have hacross : ¬ (p.1 ∈ R ↔ p.2 ∈ R) := hcond.mp hc
      have hno : ¬ (p.1 ∈ T ↔ p.2 ∈ R) := by tauto
      simp only [hno, ite_false] at h2
      exact W_eq_zero_of_WS_eq_zero hc h2
    · have hsame : (p.1 ∈ R ↔ p.2 ∈ R) := by
        by_contra hne
        exact hc (hcond.mpr hne)
      have hyes : (p.1 ∈ T ↔ p.2 ∈ R) := by tauto
      simp only [hyes, ite_true] at h2
      exact W_eq_zero_of_WS_eq_one hsum hc h2

/-- TOP_v2 A.9, **Theorem F′** (closing step), in the weak form: if, for arbitrarily large `m`, the
sample with `m + 1` columns fails to be split with probability less than `1/4` (outer measure),
then `W` is split.  Uses the normalisation `Σ_c W_c = 1` and the symmetry of `W`, not (B2) or
(B3). -/
theorem isSplit_of_samples
    (hsamples : ∀ M : ℕ, ∃ m ≥ M, (volume : Measure (Fin (m + 1) → I)).real
      {y | ¬ IsSplitFamily (volume : Measure (Row (Fin (m + 1)))) (fam G y)} < 1 / 4) :
    G.IsSplit := by
  obtain ⟨B, hB, t, ht⟩ := exists_full_section hsum hsamples
  exact isSplit_of_full_section hsum B hB t ht

end Sum

end Erdos811.ThmA
