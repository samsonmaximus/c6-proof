/-
TOP_v2 A.5 (Lemma B′, coverage has mass) and A.6 (Lemma C′, `d`-covering), for the finite sample.

* `lemmaB_integral`, `lemmaB`: Lemma B′.2 and B′.3 for a "density" `h : I → [0,1]` of a set of
  rows (for a type class, `h = dens G A y`; that the set of rows is measurable in the coordinates
  of an index set `I` and the new column has an index `j ∉ I` is built into
  `measureReal_box_inter` of `Sample.lean`, which is Lemma B′.1);
* `covBad`, `volume_covBad_le`: the event `F_m(i,σ,a)` of A.6 and `ℙ(F_m) ≤ (5/6)^(m−k)`;
* `covering_of_notMem_covBad`: the deterministic part of Lemma C′;
* `volume_not_covering_le`: the union bound, `ℙ{y : fam G y is not d-covering} ≤ covBound d m`,
  and `tendsto_covBound`: the bound tends to 0 as `m → ∞`.

Difference to the source: no Borel–Cantelli; the statement is "for every `m`, with probability at
least `1 − covBound d m`", see `lean/CORE_PLAN.md` §1.1.
-/
import Erdos811.ThmA.Sample
import Erdos811.ThmA.Trials

open Finset MeasureTheory Filter Topology
open scoped unitInterval

namespace Erdos811.ThmA

variable {G : ColourGraphon}

/-! ### A.5: Lemma B′ -/

section LemmaB

theorem mul_le_one_of_unit {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left hb0 ha).trans hb

variable {h : I → ℝ} (hm : Measurable h)
include hm

theorem measurable_mul_W_uncurry (a : Fin 6) :
    Measurable fun q : I × I => h q.2 * G.W a (q.2, q.1) :=
  (hm.comp measurable_snd).mul ((G.meas a).comp (measurable_snd.prodMk measurable_fst))

variable (h0 : ∀ ξ, 0 ≤ h ξ) (h1 : ∀ ξ, h ξ ≤ 1)
include h0 h1

theorem integrable_mul_W (a : Fin 6) (t : I) : Integrable fun ξ : I => h ξ * G.W a (ξ, t) :=
  integrable_of_unit ((measurable_mul_W_uncurry hm a).comp (measurable_const.prodMk measurable_id))
    (fun ξ => mul_nonneg (h0 ξ) (G.nonneg a _))
    (fun ξ => mul_le_one_of_unit (h1 ξ) (G.nonneg a _) (G.le_one a _))

/-- TOP_v2 Lemma B′.2: `∫ X_{E,a}(y′) dy′ = μ′(E)/6`, where `X_{E,a}(y′) = ∫ h(ξ) W_a(ξ, y′) dξ`
and `μ′(E) = ∫ h`.  ("By Tonelli […] the inner integral is 1/6 unless `ξ ∈ N₂`".) -/
theorem lemmaB_integral (h2 : G.B2) (a : Fin 6) :
    ∫ t : I, ∫ ξ : I, h ξ * G.W a (ξ, t) = (1 / 6) * ∫ ξ : I, h ξ := by
  have hint : Integrable (Function.uncurry fun (t : I) (ξ : I) => h ξ * G.W a (ξ, t))
      ((volume : Measure I).prod (volume : Measure I)) :=
    integrable_of_unit (measurable_mul_W_uncurry hm a)
      (fun q => mul_nonneg (h0 _) (G.nonneg a _))
      (fun q => mul_le_one_of_unit (h1 _) (G.nonneg a _) (G.le_one a _))
  rw [integral_integral_swap hint, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [h2 a] with ξ hξ
  rw [integral_const_mul, hξ]
  ring

/-- TOP_v2 Lemma B′.3: if `μ′(E) > 0` then `Leb{y′ : X_{E,a}(y′) > 0} ≥ 1/6`; here in the form
`Leb{y′ : X_{E,a}(y′) = 0} ≤ 5/6`. -/
theorem lemmaB (h2 : G.B2) (a : Fin 6) (hpos : 0 < ∫ ξ : I, h ξ) :
    (volume : Measure I).real {t : I | ∫ ξ : I, h ξ * G.W a (ξ, t) = 0} ≤ 5 / 6 := by
  set M : ℝ := ∫ ξ : I, h ξ with hM
  set X : I → ℝ := fun t => ∫ ξ : I, h ξ * G.W a (ξ, t) with hX
  have hXm : Measurable X :=
    (measurable_mul_W_uncurry hm a).stronglyMeasurable.integral_prod_right'.measurable
  have hX0 : ∀ t, 0 ≤ X t := fun t =>
    integral_nonneg fun ξ => mul_nonneg (h0 ξ) (G.nonneg a _)
  have hhint : Integrable h := integrable_of_unit hm h0 h1
  have hXM : ∀ t, X t ≤ M := fun t =>
    integral_mono (integrable_mul_W hm h0 h1 a t) hhint fun ξ =>
      mul_le_of_le_one_right (h0 ξ) (G.le_one a _)
  have hXint : Integrable X := Integrable.of_bound hXm.aestronglyMeasurable M
    (ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (hX0 t)]; exact hXM t)
  have hIX : ∫ t : I, X t = (1 / 6) * M := lemmaB_integral hm h0 h1 h2 a
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := (volume : Measure I))
    (f := fun t => M - X t) (ae_of_all _ fun t => sub_nonneg.mpr (hXM t))
    ((integrable_const M).sub hXint) M
  rw [integral_sub (integrable_const M) hXint, hIX, integral_const, probReal_univ, one_smul]
    at hmarkov
  have hsub : {t : I | X t = 0} ⊆ {t : I | M ≤ M - X t} := fun t ht => by
    change M ≤ M - X t
    rw [show X t = 0 from ht, sub_zero]
  have hle : (volume : Measure I).real {t : I | X t = 0} ≤
      (volume : Measure I).real {t : I | M ≤ M - X t} := measureReal_mono hsub
  have h3 : M * (volume : Measure I).real {t : I | X t = 0} ≤ M * (5 / 6) := by
    calc M * (volume : Measure I).real {t : I | X t = 0}
        ≤ M * (volume : Measure I).real {t : I | M ≤ M - X t} :=
          mul_le_mul_of_nonneg_left hle hpos.le
      _ ≤ M - 1 / 6 * M := hmarkov
      _ = M * (5 / 6) := by ring
  exact le_of_mul_le_mul_left h3 hpos

end LemmaB

/-! ### Parametrised integrals are measurable in the columns -/

section Meas

variable (G) {ι : Type*} [Fintype ι]

theorem measurable_mass (A : ι → Finset (Fin 6)) :
    Measurable fun y : ι → I => ∫ ξ : I, dens G A y ξ :=
  (measurable_dens_uncurry G A).stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_Xf (A : ι → Finset (Fin 6)) (a : Fin 6) :
    Measurable fun q : (ι → I) × I => ∫ ξ : I, dens G A q.1 ξ * G.W a (ξ, q.2) := by
  have hF : Measurable fun r : ((ι → I) × I) × I => dens G A r.1.1 r.2 * G.W a (r.2, r.1.2) :=
    ((measurable_dens_uncurry G A).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      ((G.meas a).comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  exact hF.stronglyMeasurable.integral_prod_right'.measurable

end Meas

/-! ### A.6: Lemma C′ -/

section Cov

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (hsum : ∀ p, ∑ c, G.W c p = 1)

variable (G) in
/-- TOP_v2 A.6, the event `F_m(i,σ,a)`: the type `τ` of `(w_{i_1},…,w_{i_k})` is present and no
word with a new index `j ∉ {i_1,…,i_k}` covers `(τ, a)`.  (In the source the indices `i_l` are
pairwise distinct; here repetitions are allowed, which costs nothing because of
`typeMass_word`.) -/
def covBad {k : ℕ} (i : Fin k → ι) (τ : Fin k → Fin 6) (a : Fin 6) : Set (ι → I) :=
  {y | ∀ j, j ∉ univ.image i →
    y j ∈ {t : I | 0 < ∫ ξ : I, dens G (cls i τ) y ξ ∧
      ∫ ξ : I, dens G (cls i τ) y ξ * G.W a (ξ, t) = 0}}

include hsum

/-- `dens G (cls i τ) y` depends on `y` only through the coordinates in the image of `i`. -/
theorem dens_cls_congr {k : ℕ} (i : Fin k → ι) (τ : Fin k → Fin 6) {y y' : ι → I}
    (h : ∀ j ∈ univ.image i, y j = y' j) : dens G (cls i τ) y = dens G (cls i τ) y' := by
  refine dens_congr hsum _ fun j => ?_
  by_cases hj : j ∈ univ.image i
  · exact Or.inr (h j hj)
  · refine Or.inl (cls_of_notMem i τ fun l hl => hj ?_)
    exact Finset.mem_image.mpr ⟨l, mem_univ l, hl⟩

/-- TOP_v2 A.6: "`ℙ(F_m(i,σ,a)) ≤ (5/6)^{m−k}`" (`m = card ι`). -/
theorem volume_covBad_le (h2 : G.B2) {k : ℕ} (i : Fin k → ι) (τ : Fin k → Fin 6) (a : Fin 6) :
    (volume : Measure (ι → I)).real (covBad G i τ a) ≤ (5 / 6 : ℝ) ^ (Fintype.card ι - k) := by
  have hcard : (univ.image i).card ≤ k := by
    simpa using (Finset.card_image_le (s := (univ : Finset (Fin k))) (f := i))
  have key := trials_real (univ.image i)
    (fun y => {t : I | 0 < ∫ ξ : I, dens G (cls i τ) y ξ ∧
      ∫ ξ : I, dens G (cls i τ) y ξ * G.W a (ξ, t) = 0})
    (fun y y' hyy' => by rw [dens_cls_congr hsum i τ hyy'])
    (by
      have h1 : MeasurableSet {q : (ι → I) × I | 0 < ∫ ξ : I, dens G (cls i τ) q.1 ξ} :=
        measurableSet_lt measurable_const ((measurable_mass G (cls i τ)).comp measurable_fst)
      have h2' : MeasurableSet {q : (ι → I) × I |
          ∫ ξ : I, dens G (cls i τ) q.1 ξ * G.W a (ξ, q.2) = 0} :=
        measurableSet_eq_fun (measurable_Xf G (cls i τ) a) measurable_const
      exact h1.inter h2')
    (5 / 6) (by norm_num)
    (fun y => by
      by_cases hpos : 0 < ∫ ξ : I, dens G (cls i τ) y ξ
      · refine le_trans (measureReal_mono fun t ht => ?_)
          (lemmaB (measurable_dens G _ y) (dens_nonneg G _ y) (dens_le_one hsum _ y) h2 a hpos)
        exact ht.2
      · have : {t : I | 0 < ∫ ξ : I, dens G (cls i τ) y ξ ∧
            ∫ ξ : I, dens G (cls i τ) y ξ * G.W a (ξ, t) = 0} = ∅ := by
          ext t
          simp [hpos]
        rw [this, measureReal_empty]
        norm_num)
  refine le_trans key ?_
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le_sub_left hcard _)

/-- TOP_v2 A.6, the deterministic part of Lemma C′: "Let `y ∉ ⋃ F_m(i,σ,a)`; I show that `J_m(y)`
is d-covering." -/
theorem covering_of_notMem_covBad (d : ℕ) (y : ι → I)
    (hy : ∀ k ≤ d, ∀ (i : Fin k → ι) (τ : Fin k → Fin 6) (a : Fin 6), y ∉ covBad G i τ a) :
    Covering (volume : Measure (Row ι)) d (fam G y) := by
  intro n hn P hP τ hpos a
  choose i hi using hP
  obtain rfl : P = fun l => word G y (i l) := funext fun l => (hi l).symm
  have hmass : 0 < ∫ ξ : I, dens G (cls i τ) y ξ := by
    rw [← typeMass_word hsum]
    exact hpos
  have hnot := hy n hn i τ a
  simp only [covBad, Set.mem_ofPred_eq, not_forall] at hnot
  obtain ⟨j, hj, hjy⟩ := hnot
  have hne : ∫ ξ : I, dens G (cls i τ) y ξ * G.W a (ξ, y j) ≠ 0 := fun h0 => hjy ⟨hmass, h0⟩
  have hge : 0 ≤ ∫ ξ : I, dens G (cls i τ) y ξ * G.W a (ξ, y j) :=
    integral_nonneg fun ξ => mul_nonneg (dens_nonneg G _ y ξ) (G.nonneg a _)
  refine ⟨word G y j, ⟨j, rfl⟩, ?_⟩
  rw [measureReal_class_inter hsum y i τ
    (fun l hl => hj (Finset.mem_image.mpr ⟨l, mem_univ l, hl⟩)) a]
  exact lt_of_le_of_ne hge (Ne.symm hne)

/-- The bound of the union bound in TOP_v2 A.6: `Σ_{k≤d} m^k 6^{k+1} · (5/6)^{m−d}`. -/
noncomputable def covBound (d m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (d + 1), (m : ℝ) ^ k * 6 ^ (k + 1) * (5 / 6 : ℝ) ^ (m - d)

omit hsum in
/-- "`Σ_m ℙ(⋃ F_m(i,σ,a)) < ∞`" is replaced by: the bound tends to 0. -/
theorem tendsto_covBound (d : ℕ) : Tendsto (fun m : ℕ => covBound d m) atTop (𝓝 0) := by
  unfold covBound
  have h : ∀ k ∈ Finset.range (d + 1),
      Tendsto (fun m : ℕ => (m : ℝ) ^ k * 6 ^ (k + 1) * (5 / 6 : ℝ) ^ (m - d)) atTop (𝓝 0) := by
    intro k _
    have := tendsto_pow_mul_pow_sub ((6 : ℝ) ^ (k + 1)) k d (r := 5 / 6) (by norm_num) (by norm_num)
    refine this.congr fun m => ?_
    ring
  simpa using tendsto_finsetSum _ h

/-- TOP_v2 A.6, **Lemma C′** for the finite sample (union bound):
`ℙ{y : fam G y is not d-covering} ≤ Σ_{k≤d} m^k 6^{k+1} (5/6)^{m−d}`, `m = card ι`.
(The left side is the outer measure; the event is not claimed to be measurable.) -/
theorem volume_not_covering_le (h2 : G.B2) (d : ℕ) :
    (volume : Measure (ι → I)).real
        {y | ¬ Covering (volume : Measure (Row ι)) d (fam G y)} ≤
      covBound d (Fintype.card ι) := by
  have hsub : {y : ι → I | ¬ Covering (volume : Measure (Row ι)) d (fam G y)} ⊆
      ⋃ k ∈ Finset.range (d + 1), ⋃ (i : Fin k → ι), ⋃ (τ : Fin k → Fin 6), ⋃ (a : Fin 6),
        covBad G i τ a := by
    intro y hy
    by_contra hnot
    refine hy (covering_of_notMem_covBad hsum d y fun k hk i τ a hmem => hnot ?_)
    simp only [Set.mem_iUnion, Finset.mem_range]
    exact ⟨k, Nat.lt_succ_of_le hk, i, τ, a, hmem⟩
  refine le_trans (measureReal_mono hsub (measure_ne_top _ _)) ?_
  refine le_trans (measureReal_biUnion_finset_le _ _) ?_
  unfold covBound
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hone : ∀ (i : Fin k → ι) (τ : Fin k → Fin 6) (a : Fin 6),
      (volume : Measure (ι → I)).real (covBad G i τ a) ≤ (5 / 6 : ℝ) ^ (Fintype.card ι - d) :=
    fun i τ a => le_trans (volume_covBad_le hsum h2 i τ a)
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le_sub_left hk' _))
  calc (volume : Measure (ι → I)).real
        (⋃ (i : Fin k → ι), ⋃ (τ : Fin k → Fin 6), ⋃ (a : Fin 6), covBad G i τ a)
      ≤ ∑ _i : Fin k → ι, ∑ _τ : Fin k → Fin 6, ∑ _a : Fin 6,
          (5 / 6 : ℝ) ^ (Fintype.card ι - d) := by
        refine le_trans (measureReal_iUnion_fintype_le _) (Finset.sum_le_sum fun i _ => ?_)
        refine le_trans (measureReal_iUnion_fintype_le _) (Finset.sum_le_sum fun τ _ => ?_)
        exact le_trans (measureReal_iUnion_fintype_le _) (Finset.sum_le_sum fun a _ => hone i τ a)
    _ = (Fintype.card ι : ℝ) ^ k * 6 ^ (k + 1) * (5 / 6 : ℝ) ^ (Fintype.card ι - d) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        ring

end Cov

end Erdos811.ThmA
