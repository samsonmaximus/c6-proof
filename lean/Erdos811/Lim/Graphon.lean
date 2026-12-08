/-
TOP_v2 Part C, sections C.4 and C.5: the `L¹` perturbation estimates for colour-graphons.

For two colour-graphons `G`, `G'`:
* `tdens_sub_le` (C.4 (B3)(4)): `|t_a(G) − t_a(G')| ≤ Σ_t ‖G_{a_t} − G'_{a_t}‖_1`;
* `cost_sub_le` (C.5 Step 2): `|cost_G(f;A) − cost_{G'}(f;A)| ≤ Σ_c ‖G_c − G'_c‖_1`;
* `integral_abs_sum_sub_one_le` (for (B1)) and `integral_abs_deg_le` (for (B2)).
-/
import Erdos811.Top.Sanity
import Erdos811.Lim.L1Limit

open Finset MeasureTheory
open scoped unitInterval

namespace Erdos811.Lim

/-- The product measure `Leb²` on `[0,1]²`. -/
local notation "μ₂" => Measure.prod (volume : Measure I) (volume : Measure I)

/-! ### Two coordinates of `[0,1]^6` -/

/-- The projection of `[0,1]^6` to two distinct coordinates is measure preserving. -/
theorem measurePreserving_pair {s s' : Fin 6} (hss : s ≠ s') :
    MeasurePreserving (fun x : Fin 6 → I => (x s, x s')) volume μ₂ := by
  have hmeas : Measurable (fun x : Fin 6 → I => (x s, x s')) :=
    (measurable_pi_apply s).prodMk (measurable_pi_apply s')
  refine ⟨hmeas, ?_⟩
  symm
  refine Measure.prod_eq (fun A B hA hB => ?_)
  rw [Measure.map_apply hmeas (hA.prod hB)]
  have hset : (fun x : Fin 6 → I => (x s, x s')) ⁻¹' (A ×ˢ B) =
      Set.pi Set.univ (fun t => if t = s then A else if t = s' then B else Set.univ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_imp_iff]
    constructor
    · rintro ⟨h1, h2⟩ t
      split_ifs with ht ht'
      · rw [ht]; exact h1
      · rw [ht']; exact h2
      · exact Set.mem_univ _
    · intro h
      have h1 : x s ∈ A := by simpa using h s
      have h2 : x s' ∈ B := by simpa [Ne.symm hss] using h s'
      exact ⟨h1, h2⟩
  rw [hset, volume_pi, Measure.pi_pi]
  rw [Finset.prod_eq_mul s s' hss]
  · simp [Ne.symm hss]
  · intro t _ ht
    simp [ht.1, ht.2]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

theorem integral_pair {s s' : Fin 6} (hss : s ≠ s') (g : I × I → ℝ) (hg : Measurable g) :
    ∫ x : Fin 6 → I, g (x s, x s') = ∫ p, g p ∂μ₂ := by
  have h := measurePreserving_pair hss
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hg.aestronglyMeasurable]

/-! ### A product of six factors in `[0,1]` -/

theorem abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) :
    |∏ i ∈ s, p i - ∏ i ∈ s, q i| ≤ ∑ i ∈ s, |p i - q i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hP0 : 0 ≤ ∏ i ∈ s, p i := Finset.prod_nonneg fun i _ => (hp i).1
    have hP1 : ∏ i ∈ s, p i ≤ 1 := Finset.prod_le_one₀ (fun i _ => (hp i).1) (fun i _ => (hp i).2)
    have h1 : p a * ∏ i ∈ s, p i - q a * ∏ i ∈ s, q i =
        (p a - q a) * ∏ i ∈ s, p i + q a * (∏ i ∈ s, p i - ∏ i ∈ s, q i) := by ring
    rw [h1]
    calc |(p a - q a) * ∏ i ∈ s, p i + q a * (∏ i ∈ s, p i - ∏ i ∈ s, q i)|
        ≤ |(p a - q a) * ∏ i ∈ s, p i| + |q a * (∏ i ∈ s, p i - ∏ i ∈ s, q i)| := abs_add_le _ _
      _ = |p a - q a| * ∏ i ∈ s, p i + q a * |∏ i ∈ s, p i - ∏ i ∈ s, q i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hP0, abs_of_nonneg (hq a).1]
      _ ≤ |p a - q a| * 1 + 1 * ∑ i ∈ s, |p i - q i| :=
          add_le_add (mul_le_mul_of_nonneg_left hP1 (abs_nonneg _))
            (mul_le_mul (hq a).2 ih (abs_nonneg _) zero_le_one)
      _ = |p a - q a| + ∑ i ∈ s, |p i - q i| := by ring

/-! ### Perturbation estimates -/

section Perturb

variable (G G' : ColourGraphon)

theorem measurable_W_sub (c : Fin 6) : Measurable (fun p => |G.W c p - G'.W c p|) :=
  ((G.meas c).sub (G'.meas c)).abs

theorem abs_W_sub_le (c : Fin 6) (p : I × I) : |G.W c p - G'.W c p| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [G.nonneg c p, G.le_one c p, G'.nonneg c p, G'.le_one c p]

theorem integrable_W_sub (c : Fin 6) : Integrable (fun p => |G.W c p - G'.W c p|) μ₂ :=
  integrable_of_abs_le (measurable_W_sub G G' c) 1 (fun p => by
    rw [abs_abs]; exact abs_W_sub_le G G' c p)

/-- The `L¹` distance `Σ_c ‖G_c − G'_c‖_1`. -/
noncomputable def dist1 : ℝ := ∑ c, ∫ p, |G.W c p - G'.W c p| ∂μ₂

theorem dist1_nonneg : 0 ≤ dist1 G G' :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _

theorem dist1_comm : dist1 G G' = dist1 G' G := by
  unfold dist1
  simp only [abs_sub_comm]

theorem integral_W_sub_le_dist1 (c : Fin 6) : ∫ p, |G.W c p - G'.W c p| ∂μ₂ ≤ dist1 G G' :=
  Finset.single_le_sum (f := fun c => ∫ p, |G.W c p - G'.W c p| ∂μ₂)
    (fun _ _ => integral_nonneg fun _ => abs_nonneg _) (Finset.mem_univ c)

theorem integrable_abs_sum_sub_one : Integrable (fun p => |∑ c, G.W c p - 1|) μ₂ :=
  integrable_of_abs_le
    ((Finset.measurable_sum _ fun c _ => G.meas c).sub measurable_const).abs 6 (fun p => by
      rw [abs_abs, abs_le]
      have h0 : 0 ≤ ∑ c, G.W c p := Finset.sum_nonneg fun c _ => G.nonneg c p
      have h1 : ∑ c, G.W c p ≤ ∑ _c : Fin 6, (1 : ℝ) := Finset.sum_le_sum fun c _ => G.le_one c p
      simp at h1
      constructor <;> linarith)

theorem measurable_tdens_integrand (a : Fin 6 → Fin 6) :
    Measurable (fun x : Fin 6 → I => ∏ t : Fin 6, G.W (a t) (x t, x (t + 1))) :=
  Finset.measurable_prod _ fun t _ =>
    (G.meas (a t)).comp ((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1)))

theorem integrable_tdens_integrand (a : Fin 6 → Fin 6) :
    Integrable (fun x : Fin 6 → I => ∏ t : Fin 6, G.W (a t) (x t, x (t + 1))) :=
  integrable_of_abs_le (measurable_tdens_integrand G a) 1 (fun x => by
    rw [abs_of_nonneg (Finset.prod_nonneg fun t _ => G.nonneg _ _)]
    exact Finset.prod_le_one₀ (fun t _ => G.nonneg _ _) (fun t _ => G.le_one _ _))

theorem tdens_nonneg (a : Fin 6 → Fin 6) : 0 ≤ G.tdens a :=
  integral_nonneg fun _ => Finset.prod_nonneg fun _ _ => G.nonneg _ _

/-- TOP_v2 C.4 (B3)(4): `|t_a(G) − t_a(G')| ≤ Σ_t ‖G_{a_t} − G'_{a_t}‖_1`. -/
theorem tdens_sub_le (a : Fin 6 → Fin 6) :
    |G.tdens a - G'.tdens a| ≤ ∑ t, ∫ p, |G.W (a t) p - G'.W (a t) p| ∂μ₂ := by
  unfold ColourGraphon.tdens
  rw [← integral_sub (integrable_tdens_integrand G a) (integrable_tdens_integrand G' a)]
  have hpair : ∀ t : Fin 6, ∫ x : Fin 6 → I, |G.W (a t) (x t, x (t + 1)) -
      G'.W (a t) (x t, x (t + 1))| = ∫ p, |G.W (a t) p - G'.W (a t) p| ∂μ₂ := fun t =>
    integral_pair (fin6_ne_succ t) (fun p => |G.W (a t) p - G'.W (a t) p|)
      (measurable_W_sub G G' (a t))
  have hint : ∀ t : Fin 6, Integrable (fun x : Fin 6 → I => |G.W (a t) (x t, x (t + 1)) -
      G'.W (a t) (x t, x (t + 1))|) := fun t =>
    integrable_of_abs_le ((measurable_W_sub G G' (a t)).comp
      ((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1)))) 1 (fun x => by
        rw [abs_abs]; exact abs_W_sub_le G G' _ _)
  calc |∫ x : Fin 6 → I, (∏ t, G.W (a t) (x t, x (t + 1)) - ∏ t, G'.W (a t) (x t, x (t + 1)))|
      ≤ ∫ x : Fin 6 → I, |∏ t, G.W (a t) (x t, x (t + 1)) - ∏ t, G'.W (a t) (x t, x (t + 1))| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x : Fin 6 → I, ∑ t, |G.W (a t) (x t, x (t + 1)) - G'.W (a t) (x t, x (t + 1))| := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _)
          (integrable_finsetSum _ fun t _ => hint t) (ae_of_all _ fun x => ?_)
        exact abs_prod_sub_prod_le univ _ _ (fun t => ⟨G.nonneg _ _, G.le_one _ _⟩)
          (fun t => ⟨G'.nonneg _ _, G'.le_one _ _⟩)
    _ = ∑ t, ∫ p, |G.W (a t) p - G'.W (a t) p| ∂μ₂ := by
        rw [integral_finsetSum _ fun t _ => hint t]
        exact Finset.sum_congr rfl fun t _ => hpair t

theorem tdens_sub_le_dist1 (a : Equiv.Perm (Fin 6)) : |G.tdens a - G'.tdens a| ≤ dist1 G G' := by
  refine (tdens_sub_le G G' a).trans (le_of_eq ?_)
  exact Equiv.sum_comp a (fun c => ∫ p, |G.W c p - G'.W c p| ∂μ₂)

/-- TOP_v2 C.5 Step 2: `|cost_G(f;A) − cost_{G'}(f;A)| ≤ Σ_c ‖G_c − G'_c‖_1`. -/
theorem cost_sub_le {f : I → ℝ} (hf : Measurable f) (hf01 : ∀ t, f t ∈ Set.Icc (0 : ℝ) 1)
    (A : Finset (Fin 6)) : |G.cost f A - G'.cost f A| ≤ dist1 G G' := by
  unfold ColourGraphon.cost dist1
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [← integral_sub (G.integrable_integrand hf hf01 A c) (G'.integrable_integrand hf hf01 A c)]
  refine (abs_integral_le_integral_abs).trans ?_
  refine integral_mono_of_nonneg (ae_of_all _ fun p => abs_nonneg _) (integrable_W_sub G G' c)
    (ae_of_all _ fun p => ?_)
  have h0 := q_nonneg A c (hf01 p.1) (hf01 p.2)
  have h1 := q_le_one A c (hf01 p.1) (hf01 p.2)
  change |G.W c p * q A c (f p.1) (f p.2) - G'.W c p * q A c (f p.1) (f p.2)| ≤
    |G.W c p - G'.W c p|
  rw [← sub_mul, abs_mul, abs_of_nonneg h0]
  exact mul_le_of_le_one_right (abs_nonneg _) h1

/-- For (B1): `∫ |Σ_c G_c − 1| ≤ ∫ |Σ_c G'_c − 1| + Σ_c ‖G_c − G'_c‖_1`. -/
theorem integral_abs_sum_sub_one_le :
    ∫ p, |∑ c, G.W c p - 1| ∂μ₂ ≤ ∫ p, |∑ c, G'.W c p - 1| ∂μ₂ + dist1 G G' := by
  have hi : ∀ H : ColourGraphon, Integrable (fun p => |∑ c, H.W c p - 1|) μ₂ := fun H =>
    integrable_abs_sum_sub_one H
  unfold dist1
  rw [← integral_finsetSum _ fun c _ => integrable_W_sub G G' c,
    ← integral_add (hi G') (integrable_finsetSum _ fun c _ => integrable_W_sub G G' c)]
  refine integral_mono_of_nonneg (ae_of_all _ fun p => abs_nonneg _)
    ((hi G').add (integrable_finsetSum _ fun c _ => integrable_W_sub G G' c))
    (ae_of_all _ fun p => ?_)
  change |∑ c, G.W c p - 1| ≤ |∑ c, G'.W c p - 1| + ∑ c, |G.W c p - G'.W c p|
  have h1 : ∑ c, G.W c p - 1 = (∑ c, G'.W c p - 1) + ∑ c, (G.W c p - G'.W c p) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [h1]
  exact (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))

/-- The degree function `x ↦ ∫ G_c(x,y) dy` is measurable. -/
theorem measurable_deg (c : Fin 6) : Measurable (fun x : I => ∫ y : I, G.W c (x, y)) :=
  ((G.meas c).stronglyMeasurable.integral_prod_right' (ν := (volume : Measure I))).measurable

theorem integrable_section (c : Fin 6) (x : I) : Integrable (fun y : I => G.W c (x, y)) :=
  integrable_of_abs_le ((G.meas c).comp measurable_prodMk_left) 1 (fun y => by
    rw [abs_of_nonneg (G.nonneg c _)]; exact G.le_one c _)

theorem deg_mem_Icc (c : Fin 6) (x : I) : ∫ y : I, G.W c (x, y) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg fun y => G.nonneg c _, ?_⟩
  have : ∫ y : I, G.W c (x, y) ≤ ∫ _y : I, (1 : ℝ) :=
    integral_mono (integrable_section G c x) (integrable_const _) (fun y => G.le_one c _)
  simpa using this

theorem integrable_abs_deg (c : Fin 6) :
    Integrable (fun x : I => |(∫ y : I, G.W c (x, y)) - 1 / 6|) :=
  integrable_of_abs_le ((measurable_deg G c).sub measurable_const).abs 1 (fun x => by
    rw [abs_abs, abs_le]
    constructor <;> linarith [(deg_mem_Icc G c x).1, (deg_mem_Icc G c x).2])

/-- For (B2): `∫ |∫ G_c(x,y) dy − 1/6| dx ≤ ∫ |∫ G'_c(x,y) dy − 1/6| dx + ‖G_c − G'_c‖_1`. -/
theorem integral_abs_deg_le (c : Fin 6) :
    (∫ x : I, |(∫ y : I, G.W c (x, y)) - 1 / 6|) ≤
      (∫ x : I, |(∫ y : I, G'.W c (x, y)) - 1 / 6|) + ∫ p, |G.W c p - G'.W c p| ∂μ₂ := by
  have hsec : ∀ (H : ColourGraphon) (x : I), Integrable (fun y : I => H.W c (x, y)) := fun H x =>
    integrable_section H c x
  have hi : ∀ H : ColourGraphon, Integrable (fun x : I => |(∫ y : I, H.W c (x, y)) - 1 / 6|) :=
    fun H => integrable_abs_deg H c
  have hD : Integrable (fun x : I => ∫ y : I, |G.W c (x, y) - G'.W c (x, y)|) :=
    (integrable_W_sub G G' c).integral_prod_left
  rw [integral_prod _ (integrable_W_sub G G' c), ← integral_add (hi G') hD]
  refine integral_mono_of_nonneg (ae_of_all _ fun p => abs_nonneg _) ((hi G').add hD)
    (ae_of_all _ fun x => ?_)
  change |(∫ y : I, G.W c (x, y)) - 1 / 6| ≤
    |(∫ y : I, G'.W c (x, y)) - 1 / 6| + ∫ y : I, |G.W c (x, y) - G'.W c (x, y)|
  have h1 : (∫ y : I, G.W c (x, y)) - 1 / 6 =
      ((∫ y : I, G'.W c (x, y)) - 1 / 6) + ∫ y : I, (G.W c (x, y) - G'.W c (x, y)) := by
    rw [integral_sub (hsec G x) (hsec G' x)]; ring
  rw [h1]
  exact (abs_add_le _ _).trans (add_le_add le_rfl abs_integral_le_integral_abs)

end Perturb

end Erdos811.Lim
