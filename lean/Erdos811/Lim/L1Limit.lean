/-
TOP_v2 Part C, section C.3, "Convergence" (abstract form).

A sequence `u k` of measurable `[0,1]`-valued functions on a probability space with the martingale
identity `∫ u_l u_k = ∫ u_k u_k` (`k ≤ l`) has a measurable `[0,1]`-valued limit `g` in `L¹`
(`exists_L1_limit`).  On `I × I`, if all `u k` are symmetric then `g` can be taken symmetric
(`exists_symm_limit`).

Proof as in the source: Pythagoras, `‖u_l‖² = ‖u_k‖² + ‖u_l − u_k‖²`, so the energies increase and
are bounded, so the sequence is Cauchy in `L²`, hence in `L¹`; completeness of `L¹`.  The source
then takes `limsup` along an a.e. convergent subsequence to get a function that is `[0,1]`-valued
and symmetric at every point; here the `L¹` limit is clamped to `[0,1]` and symmetrized, which does
not increase the `L¹` distance to `u k`.
-/
import Mathlib

open MeasureTheory Filter Topology
open scoped unitInterval

namespace Erdos811.Lim

/-- A measurable function with `|f| ≤ C` is integrable for a finite measure. -/
theorem integrable_of_abs_le {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact hC x)

section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem dist_toL1_toL1 {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    dist (hf.toL1 f) (hg.toL1 g) = ∫ x, |f x - g x| ∂μ := by
  rw [dist_eq_norm, L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (hf.toL1 f) (hg.toL1 g), hf.coeFn_toL1, hg.coeFn_toL1]
    with x h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3, Real.norm_eq_abs]

theorem dist_toL1 {f : X → ℝ} (hf : Integrable f μ) (G : Lp ℝ 1 μ) :
    dist (hf.toL1 f) G = ∫ x, |f x - G x| ∂μ := by
  rw [dist_eq_norm, L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (hf.toL1 f) G, hf.coeFn_toL1] with x h1 h2
  rw [h1, Pi.sub_apply, h2, Real.norm_eq_abs]

/-- `(∫ |h|)² ≤ ∫ h²` on a probability space. -/
theorem sq_integral_abs_le [IsProbabilityMeasure μ] {h : X → ℝ} (hm : Measurable h) (C : ℝ)
    (hC : ∀ x, |h x| ≤ C) : (∫ x, |h x| ∂μ) ^ 2 ≤ ∫ x, h x ^ 2 ∂μ := by
  set t := ∫ x, |h x| ∂μ with ht
  have hi1 : Integrable (fun x => |h x|) μ :=
    integrable_of_abs_le hm.abs C (fun x => by rw [abs_abs]; exact hC x)
  have hi2 : Integrable (fun x => h x ^ 2) μ :=
    integrable_of_abs_le (hm.pow_const 2) (C ^ 2) (fun x => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2)
  have h0 : 0 ≤ ∫ x, (|h x| - t) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have h1 : ∫ x, (|h x| - t) ^ 2 ∂μ = ∫ x, (h x ^ 2 - 2 * t * |h x| + t ^ 2) ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have : |h x| ^ 2 = h x ^ 2 := sq_abs _
    change (|h x| - t) ^ 2 = h x ^ 2 - 2 * t * |h x| + t ^ 2
    rw [← this]; ring
  have e1 := integral_add (μ := μ) (f := fun x => h x ^ 2 - 2 * t * |h x|) (g := fun _ => t ^ 2)
    (hi2.sub (hi1.const_mul (2 * t))) (integrable_const _)
  have e2 := integral_sub (μ := μ) (f := fun x => h x ^ 2) (g := fun x => 2 * t * |h x|) hi2
    (hi1.const_mul (2 * t))
  have e3 := integral_const_mul (μ := μ) (2 * t) (fun x => |h x|)
  have e4 : ∫ _x : X, t ^ 2 ∂μ = t ^ 2 := by simp
  rw [h1, e1, e2, e3, e4] at h0
  nlinarith

/-- TOP_v2 C.3 "Convergence": a `[0,1]`-valued sequence with `∫ u_l u_k = ∫ u_k u_k` for `k ≤ l`
converges in `L¹` to a measurable `[0,1]`-valued function. -/
theorem exists_L1_limit [IsProbabilityMeasure μ] (u : ℕ → X → ℝ) (hm : ∀ k, Measurable (u k))
    (h01 : ∀ k x, u k x ∈ Set.Icc (0 : ℝ) 1)
    (horth : ∀ k l, k ≤ l → ∫ x, u l x * u k x ∂μ = ∫ x, u k x * u k x ∂μ) :
    ∃ g : X → ℝ, Measurable g ∧ (∀ x, g x ∈ Set.Icc (0 : ℝ) 1) ∧
      Tendsto (fun k => ∫ x, |u k x - g x| ∂μ) atTop (𝓝 0) := by
  have habs : ∀ k x, |u k x| ≤ 1 := fun k x => by
    rw [abs_of_nonneg (h01 k x).1]; exact (h01 k x).2
  have hint : ∀ k, Integrable (u k) μ := fun k => integrable_of_abs_le (hm k) 1 (habs k)
  have hint2 : ∀ k l, Integrable (fun x => u l x * u k x) μ := fun k l =>
    integrable_of_abs_le ((hm l).mul (hm k)) 1 (fun x => by
      rw [abs_mul]
      calc |u l x| * |u k x| ≤ 1 * 1 :=
            mul_le_mul (habs l x) (habs k x) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1)
  -- the energies
  set e : ℕ → ℝ := fun k => ∫ x, u k x * u k x ∂μ with he
  -- Pythagoras
  have hpyth : ∀ k l, k ≤ l → ∫ x, (u l x - u k x) ^ 2 ∂μ = e l - e k := by
    intro k l hkl
    have h1 : ∫ x, (u l x - u k x) ^ 2 ∂μ =
        ∫ x, (u l x * u l x - 2 * (u l x * u k x) + u k x * u k x) ∂μ :=
      integral_congr_ae (ae_of_all _ fun x => by
        change (u l x - u k x) ^ 2 = u l x * u l x - 2 * (u l x * u k x) + u k x * u k x
        ring)
    have e1 := integral_add (μ := μ) (f := fun x => u l x * u l x - 2 * (u l x * u k x))
      (g := fun x => u k x * u k x) ((hint2 l l).sub ((hint2 k l).const_mul 2)) (hint2 k k)
    have e2 := integral_sub (μ := μ) (f := fun x => u l x * u l x)
      (g := fun x => 2 * (u l x * u k x)) (hint2 l l) ((hint2 k l).const_mul 2)
    have e3 := integral_const_mul (μ := μ) 2 (fun x => u l x * u k x)
    rw [h1, e1, e2, e3, horth k l hkl]
    simp only [he]
    ring
  have hmono : Monotone e := by
    intro k l hkl
    have : 0 ≤ ∫ x, (u l x - u k x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    rw [hpyth k l hkl] at this
    linarith
  have hbdd : ∀ k, e k ≤ 1 := by
    intro k
    have : ∫ x, u k x * u k x ∂μ ≤ ∫ _x, (1 : ℝ) ∂μ :=
      integral_mono (hint2 k k) (integrable_const _) (fun x => by
        have := habs k x
        rw [abs_le] at this
        change u k x * u k x ≤ 1
        nlinarith [this.1, this.2])
    simpa using this
  have hbddA : BddAbove (Set.range e) := ⟨1, by rintro _ ⟨k, rfl⟩; exact hbdd k⟩
  have hlim : Tendsto e atTop (𝓝 (⨆ k, e k)) := tendsto_atTop_ciSup hmono hbddA
  set E : ℝ := ⨆ k, e k with hE
  have hle : ∀ k, e k ≤ E := fun k => le_ciSup hbddA k
  -- the `L¹` distances
  have hL1 : ∀ k l, k ≤ l → ∫ x, |u l x - u k x| ∂μ ≤ Real.sqrt (E - e k) := by
    intro k l hkl
    have h1 := sq_integral_abs_le (μ := μ) (h := fun x => u l x - u k x) ((hm l).sub (hm k)) 2
      (fun x => by
      calc |u l x - u k x| ≤ |u l x| + |u k x| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (habs l x) (habs k x)
        _ = 2 := by norm_num)
    rw [hpyth k l hkl] at h1
    have h2 : 0 ≤ ∫ x, |u l x - u k x| ∂μ := integral_nonneg fun x => abs_nonneg _
    calc ∫ x, |u l x - u k x| ∂μ = Real.sqrt ((∫ x, |u l x - u k x| ∂μ) ^ 2) :=
          (Real.sqrt_sq h2).symm
      _ ≤ Real.sqrt (E - e k) := Real.sqrt_le_sqrt (by linarith [hle l])
  -- Cauchy in `L¹`
  set F : ℕ → Lp ℝ 1 μ := fun k => (hint k).toL1 (u k) with hF
  have hdist : ∀ k l, dist (F k) (F l) = ∫ x, |u k x - u l x| ∂μ := fun k l =>
    dist_toL1_toL1 (hint k) (hint l)
  have hb0 : Tendsto (fun K => 2 * Real.sqrt (E - e K)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun K => E - e K) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := E)).sub hlim
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    simp only [Real.sqrt_zero] at h2
    simpa using h2.const_mul 2
  have hcauchy : CauchySeq F := by
    refine cauchySeq_of_le_tendsto_0 (fun K => 2 * Real.sqrt (E - e K)) (fun n m K hn hm' => ?_) hb0
    calc dist (F n) (F m) ≤ dist (F n) (F K) + dist (F K) (F m) := dist_triangle _ _ _
      _ ≤ Real.sqrt (E - e K) + Real.sqrt (E - e K) := by
          refine add_le_add ?_ ?_
          · rw [hdist]; exact hL1 K n hn
          · rw [dist_comm, hdist]; exact hL1 K m hm'
      _ = 2 * Real.sqrt (E - e K) := by ring
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hG0 : Tendsto (fun k => ∫ x, |u k x - G x| ∂μ) atTop (𝓝 0) := by
    have := tendsto_iff_dist_tendsto_zero.mp hG
    refine this.congr (fun k => ?_)
    exact dist_toL1 (hint k) G
  have hGm : Measurable (G : X → ℝ) := (Lp.stronglyMeasurable G).measurable
  refine ⟨fun x => max 0 (min 1 (G x)), measurable_const.max (measurable_const.min hGm),
    fun x => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, ?_⟩
  have hGi : ∀ k, Integrable (fun x => |u k x - G x|) μ := fun k =>
    ((hint k).sub (L1.integrable_coeFn G)).abs
  refine squeeze_zero (fun k => integral_nonneg fun x => abs_nonneg _) (fun k => ?_) hG0
  refine integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _) (hGi k)
    (ae_of_all _ fun x => ?_)
  obtain ⟨h0, h1⟩ := h01 k x
  change |u k x - max 0 (min 1 (G x))| ≤ |u k x - G x|
  rcases le_total (G x) 0 with hg | hg
  · rw [max_eq_left ((min_le_right _ _).trans hg), sub_zero, abs_of_nonneg h0,
      abs_of_nonneg (by linarith)]
    linarith
  · rcases le_total (G x) 1 with hg1 | hg1
    · rw [min_eq_right hg1, max_eq_right hg]
    · rw [min_eq_left hg1, max_eq_right zero_le_one, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith

end

/-- The limit on `I × I` for symmetric functions: the limit can be taken symmetric. -/
theorem exists_symm_limit (u : ℕ → I × I → ℝ) (hm : ∀ k, Measurable (u k))
    (h01 : ∀ k p, u k p ∈ Set.Icc (0 : ℝ) 1) (hsymm : ∀ k x y, u k (x, y) = u k (y, x))
    (horth : ∀ k l, k ≤ l →
      ∫ p, u l p * u k p ∂((volume : Measure I).prod (volume : Measure I)) =
        ∫ p, u k p * u k p ∂((volume : Measure I).prod (volume : Measure I))) :
    ∃ g : I × I → ℝ, Measurable g ∧ (∀ p, g p ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x y, g (x, y) = g (y, x)) ∧
      Tendsto (fun k => ∫ p, |u k p - g p| ∂((volume : Measure I).prod (volume : Measure I)))
        atTop (𝓝 0) := by
  obtain ⟨g, hgm, hg01, hg⟩ := exists_L1_limit u hm h01 horth
  have hint : ∀ k, Integrable (fun p => |u k p - g p|)
      ((volume : Measure I).prod (volume : Measure I)) := fun k =>
    integrable_of_abs_le ((hm k).sub hgm).abs 1 (fun p => by
      rw [abs_abs, abs_le]
      constructor <;> linarith [(h01 k p).1, (h01 k p).2, (hg01 p).1, (hg01 p).2])
  refine ⟨fun p => (g p + g p.swap) / 2, (hgm.add (hgm.comp measurable_swap)).div_const 2,
    fun p => ⟨by linarith [(hg01 p).1, (hg01 p.swap).1],
      by linarith [(hg01 p).2, (hg01 p.swap).2]⟩, fun x y => by simp [add_comm], ?_⟩
  refine squeeze_zero (fun k => integral_nonneg fun x => abs_nonneg _) (fun k => ?_) hg
  have hswap : ∫ p, |u k p.swap - g p.swap| ∂((volume : Measure I).prod (volume : Measure I)) =
      ∫ p, |u k p - g p| ∂((volume : Measure I).prod (volume : Measure I)) :=
    integral_prod_swap (fun p => |u k p - g p|)
  have hint' : Integrable (fun p : I × I => |u k p.swap - g p.swap|)
      ((volume : Measure I).prod (volume : Measure I)) :=
    integrable_of_abs_le (((hm k).sub hgm).abs.comp measurable_swap) 1 (fun p => by
      rw [abs_abs, abs_le]
      constructor <;> linarith [(h01 k p.swap).1, (h01 k p.swap).2, (hg01 p.swap).1,
        (hg01 p.swap).2])
  calc ∫ p, |u k p - (g p + g p.swap) / 2| ∂((volume : Measure I).prod (volume : Measure I))
      ≤ ∫ p, (|u k p - g p| + |u k p.swap - g p.swap|) / 2
          ∂((volume : Measure I).prod (volume : Measure I)) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _)
          (((hint k).add hint').div_const 2) (ae_of_all _ fun p => ?_)
        have h1 : u k p.swap = u k p := by
          rcases p with ⟨x, y⟩
          exact hsymm k y x
        change |u k p - (g p + g p.swap) / 2| ≤ (|u k p - g p| + |u k p.swap - g p.swap|) / 2
        rw [h1]
        have h2 : u k p - (g p + g p.swap) / 2 = ((u k p - g p) + (u k p - g p.swap)) / 2 := by
          ring
        rw [h2, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
    _ = ∫ p, |u k p - g p| ∂((volume : Measure I).prod (volume : Measure I)) := by
        rw [integral_div, integral_add (hint k) hint', hswap]
        ring

end Erdos811.Lim
