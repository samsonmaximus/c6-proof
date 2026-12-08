/-
TOP_v2 A.7 (Lemma D′, averaging), for the finite sample.

For a tuple of indices `i : Fin k → ι` (repetitions allowed), `P = (w_{i_1},…,w_{i_k})` and a
column value `s`:

* `Gfun G g i y s` is `G^g_P(w′)` for the word `w′ = col(ξ, s, ζ_j)` with a new index `j`
  (`avgG_word`); it does not depend on `j`;
* `Gbar G g i y` is `Ḡ^g_P` (`avgGBar_word`);
* `integral_Gfun`: Lemma D′ (i), `∫ G^g_P(w′) dy′ = Ḡ^g_P`;
* `abs_Gfun_le`: `|G^g_P(w′)| ≤ Σ|g|` (the source has `max|g|`; any bound works);
* `volume_Gfun_gt_le`: Markov's inequality, `Leb{y′ : G^g_P(w′) > Ḡ^g_P + c} ≤ rate < 1`;
* `avgBad`, `volume_avgBad_le`: the event `Fail_m(i,g,κ)` and `ℙ(Fail_m) ≤ rate^(m−k)`;
* `averaging_of_notMem_avgBad`: the deterministic part of Lemma D′ (ii);
* `volume_not_averaging_le`, `tendsto_avgBound`: the union bound and its limit 0.

Difference to the source: no Borel–Cantelli (see `lean/CORE_PLAN.md` §1.1).  The constant is
`rate = (2M+1)/(2M+1+κλ)` with `M = Σ|g|` instead of `2M/(2M+κλ)` with `M = max|g|`.
-/
import Erdos811.ThmA.Covering

open Finset MeasureTheory Filter Topology
open scoped unitInterval

namespace Erdos811.ThmA

variable {G : ColourGraphon} {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (G) in
/-- `G^g_P(w′)` as a function of the column value `s` of the new word `w′` (TOP_v2 A.7 (i)). -/
noncomputable def Gfun {k : ℕ} (g : (Fin k → Fin 6) → Fin 6 → ℚ) (i : Fin k → ι) (y : ι → I)
    (s : I) : ℝ :=
  ∑ τ : Fin k → Fin 6, ∑ a : Fin 6,
    (g τ a : ℝ) * ∫ ξ : I, dens G (cls i τ) y ξ * G.W a (ξ, s)

variable (G) in
/-- `Ḡ^g_P` for `P = (w_{i_1},…,w_{i_k})`. -/
noncomputable def Gbar {k : ℕ} (g : (Fin k → Fin 6) → Fin 6 → ℚ) (i : Fin k → ι) (y : ι → I) : ℝ :=
  ∑ τ : Fin k → Fin 6, (∫ ξ : I, dens G (cls i τ) y ξ) * (gBar g τ : ℝ)

/-- `Σ_{σ,a} |g(σ,a)|`, a bound for `|G^g_P(w)|`. -/
noncomputable def gNorm {k : ℕ} (g : (Fin k → Fin 6) → Fin 6 → ℚ) : ℝ :=
  ∑ τ : Fin k → Fin 6, ∑ a : Fin 6, |(g τ a : ℝ)|

omit [Fintype ι] [DecidableEq ι] in
theorem gNorm_nonneg {k : ℕ} (g : (Fin k → Fin 6) → Fin 6 → ℚ) : 0 ≤ gNorm g :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

section

variable (hsum : ∀ p, ∑ c, G.W c p = 1)
include hsum

omit [DecidableEq ι] hsum in
theorem Xf_nonneg (A : ι → Finset (Fin 6)) (y : ι → I) (a : Fin 6) (s : I) :
    0 ≤ ∫ ξ : I, dens G A y ξ * G.W a (ξ, s) :=
  integral_nonneg fun ξ => mul_nonneg (dens_nonneg G A y ξ) (G.nonneg a _)

omit [DecidableEq ι] in
theorem Xf_le_one (A : ι → Finset (Fin 6)) (y : ι → I) (a : Fin 6) (s : I) :
    ∫ ξ : I, dens G A y ξ * G.W a (ξ, s) ≤ 1 := by
  have h := integral_mono
    (integrable_mul_W (measurable_dens G A y) (dens_nonneg G A y) (dens_le_one hsum A y) a s)
    (integrable_const (1 : ℝ)) fun ξ =>
      mul_le_one_of_unit (dens_le_one hsum A y ξ) (G.nonneg a _) (G.le_one a _)
  simpa using h

omit [DecidableEq ι] in
theorem integrable_Xf (A : ι → Finset (Fin 6)) (y : ι → I) (a : Fin 6) :
    Integrable fun s : I => ∫ ξ : I, dens G A y ξ * G.W a (ξ, s) := by
  have hm := (measurable_Xf G A a).comp (measurable_prodMk_left (x := y))
  exact integrable_of_unit hm (Xf_nonneg A y a) (Xf_le_one hsum A y a)

/-- `G^g_P(w_j) = Gfun (y j)` for a word with a new index `j`. -/
theorem avgG_word {k : ℕ} (g : (Fin k → Fin 6) → Fin 6 → ℚ) (i : Fin k → ι) (y : ι → I) {j : ι}
    (hj : ∀ l, i l ≠ j) :
    avgG (volume : Measure (Row ι)) g (fun l => word G y (i l)) (word G y j) =
      Gfun G g i y (y j) := by
  unfold avgG Gfun
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun a _ => ?_
  rw [measureReal_class_inter hsum y i τ hj a]

/-- `Ḡ^g_P = Gbar`. -/
theorem avgGBar_word {k : ℕ} (g : (Fin k → Fin 6) → Fin 6 → ℚ) (i : Fin k → ι) (y : ι → I) :
    avgGBar (volume : Measure (Row ι)) g (fun l => word G y (i l)) = Gbar G g i y := by
  unfold avgGBar Gbar
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [typeMass_word hsum]

/-- TOP_v2 Lemma D′ (i): "`∫_0^1 G^g_P(w′) dy′ = Ḡ^g_P`". -/
theorem integral_Gfun (h2 : G.B2) {k : ℕ} (g : (Fin k → Fin 6) → Fin 6 → ℚ) (i : Fin k → ι)
    (y : ι → I) : ∫ s : I, Gfun G g i y s = Gbar G g i y := by
  unfold Gfun Gbar
  rw [integral_finsetSum _ fun τ _ =>
    integrable_finsetSum _ fun a _ => (integrable_Xf hsum (cls i τ) y a).const_mul _]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [integral_finsetSum _ fun a _ => (integrable_Xf hsum (cls i τ) y a).const_mul _]
  simp only [integral_const_mul,
    lemmaB_integral (measurable_dens G _ y) (dens_nonneg G _ y) (dens_le_one hsum _ y) h2]
  rw [gBar]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- TOP_v2 Lemma D′ (i): `G^g_P(w′)` is bounded (by `Σ|g|`). -/
theorem abs_Gfun_le {k : ℕ} (g : (Fin k → Fin 6) → Fin 6 → ℚ) (i : Fin k → ι) (y : ι → I)
    (s : I) : |Gfun G g i y s| ≤ gNorm g := by
  unfold Gfun gNorm
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun τ _ => ?_)
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => ?_)
  rw [abs_mul, abs_of_nonneg (Xf_nonneg _ y a s)]
  exact mul_le_of_le_one_right (abs_nonneg _) (Xf_le_one hsum _ y a s)

omit hsum in
theorem measurable_Gfun_uncurry {k : ℕ} (g : (Fin k → Fin 6) → Fin 6 → ℚ) (i : Fin k → ι) :
    Measurable fun q : (ι → I) × I => Gfun G g i q.1 q.2 :=
  Finset.measurable_sum _ fun τ _ => Finset.measurable_sum _ fun a _ =>
    measurable_const.mul (measurable_Xf G (cls i τ) a)

omit hsum in
theorem measurable_Gbar {k : ℕ} (g : (Fin k → Fin 6) → Fin 6 → ℚ) (i : Fin k → ι) :
    Measurable fun y : ι → I => Gbar G g i y :=
  Finset.measurable_sum _ fun τ _ => (measurable_mass G (cls i τ)).mul measurable_const

/-- TOP_v2 A.7 (ii), Markov's inequality: for `c > 0`,
`Leb{y′ : G^g_P(w′) > Ḡ^g_P + c} ≤ (2M+1)/(2M+1+c)` with `M = Σ|g|`. -/
theorem volume_Gfun_gt_le (h2 : G.B2) {k : ℕ} (g : (Fin k → Fin 6) → Fin 6 → ℚ) (i : Fin k → ι)
    (y : ι → I) {c : ℝ} (hc : 0 < c) :
    (volume : Measure I).real {s : I | Gbar G g i y + c < Gfun G g i y s} ≤
      (2 * gNorm g + 1) / (2 * gNorm g + 1 + c) := by
  set M := gNorm g with hM
  have hM0 : 0 ≤ M := gNorm_nonneg g
  have habs := abs_Gfun_le hsum g i y
  have hmeas := (measurable_Gfun_uncurry (G := G) g i).comp (measurable_prodMk_left (x := y))
  have hint : Integrable fun s : I => Gfun G g i y s :=
    Integrable.of_bound hmeas.aestronglyMeasurable M (ae_of_all _ fun s => by
      rw [Real.norm_eq_abs]; exact habs s)
  have hf0 : ∀ s : I, 0 ≤ Gfun G g i y s + M := fun s => by
    have := neg_le_of_abs_le (habs s); linarith
  have hfint : Integrable fun s : I => Gfun G g i y s + M := hint.add (integrable_const M)
  have hIf : ∫ s : I, (Gfun G g i y s + M) = Gbar G g i y + M := by
    rw [integral_add hint (integrable_const M), integral_Gfun hsum h2, integral_const,
      probReal_univ, one_smul]
  have hb0 : 0 ≤ Gbar G g i y + M := by
    rw [← hIf]; exact integral_nonneg hf0
  have hbM : Gbar G g i y ≤ M := by
    rw [← integral_Gfun hsum h2 g i y]
    have := integral_mono hint (integrable_const M) fun s => le_of_abs_le (habs s)
    simpa using this
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := (volume : Measure I))
    (f := fun s : I => Gfun G g i y s + M) (ae_of_all _ hf0) hfint (Gbar G g i y + M + c)
  rw [hIf] at hmarkov
  have hsub : {s : I | Gbar G g i y + c < Gfun G g i y s} ⊆
      {s : I | Gbar G g i y + M + c ≤ Gfun G g i y s + M} := fun s hs => by
    have hs' : Gbar G g i y + c < Gfun G g i y s := hs
    change Gbar G g i y + M + c ≤ Gfun G g i y s + M
    linarith
  have hv : (volume : Measure I).real {s : I | Gbar G g i y + c < Gfun G g i y s} ≤
      (volume : Measure I).real {s : I | Gbar G g i y + M + c ≤ Gfun G g i y s + M} :=
    measureReal_mono hsub (measure_ne_top _ _)
  set v := (volume : Measure I).real {s : I | Gbar G g i y + c < Gfun G g i y s} with hv_def
  set v' := (volume : Measure I).real {s : I | Gbar G g i y + M + c ≤ Gfun G g i y s + M}
  have hv0 : 0 ≤ v := measureReal_nonneg
  have hv1 : v ≤ 1 := measureReal_le_one
  rw [le_div_iff₀ (by positivity)]
  have h1 : v * (Gbar G g i y + M + c) ≤ Gbar G g i y + M := by
    calc v * (Gbar G g i y + M + c) ≤ v' * (Gbar G g i y + M + c) :=
          mul_le_mul_of_nonneg_right hv (by linarith)
      _ = (Gbar G g i y + M + c) * v' := mul_comm _ _
      _ ≤ Gbar G g i y + M := hmarkov
  have h2' : v * (M + 1 - Gbar G g i y) ≤ M + 1 - Gbar G g i y :=
    mul_le_of_le_one_left (by linarith) hv1
  nlinarith

end

/-! ### The event `Fail_m` and the union bound -/

variable (G) in
/-- TOP_v2 A.7 (ii), the event `Fail_m(i,g,κ)`: "`G^g_P(w^y_j) > Ḡ^g_P + κλ` for every
`j ∉ {i_1,…,i_k}`". -/
def avgBad (t : AvgTriple) (i : Fin t.k → ι) : Set (ι → I) :=
  {y | ∀ j, j ∉ univ.image i →
    y j ∈ {s : I | Gbar G t.g i y + (t.κ : ℝ) * (1 / 6) < Gfun G t.g i y s}}

/-- The constant `1 − p` of TOP_v2 A.7 (ii), here `(2M+1)/(2M+1+κλ)`, `M = Σ|g|`. -/
noncomputable def rate (t : AvgTriple) : ℝ :=
  (2 * gNorm t.g + 1) / (2 * gNorm t.g + 1 + (t.κ : ℝ) * (1 / 6))

omit [Fintype ι] [DecidableEq ι] in
theorem rate_pos {t : AvgTriple} (hκ : 0 < t.κ) : 0 < rate t := by
  have h0 := gNorm_nonneg t.g
  have hκ' : (0 : ℝ) < t.κ := by exact_mod_cast hκ
  unfold rate
  positivity

omit [Fintype ι] [DecidableEq ι] in
theorem rate_lt_one {t : AvgTriple} (hκ : 0 < t.κ) : rate t < 1 := by
  have h0 := gNorm_nonneg t.g
  have hκ' : (0 : ℝ) < t.κ := by exact_mod_cast hκ
  unfold rate
  rw [div_lt_one (by positivity)]
  linarith

section

variable (hsum : ∀ p, ∑ c, G.W c p = 1)
include hsum

/-- TOP_v2 A.7 (ii): "`ℙ(Fail_m) ≤ (1−p)^{m−k}`" (uses `|I| ≤ k` and `0 ≤ 1 − p ≤ 1`, erratum 5). -/
theorem volume_avgBad_le (h2 : G.B2) {t : AvgTriple} (hκ : 0 < t.κ) (i : Fin t.k → ι) :
    (volume : Measure (ι → I)).real (avgBad G t i) ≤ rate t ^ (Fintype.card ι - t.k) := by
  have hκ' : (0 : ℝ) < (t.κ : ℝ) * (1 / 6) := by
    have : (0 : ℝ) < t.κ := by exact_mod_cast hκ
    positivity
  have hcard : (univ.image i).card ≤ t.k := by
    simpa using (Finset.card_image_le (s := (univ : Finset (Fin t.k))) (f := i))
  have key := trials_real (univ.image i)
    (fun y => {s : I | Gbar G t.g i y + (t.κ : ℝ) * (1 / 6) < Gfun G t.g i y s})
    (fun y y' hyy' => by
      have hd : ∀ τ, dens G (cls i τ) y = dens G (cls i τ) y' :=
        fun τ => dens_cls_congr hsum i τ hyy'
      simp only [Gbar, Gfun, hd])
    (measurableSet_lt (((measurable_Gbar t.g i).comp measurable_fst).add measurable_const)
      (measurable_Gfun_uncurry t.g i))
    (rate t) (rate_pos hκ).le
    (fun y => volume_Gfun_gt_le hsum h2 t.g i y hκ')
  refine le_trans key ?_
  exact pow_le_pow_of_le_one (rate_pos hκ).le (rate_lt_one hκ).le (Nat.sub_le_sub_left hcard _)

/-- TOP_v2 A.7 (ii), the deterministic part: "Every k-tuple of members of `J_m(y)` is
`(w_{i_1},…,w_{i_k})` for some `i ∈ [m]^k`." -/
theorem averaging_of_notMem_avgBad (𝒢 : Set AvgTriple) (y : ι → I)
    (hy : ∀ t ∈ 𝒢, ∀ i : Fin t.k → ι, y ∉ avgBad G t i) :
    Averaging (volume : Measure (Row ι)) 𝒢 (fam G y) := by
  intro t ht P hP
  choose i hi using hP
  obtain rfl : P = fun l => word G y (i l) := funext fun l => (hi l).symm
  have hnot := hy t ht i
  simp only [avgBad, Set.mem_ofPred_eq, not_forall, not_lt] at hnot
  obtain ⟨j, hj, hjy⟩ := hnot
  refine ⟨word G y j, ⟨j, rfl⟩, ?_⟩
  rw [avgG_word hsum t.g i y (fun l hl => hj (Finset.mem_image.mpr ⟨l, mem_univ l, hl⟩)),
    avgGBar_word hsum]
  exact hjy

/-- The bound of the union bound in TOP_v2 A.7 (ii): `Σ_{t∈𝒢} m^{k_t} (1−p_t)^{m−k_t}`. -/
noncomputable def avgBound (F : Finset AvgTriple) (m : ℕ) : ℝ :=
  ∑ t ∈ F, (m : ℝ) ^ t.k * rate t ^ (m - t.k)

omit hsum in
theorem tendsto_avgBound (F : Finset AvgTriple) (hκ : ∀ t ∈ F, 0 < t.κ) :
    Tendsto (fun m : ℕ => avgBound F m) atTop (𝓝 0) := by
  unfold avgBound
  have h : ∀ t ∈ F, Tendsto (fun m : ℕ => (m : ℝ) ^ t.k * rate t ^ (m - t.k)) atTop (𝓝 0) := by
    intro t ht
    have := tendsto_pow_mul_pow_sub 1 t.k t.k (rate_pos (hκ t ht)) (rate_lt_one (hκ t ht))
    simpa using this
  simpa using tendsto_finsetSum _ h

/-- TOP_v2 A.7, **Lemma D′ (ii)** for the finite sample (union bound over all index tuples in
`ι^k` and over the finite set of triples): `ℙ{y : fam G y is not 𝒢-averaging} ≤ avgBound`. -/
theorem volume_not_averaging_le (h2 : G.B2) (F : Finset AvgTriple) (hκ : ∀ t ∈ F, 0 < t.κ) :
    (volume : Measure (ι → I)).real
        {y | ¬ Averaging (volume : Measure (Row ι)) (↑F : Set AvgTriple) (fam G y)} ≤
      avgBound F (Fintype.card ι) := by
  have hsub : {y : ι → I | ¬ Averaging (volume : Measure (Row ι)) (↑F : Set AvgTriple)
      (fam G y)} ⊆ ⋃ t ∈ F, ⋃ (i : Fin t.k → ι), avgBad G t i := by
    intro y hy
    by_contra hnot
    refine hy (averaging_of_notMem_avgBad hsum _ y fun t ht i hmem => hnot ?_)
    simp only [Set.mem_iUnion]
    exact ⟨t, ht, i, hmem⟩
  refine le_trans (measureReal_mono hsub (measure_ne_top _ _)) ?_
  refine le_trans (measureReal_biUnion_finset_le _ _) ?_
  unfold avgBound
  refine Finset.sum_le_sum fun t ht => ?_
  calc (volume : Measure (ι → I)).real (⋃ (i : Fin t.k → ι), avgBad G t i)
      ≤ ∑ _i : Fin t.k → ι, rate t ^ (Fintype.card ι - t.k) :=
        le_trans (measureReal_iUnion_fintype_le _)
          (Finset.sum_le_sum fun i _ => volume_avgBad_le hsum h2 (hκ t ht) i)
    _ = (Fintype.card ι : ℝ) ^ t.k * rate t ^ (Fintype.card ι - t.k) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]

end

end Erdos811.ThmA
