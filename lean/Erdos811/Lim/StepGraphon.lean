/-
TOP_v2 Part C, sections C.3 ("Step functions", (U1)–(U6)), C.4 and C.5 on the limit side.

For limit statistics `S : LimSys b`:
* `Uk S k : ColourGraphon`, the step colour-graphon `U_k` of level `k`:
  `U_{c,k}(x,y) = m_c(I,J)/(α(I)α(J))` for `x` in the cell `I` and `y` in the cell `J`;
* (U2) `integral_abs_sum_Uk`, (U3) `integral_abs_deg_Uk`, (U4) `tdens_Uk`, the Pythagoras identity
  `Uk_orth` (from (U5)/(b)), and `cost_Uk` ((U6) with Step 1 of C.5);
* `analytic_side`: the limit colour-graphon `U` with (B1), (B2), and the two estimates used for
  (B3) and (TR).
-/
import Erdos811.Lim.Cells
import Erdos811.Lim.Graphon

open Finset MeasureTheory Filter Topology
open scoped unitInterval

namespace Erdos811.Lim

noncomputable section

local notation "μ₂" => Measure.prod (volume : Measure I) (volume : Measure I)

variable {b : ℕ → ℕ} [∀ i, NeZero (b i)] (S : LimSys b)

/-! ### Integrals of step functions -/

/-- `∫ F(cell x) dx = Σ_J α(J) F(J)`. -/
theorem integral_cell (k : ℕ) (F : Lab b k → ℝ) :
    ∫ x : I, F (cell S k x) = ∑ J, S.α k J * F J := by
  have hm := measurable_cell S k
  rw [← integral_map (μ := (volume : Measure I)) hm.aemeasurable (f := F)
    (Measurable.of_discrete).aestronglyMeasurable, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_measureReal_apply hm (measurableSet_singleton J), volume_real_cell, smul_eq_mul]

theorem measurable_cell_prod (k : ℕ) (G : Lab b k → Lab b k → ℝ) :
    Measurable (fun p : I × I => G (cell S k p.1) (cell S k p.2)) :=
  (Measurable.of_discrete (f := fun q : Lab b k × Lab b k => G q.1 q.2)).comp
    (((measurable_cell S k).comp measurable_fst).prodMk ((measurable_cell S k).comp measurable_snd))

theorem integrable_cell_prod (k : ℕ) (G : Lab b k → Lab b k → ℝ) :
    Integrable (fun p : I × I => G (cell S k p.1) (cell S k p.2)) μ₂ :=
  integrable_of_abs_le (measurable_cell_prod S k G) (∑ q : Lab b k × Lab b k, |G q.1 q.2|)
    (fun p => Finset.single_le_sum (f := fun q : Lab b k × Lab b k => |G q.1 q.2|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ (cell S k p.1, cell S k p.2)))

/-- `∫ G(cell x, cell y) dx dy = Σ_{J,J'} α(J) α(J') G(J,J')`. -/
theorem integral_cell_prod (k : ℕ) (G : Lab b k → Lab b k → ℝ) :
    ∫ p, G (cell S k p.1) (cell S k p.2) ∂μ₂ = ∑ J, ∑ J', S.α k J * S.α k J' * G J J' := by
  rw [integral_prod _ (integrable_cell_prod S k G)]
  have h1 : ∀ x : I, ∫ y : I, G (cell S k (x, y).1) (cell S k (x, y).2) =
      ∑ J', S.α k J' * G (cell S k x) J' := fun x => integral_cell S k (fun J' => G (cell S k x) J')
  simp only [h1]
  rw [integral_cell S k (fun J => ∑ J', S.α k J' * G J J')]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun J' _ => by ring

/-- `∫_{[0,1]^6} G(cell x_0, …, cell x_5) dx = Σ_J Π_t α(J_t) · G(J)`. -/
theorem integral_cell_pi (k : ℕ) (G : (Fin 6 → Lab b k) → ℝ) :
    ∫ x : Fin 6 → I, G (fun t => cell S k (x t)) =
      ∑ J : Fin 6 → Lab b k, (∏ t, S.α k (J t)) * G J := by
  have hm := measurable_cell S k
  have hmap : Measure.map (fun (x : Fin 6 → I) t => cell S k (x t)) volume =
      Measure.pi (fun _ : Fin 6 => Measure.map (cell S k) volume) := by
    rw [volume_pi]
    exact Measure.pi_map_pi (fun _ => hm.aemeasurable)
  have hm6 : Measurable (fun (x : Fin 6 → I) t => cell S k (x t)) :=
    measurable_pi_iff.mpr fun t => hm.comp (measurable_pi_apply t)
  rw [← integral_map hm6.aemeasurable (f := G) (Measurable.of_discrete).aestronglyMeasurable,
    hmap, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod, smul_eq_mul]
  congr 1
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [← measureReal_def, map_measureReal_apply hm (measurableSet_singleton _), volume_real_cell]

/-! ### The values of the step functions -/

omit [∀ i, NeZero (b i)] in
theorem m_le (k : ℕ) (c : Fin 6) (P Q : Lab b k) : S.m k c P Q ≤ S.α k P * S.α k Q := by
  rw [← S.m_sum k P Q]
  exact Finset.single_le_sum (f := fun c => S.m k c P Q) (fun c _ => S.m_nonneg k c P Q)
    (Finset.mem_univ c)

/-- The value `m_c(I,J)/(α(I)α(J))` of `U_{c,k}` on `J_k(I) × J_k(J)` (and `0` if a weight is `0`). -/
def LimSys.v (k : ℕ) (c : Fin 6) (P Q : Lab b k) : ℝ := S.m k c P Q / (S.α k P * S.α k Q)

omit [∀ i, NeZero (b i)] in
theorem v_nonneg (k : ℕ) (c : Fin 6) (P Q : Lab b k) : 0 ≤ S.v k c P Q :=
  div_nonneg (S.m_nonneg k c P Q) (mul_nonneg (S.α_nonneg k P) (S.α_nonneg k Q))

omit [∀ i, NeZero (b i)] in
theorem v_le_one (k : ℕ) (c : Fin 6) (P Q : Lab b k) : S.v k c P Q ≤ 1 :=
  div_le_one_of_le₀ (m_le S k c P Q) (mul_nonneg (S.α_nonneg k P) (S.α_nonneg k Q))

omit [∀ i, NeZero (b i)] in
theorem v_symm (k : ℕ) (c : Fin 6) (P Q : Lab b k) : S.v k c P Q = S.v k c Q P := by
  unfold LimSys.v
  rw [S.m_symm k c P Q, mul_comm]

omit [∀ i, NeZero (b i)] in
theorem m_eq_zero (k : ℕ) (c : Fin 6) (P Q : Lab b k) (h : S.α k P * S.α k Q = 0) :
    S.m k c P Q = 0 :=
  le_antisymm (h ▸ m_le S k c P Q) (S.m_nonneg k c P Q)

omit [∀ i, NeZero (b i)] in
/-- `α(P) α(Q) · U_{c,k}|_{P×Q} = m_c(P,Q)` (also when a weight is `0`). -/
theorem mul_v (k : ℕ) (c : Fin 6) (P Q : Lab b k) :
    S.α k P * S.α k Q * S.v k c P Q = S.m k c P Q := by
  unfold LimSys.v
  by_cases h : S.α k P * S.α k Q = 0
  · rw [m_eq_zero S k c P Q h, h]
    simp
  · rw [mul_comm]
    exact div_mul_cancel₀ _ h

/-! ### The step colour-graphons `U_k` -/

/-- TOP_v2 C.3: the step colour-graphon `U_k = (U_{c,k})_c` (U1). -/
def Uk (k : ℕ) : ColourGraphon where
  W c p := S.v k c (cell S k p.1) (cell S k p.2)
  meas c := measurable_cell_prod S k (S.v k c)
  symm c _ _ := v_symm S k c _ _
  nonneg c _ := v_nonneg S k c _ _
  le_one c _ := v_le_one S k c _ _

/-- (U4): `t_a(U_k) = T_{a,k}`. -/
theorem tdens_Uk (k : ℕ) (a : Fin 6 → Fin 6) : (Uk S k).tdens a = S.T k a :=
  integral_cell_pi S k (fun J => ∏ t, S.v k (a t) (J t) (J (t + 1)))

/-- (U2): `Σ_c U_{c,k} = 1` a.e., in integrated form. -/
theorem integral_abs_sum_Uk (k : ℕ) : ∫ p, |∑ c, (Uk S k).W c p - 1| ∂μ₂ = 0 := by
  refine (integral_cell_prod S k (fun P Q => |∑ c, S.v k c P Q - 1|)).trans ?_
  refine Finset.sum_eq_zero fun P _ => Finset.sum_eq_zero fun Q _ => ?_
  by_cases h : S.α k P * S.α k Q = 0
  · rw [h, zero_mul]
  · have : ∑ c, S.v k c P Q = 1 := by
      unfold LimSys.v
      rw [← Finset.sum_div, S.m_sum, div_self h]
    rw [this, sub_self, abs_zero, mul_zero]

omit [∀ i, NeZero (b i)] in
theorem α_mul_v (k : ℕ) (c : Fin 6) (P Q : Lab b k) :
    S.α k Q * S.v k c P Q = S.m k c P Q / S.α k P := by
  by_cases hQ : S.α k Q = 0
  · rw [hQ, zero_mul, m_eq_zero S k c P Q (by rw [hQ, mul_zero]), zero_div]
  · unfold LimSys.v
    by_cases hP : S.α k P = 0
    · simp [hP]
    · field_simp

/-- (U3): `∫ U_{c,k}(x,y) dy = 1/6` for a.e. `x`, in integrated form. -/
theorem integral_abs_deg_Uk (k : ℕ) (c : Fin 6) :
    ∫ x : I, |(∫ y : I, (Uk S k).W c (x, y)) - 1 / 6| = 0 := by
  have h1 : ∀ x : I, ∫ y : I, (Uk S k).W c (x, y) = ∑ Q, S.α k Q * S.v k c (cell S k x) Q :=
    fun x => integral_cell S k (fun Q => S.v k c (cell S k x) Q)
  simp only [h1]
  refine (integral_cell S k (fun P => |(∑ Q, S.α k Q * S.v k c P Q) - 1 / 6|)).trans ?_
  refine Finset.sum_eq_zero fun P _ => ?_
  by_cases hP : S.α k P = 0
  · rw [hP, zero_mul]
  · have : ∑ Q, S.α k Q * S.v k c P Q = 1 / 6 := by
      simp only [α_mul_v]
      rw [← Finset.sum_div, S.m_deg]
      field_simp
    rw [this, sub_self, abs_zero, mul_zero]

/-- (U5) in the form used for the Pythagoras identity: for `k ≤ l`,
`∫ U_{c,l} U_{c,k} = Σ_{P,Q ∈ 𝕀_k} m_c(P,Q) · m_c(P,Q)/(α(P)α(Q))`. -/
theorem integral_Ul_mul_Uk {k l : ℕ} (h : k ≤ l) (c : Fin 6) :
    ∫ p, (Uk S l).W c p * (Uk S k).W c p ∂μ₂ = ∑ P, ∑ Q, S.m k c P Q * S.v k c P Q := by
  refine (integral_cell_prod S l
    (fun P' Q' => S.v l c P' Q' * S.v k c (proj h P') (proj h Q'))).trans ?_
  have h1 : ∀ P' Q' : Lab b l, S.α l P' * S.α l Q' *
      (S.v l c P' Q' * S.v k c (proj h P') (proj h Q')) =
      S.m l c P' Q' * S.v k c (proj h P') (proj h Q') := by
    intro P' Q'
    rw [← mul_assoc, mul_v]
  simp only [h1]
  rw [sum_fiber2 (proj h) (fun P' Q' => S.m l c P' Q' * S.v k c (proj h P') (proj h Q'))]
  refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
  rw [S.m_proj k l h c P Q, Finset.sum_mul]
  refine Finset.sum_congr rfl fun P' _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun Q' _ => ?_
  by_cases hPQ : proj h P' = P ∧ proj h Q' = Q
  · obtain ⟨rfl, rfl⟩ := hPQ
    simp
  · simp [hPQ]

/-- The Pythagoras identity of C.3 "Convergence": `∫ U_{c,l} U_{c,k} = ∫ U_{c,k} U_{c,k}` for
`k ≤ l`. -/
theorem Uk_orth {k l : ℕ} (h : k ≤ l) (c : Fin 6) :
    ∫ p, (Uk S l).W c p * (Uk S k).W c p ∂μ₂ = ∫ p, (Uk S k).W c p * (Uk S k).W c p ∂μ₂ := by
  rw [integral_Ul_mul_Uk S h, integral_Ul_mul_Uk S (le_refl k)]

/-! ### The cost of a step colour-graphon (U6 and Step 1 of C.5) -/

omit [∀ i, NeZero (b i)] in
/-- `q^A_c` is bi-affine. -/
theorem q_biaffine (A : Finset (Fin 6)) (c : Fin 6) (s t : ℝ) :
    q A c s t = q A c 0 0 + (q A c 1 0 - q A c 0 0) * s + (q A c 0 1 - q A c 0 0) * t +
      (q A c 1 1 - q A c 1 0 - q A c 0 1 + q A c 0 0) * (s * t) := by
  unfold q
  split_ifs <;> ring

omit [∀ i, NeZero (b i)] in
theorem integrable_four {g0 g1 h0 h1 : I → ℝ} (hg0 : Integrable g0) (hg1 : Integrable g1)
    (hh0 : Integrable h0) (hh1 : Integrable h1) (c00 c10 c01 c11 : ℝ) :
    Integrable (fun p : I × I => c00 * (g0 p.1 * h0 p.2) + c10 * (g1 p.1 * h0 p.2) +
      c01 * (g0 p.1 * h1 p.2) + c11 * (g1 p.1 * h1 p.2)) μ₂ :=
  ((((hg0.mul_prod hh0).const_mul c00).add ((hg1.mul_prod hh0).const_mul c10)).add
    ((hg0.mul_prod hh1).const_mul c01)).add ((hg1.mul_prod hh1).const_mul c11)

omit [∀ i, NeZero (b i)] in
theorem integral_four {g0 g1 h0 h1 : I → ℝ} (hg0 : Integrable g0) (hg1 : Integrable g1)
    (hh0 : Integrable h0) (hh1 : Integrable h1) (c00 c10 c01 c11 : ℝ) :
    ∫ p : I × I, (c00 * (g0 p.1 * h0 p.2) + c10 * (g1 p.1 * h0 p.2) +
      c01 * (g0 p.1 * h1 p.2) + c11 * (g1 p.1 * h1 p.2)) ∂μ₂ =
      c00 * ((∫ x, g0 x) * ∫ y, h0 y) + c10 * ((∫ x, g1 x) * ∫ y, h0 y) +
        c01 * ((∫ x, g0 x) * ∫ y, h1 y) + c11 * ((∫ x, g1 x) * ∫ y, h1 y) := by
  have i00 := (hg0.mul_prod hh0).const_mul c00
  have i10 := (hg1.mul_prod hh0).const_mul c10
  have i01 := (hg0.mul_prod hh1).const_mul c01
  have i11 := (hg1.mul_prod hh1).const_mul c11
  have e1 : ∫ p : I × I, (c00 * (g0 p.1 * h0 p.2) + c10 * (g1 p.1 * h0 p.2) +
      c01 * (g0 p.1 * h1 p.2) + c11 * (g1 p.1 * h1 p.2)) ∂μ₂ =
      (∫ p : I × I, (c00 * (g0 p.1 * h0 p.2) + c10 * (g1 p.1 * h0 p.2) +
        c01 * (g0 p.1 * h1 p.2)) ∂μ₂) + ∫ p : I × I, c11 * (g1 p.1 * h1 p.2) ∂μ₂ :=
    integral_add ((i00.add i10).add i01) i11
  have e2 : ∫ p : I × I, (c00 * (g0 p.1 * h0 p.2) + c10 * (g1 p.1 * h0 p.2) +
      c01 * (g0 p.1 * h1 p.2)) ∂μ₂ =
      (∫ p : I × I, (c00 * (g0 p.1 * h0 p.2) + c10 * (g1 p.1 * h0 p.2)) ∂μ₂) +
        ∫ p : I × I, c01 * (g0 p.1 * h1 p.2) ∂μ₂ :=
    integral_add (i00.add i10) i01
  have e3 : ∫ p : I × I, (c00 * (g0 p.1 * h0 p.2) + c10 * (g1 p.1 * h0 p.2)) ∂μ₂ =
      (∫ p : I × I, c00 * (g0 p.1 * h0 p.2) ∂μ₂) + ∫ p : I × I, c10 * (g1 p.1 * h0 p.2) ∂μ₂ :=
    integral_add i00 i10
  rw [e1, e2, e3]
  simp only [integral_const_mul, integral_prod_mul]

/-- (U6) with Step 1 of C.5: for measurable `f : [0,1] → [0,1]` and `ξ(P)` := the average of `f`
on the cell `P` of level `k`:
`cost_{U_k}(f; A) = Σ_c Σ_{P,Q∈𝕀_k} m_c(P,Q) q^A_c(ξ(P), ξ(Q))`, an identity, for every `A`. -/
theorem cost_Uk (k : ℕ) {f : I → ℝ} (hf : Measurable f) (hf01 : ∀ t, f t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ ξ : Lab b k → ℝ, (∀ P, ξ P ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ A : Finset (Fin 6),
      (Uk S k).cost f A = ∑ c, ∑ P, ∑ Q, S.m k c P Q * q A c (ξ P) (ξ Q) := by
  classical
  -- indicator of a cell, and `f` times the indicator
  set g0 : Lab b k → I → ℝ := fun P x => if cell S k x = P then 1 else 0 with hg0
  set g1 : Lab b k → I → ℝ := fun P x => if cell S k x = P then f x else 0 with hg1
  have hm0 : ∀ P, Measurable (g0 P) := fun P =>
    Measurable.ite (measurableSet_cell S k P) measurable_const measurable_const
  have hm1 : ∀ P, Measurable (g1 P) := fun P =>
    Measurable.ite (measurableSet_cell S k P) hf measurable_const
  have hi0 : ∀ P, Integrable (g0 P) := fun P => integrable_of_abs_le (hm0 P) 1 (fun x => by
    simp only [hg0]; split_ifs <;> simp)
  have hi1 : ∀ P, Integrable (g1 P) := fun P => integrable_of_abs_le (hm1 P) 1 (fun x => by
    simp only [hg1]
    split_ifs
    · rw [abs_of_nonneg (hf01 x).1]; exact (hf01 x).2
    · simp)
  have ha : ∀ P, ∫ x, g0 P x = S.α k P := by
    intro P
    have := integral_cell S k (fun P' => if P' = P then (1 : ℝ) else 0)
    simpa [hg0] using this
  have hF0 : ∀ P, 0 ≤ ∫ x, g1 P x := fun P => integral_nonneg fun x => by
    simp only [hg1]; split_ifs
    · exact (hf01 x).1
    · exact le_rfl
  have hF1 : ∀ P, ∫ x, g1 P x ≤ S.α k P := by
    intro P
    rw [← ha P]
    refine integral_mono (hi1 P) (hi0 P) (fun x => ?_)
    simp only [hg0, hg1]
    split_ifs
    · exact (hf01 x).2
    · exact le_rfl
  refine ⟨fun P => (∫ x, g1 P x) / S.α k P,
    fun P => ⟨div_nonneg (hF0 P) (S.α_nonneg k P), div_le_one_of_le₀ (hF1 P) (S.α_nonneg k P)⟩,
    fun A => ?_⟩
  unfold ColourGraphon.cost
  refine Finset.sum_congr rfl fun c => fun _ => ?_
  -- the integrand as a finite sum of products
  have hpt : ∀ p : I × I, (Uk S k).W c p * q A c (f p.1) (f p.2) =
      ∑ P, ∑ Q, S.v k c P Q * (q A c 0 0 * (g0 P p.1 * g0 Q p.2) +
        (q A c 1 0 - q A c 0 0) * (g1 P p.1 * g0 Q p.2) +
        (q A c 0 1 - q A c 0 0) * (g0 P p.1 * g1 Q p.2) +
        (q A c 1 1 - q A c 1 0 - q A c 0 1 + q A c 0 0) * (g1 P p.1 * g1 Q p.2)) := by
    intro p
    rw [Finset.sum_eq_single (cell S k p.1), Finset.sum_eq_single (cell S k p.2)]
    · simp only [hg0, hg1, ite_true]
      rw [q_biaffine A c (f p.1) (f p.2)]
      change S.v k c (cell S k p.1) (cell S k p.2) * _ = _
      ring
    · intro Q _ hQ
      simp [hg0, hg1, Ne.symm hQ]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro P _ hP
      refine Finset.sum_eq_zero fun Q _ => ?_
      simp [hg0, hg1, Ne.symm hP]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [hpt]
  rw [integral_finsetSum _ fun P _ => integrable_finsetSum _ fun Q _ =>
    (integrable_four (hi0 P) (hi1 P) (hi0 Q) (hi1 Q) _ _ _ _).const_mul _]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [integral_finsetSum _ fun Q _ =>
    (integrable_four (hi0 P) (hi1 P) (hi0 Q) (hi1 Q) _ _ _ _).const_mul _]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [integral_const_mul, integral_four (hi0 P) (hi1 P) (hi0 Q) (hi1 Q), ha P, ha Q]
  by_cases h : S.α k P * S.α k Q = 0
  · rw [m_eq_zero S k c P Q h]
    unfold LimSys.v
    rw [m_eq_zero S k c P Q h]
    simp
  · have hP : S.α k P ≠ 0 := left_ne_zero_of_mul h
    have hQ : S.α k Q ≠ 0 := right_ne_zero_of_mul h
    rw [q_biaffine A c ((∫ x, g1 P x) / S.α k P) ((∫ x, g1 Q x) / S.α k Q)]
    unfold LimSys.v
    field_simp

/-! ### The limit -/

/-- TOP_v2 C.3–C.5, the limit side.  For limit statistics `S` there are a colour-graphon `U` and
numbers `η_k → 0` (`η_k = Σ_c ‖U_{c,k} − U_c‖_1`, (C.3.1)) such that `U` satisfies (B1) and (B2),
`t_a(U) ≤ T_{a,k} + η_k` for every bijection `a` (C.4 (B3)(4) with (U4)), and for every measurable
`f : [0,1] → [0,1]` and every `k` there is `ξ : 𝕀_k → [0,1]` with
`|Σ_c Σ_{P,Q} m_c(P,Q) q^A_c(ξ(P),ξ(Q)) − cost_U(f;A)| ≤ η_k` for every `A` (C.5 Steps 1, 2). -/
theorem analytic_side :
    ∃ (U : ColourGraphon) (η : ℕ → ℝ), Tendsto η atTop (𝓝 0) ∧ U.B1 ∧ U.B2 ∧
      (∀ (k : ℕ) (a : Equiv.Perm (Fin 6)), U.tdens a ≤ S.T k a + η k) ∧
      (∀ (k : ℕ) (f : I → ℝ), Measurable f → (∀ t, f t ∈ Set.Icc (0 : ℝ) 1) →
        ∃ ξ : Lab b k → ℝ, (∀ P, ξ P ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ A : Finset (Fin 6),
          |(∑ c, ∑ P, ∑ Q, S.m k c P Q * q A c (ξ P) (ξ Q)) - U.cost f A| ≤ η k) := by
  have hex : ∀ c : Fin 6, ∃ g : I × I → ℝ, Measurable g ∧ (∀ p, g p ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x y, g (x, y) = g (y, x)) ∧
      Tendsto (fun k => ∫ p, |(Uk S k).W c p - g p| ∂μ₂) atTop (𝓝 0) := fun c =>
    exists_symm_limit (fun k => (Uk S k).W c) (fun k => (Uk S k).meas c)
      (fun k p => ⟨(Uk S k).nonneg c p, (Uk S k).le_one c p⟩) (fun k x y => (Uk S k).symm c x y)
      (fun k l h => Uk_orth S h c)
  choose g hgm hg01 hgs hgt using hex
  let U : ColourGraphon := ⟨g, hgm, hgs, fun c p => (hg01 c p).1, fun c p => (hg01 c p).2⟩
  have hη : Tendsto (fun k => dist1 (Uk S k) U) atTop (𝓝 0) := by
    have := tendsto_finsetSum (univ : Finset (Fin 6)) (fun c _ => hgt c)
    simpa [dist1] using this
  refine ⟨U, fun k => dist1 (Uk S k) U, hη, ?_, ?_, ?_, ?_⟩
  · -- (B1)
    have h0 : ∫ p, |∑ c, U.W c p - 1| ∂μ₂ ≤ 0 := by
      refine ge_of_tendsto' hη (fun k => ?_)
      have := integral_abs_sum_sub_one_le U (Uk S k)
      rw [integral_abs_sum_Uk, zero_add, dist1_comm] at this
      exact this
    have h1 : ∫ p, |∑ c, U.W c p - 1| ∂μ₂ = 0 :=
      le_antisymm h0 (integral_nonneg fun p => abs_nonneg _)
    have h2 := (integral_eq_zero_iff_of_nonneg (fun p => abs_nonneg _)
      (integrable_abs_sum_sub_one U)).mp h1
    unfold ColourGraphon.B1
    filter_upwards [h2] with p hp
    have : |∑ c, U.W c p - 1| = 0 := hp
    linarith [abs_eq_zero.mp this]
  · -- (B2)
    intro c
    have h0 : ∫ x : I, |(∫ y : I, U.W c (x, y)) - 1 / 6| ≤ 0 := by
      refine ge_of_tendsto' hη (fun k => ?_)
      have := integral_abs_deg_le U (Uk S k) c
      rw [integral_abs_deg_Uk, zero_add] at this
      refine this.trans ?_
      rw [dist1_comm]
      exact integral_W_sub_le_dist1 U (Uk S k) c
    have h1 : ∫ x : I, |(∫ y : I, U.W c (x, y)) - 1 / 6| = 0 :=
      le_antisymm h0 (integral_nonneg fun p => abs_nonneg _)
    have h2 := (integral_eq_zero_iff_of_nonneg (fun p => abs_nonneg _)
      (integrable_abs_deg U c)).mp h1
    filter_upwards [h2] with x hx
    have : |(∫ y : I, U.W c (x, y)) - 1 / 6| = 0 := hx
    linarith [abs_eq_zero.mp this]
  · -- `t_a(U) ≤ T_{a,k} + η_k`
    intro k a
    have h1 := tdens_sub_le_dist1 U (Uk S k) a
    rw [tdens_Uk, dist1_comm] at h1
    linarith [(abs_le.mp h1).2]
  · -- the cost
    intro k f hf hf01
    obtain ⟨ξ, hξ, hcost⟩ := cost_Uk S k hf hf01
    refine ⟨ξ, hξ, fun A => ?_⟩
    rw [← hcost A]
    exact cost_sub_le (Uk S k) U hf hf01 A

end

end Erdos811.Lim
