/-
Sanity lemmas and examples for the definitions of `Erdos811/Top/Defs.lean`.  Nothing here is used
by the main theorems; the purpose is to show that the definitions say what TOP_v2 §1 says and that
they are not vacuous.

* `ColourGraphon.cost_eq_iterated`: the product integral in `cost` is the iterated integral
  `∫∫ … dy dx`;
* `ColourGraphon.isSplitWrt_iff_ae`: "split w.r.t. `(X, A)`" in the form "`W_c` vanishes a.e. on
  `D_c`" (TOP_v2 §1.2; the form of REDUCTION §1.2 and of `lean/BLUEPRINT.md`, node M1);
* `ColourGraphon.isSplit_iff_ae`: `IsSplit` in the form proposed in `lean/BLUEPRINT.md`;
* `ColourGraphon.b3_iff_bijective`: (B3) with functions `a : Fin 6 → Fin 6` that are bijective;
* `splitExample`: a colour-graphon that satisfies (B1), (B2), (B3) and is split (so the hypotheses
  of `Core` can be satisfied, and `IsSplit` can hold);
* `constExample`: the constant colour-graphon `W_c = 1/6` satisfies (B1), (B2), does not satisfy
  (B3), and is not split (so (B3) and `IsSplit` are not trivially true);
* an evaluation of the finite `cost` on the cyclic colouring of `K₁₃`.
-/
import Erdos811.Top.Rounding

open Finset MeasureTheory
open scoped unitInterval

namespace Erdos811

namespace ColourGraphon

variable (G : ColourGraphon)

/-! ### The integrand of `cost` -/

theorem measurable_integrand {f : I → ℝ} (hf : Measurable f) (A : Finset (Fin 6)) (c : Fin 6) :
    Measurable fun p : I × I => G.W c p * q A c (f p.1) (f p.2) := by
  have h1 : Measurable fun p : I × I => f p.1 := hf.comp measurable_fst
  have h2 : Measurable fun p : I × I => f p.2 := hf.comp measurable_snd
  refine (G.meas c).mul ?_
  by_cases h : c ∈ A
  · simp only [q_of_mem h]
    exact (h1.mul (measurable_const.sub h2)).add ((measurable_const.sub h1).mul h2)
  · simp only [q_of_not_mem h]
    exact (h1.mul h2).add ((measurable_const.sub h1).mul (measurable_const.sub h2))

theorem integrand_nonneg {f : I → ℝ} (hf01 : ∀ t, f t ∈ Set.Icc (0 : ℝ) 1) (A : Finset (Fin 6))
    (c : Fin 6) (p : I × I) : 0 ≤ G.W c p * q A c (f p.1) (f p.2) :=
  mul_nonneg (G.nonneg c p) (q_nonneg A c (hf01 _) (hf01 _))

theorem integrand_le_one {f : I → ℝ} (hf01 : ∀ t, f t ∈ Set.Icc (0 : ℝ) 1) (A : Finset (Fin 6))
    (c : Fin 6) (p : I × I) : G.W c p * q A c (f p.1) (f p.2) ≤ 1 :=
  (mul_le_mul (G.le_one c p) (q_le_one A c (hf01 _) (hf01 _)) (q_nonneg A c (hf01 _) (hf01 _))
    zero_le_one).trans_eq (one_mul 1)

theorem integrable_integrand {f : I → ℝ} (hf : Measurable f) (hf01 : ∀ t, f t ∈ Set.Icc (0 : ℝ) 1)
    (A : Finset (Fin 6)) (c : Fin 6) :
    Integrable (fun p : I × I => G.W c p * q A c (f p.1) (f p.2))
      ((volume : Measure I).prod (volume : Measure I)) := by
  refine Integrable.of_bound (G.measurable_integrand hf A c).aestronglyMeasurable 1
    (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (G.integrand_nonneg hf01 A c p)]
  exact G.integrand_le_one hf01 A c p

/-- The integral over `I × I` in the definition of `cost` is the iterated integral
`Σ_c ∫ (∫ W_c(x,y) q^A_c(f(x), f(y)) dy) dx` (Fubini), for measurable `f : I → [0,1]`. -/
theorem cost_eq_iterated {f : I → ℝ} (hf : Measurable f) (hf01 : ∀ t, f t ∈ Set.Icc (0 : ℝ) 1)
    (A : Finset (Fin 6)) :
    G.cost f A = ∑ c, ∫ x : I, ∫ y : I, G.W c (x, y) * q A c (f x) (f y) := by
  unfold cost
  refine Finset.sum_congr rfl fun c _ => ?_
  exact integral_prod _ (G.integrable_integrand hf hf01 A c)

theorem cost_nonneg {f : I → ℝ} (hf01 : ∀ t, f t ∈ Set.Icc (0 : ℝ) 1) (A : Finset (Fin 6)) :
    0 ≤ G.cost f A :=
  Finset.sum_nonneg fun c _ => integral_nonneg (G.integrand_nonneg hf01 A c)

/-! ### "Split" in the a.e. form -/

theorem measurable_indicator_one {X : Set I} (hX : MeasurableSet X) :
    Measurable (X.indicator (1 : I → ℝ)) := measurable_one.indicator hX

theorem indicator_one_mem_Icc (X : Set I) (t : I) :
    X.indicator (1 : I → ℝ) t ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h : t ∈ X <;> simp [h]

/-- TOP_v2 §1.2: "`W` is split w.r.t. `(X, A)` if `cost_W(1_X; A) = 0`, i.e. `∫ W_c 1_{D_c} = 0` for
every `c`", where `D_c = X×Xᶜ ∪ Xᶜ×X` for `c ∈ A` and `D_c = X² ∪ (Xᶜ)²` for `c ∉ A`.  Here in the
equivalent form: for every `c`, `W_c = 0` a.e. on `D_c`.  The condition `p ∈ D_c` is written
`c ∈ A ↔ ¬ (p.1 ∈ X ↔ p.2 ∈ X)`, the same shape as in `badGraph`. -/
theorem isSplitWrt_iff_ae {X : Set I} (hX : MeasurableSet X) (A : Finset (Fin 6)) :
    G.IsSplitWrt X A ↔ ∀ c, ∀ᵐ p ∂((volume : Measure I).prod (volume : Measure I)),
      (c ∈ A ↔ ¬ (p.1 ∈ X ↔ p.2 ∈ X)) → G.W c p = 0 := by
  classical
  have hf := measurable_indicator_one hX
  have hf01 := indicator_one_mem_Icc X
  unfold IsSplitWrt cost
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun c _ => integral_nonneg (G.integrand_nonneg hf01 A c))]
  simp only [Finset.mem_univ, true_imp_iff]
  refine forall_congr' fun c => ?_
  rw [integral_eq_zero_iff_of_nonneg (G.integrand_nonneg hf01 A c)
    (G.integrable_integrand hf hf01 A c)]
  refine Filter.eventually_congr (ae_of_all _ fun p => ?_)
  simp only [Pi.zero_apply, Set.indicator_apply, Pi.one_apply]
  rw [q_ite]
  by_cases h : (c ∈ A ↔ ¬ (p.1 ∈ X ↔ p.2 ∈ X)) <;> simp [h]

/-- `IsSplit` in the form proposed in `lean/BLUEPRINT.md` (node M1) and used in REDUCTION §1.2:
there are a Borel `X` and a 3-set `A` such that, for every `c`, `W_c` vanishes a.e. on the pairs
that are across (`c ∈ A`), resp. inside a side (`c ∉ A`). -/
theorem isSplit_iff_ae :
    G.IsSplit ↔ ∃ (X : Set I) (A : Finset (Fin 6)), MeasurableSet X ∧ #A = 3 ∧
      ∀ c, ∀ᵐ p ∂((volume : Measure I).prod (volume : Measure I)),
        (if c ∈ A then (p.1 ∈ X ↔ p.2 ∉ X) else (p.1 ∈ X ↔ p.2 ∈ X)) → G.W c p = 0 := by
  have key : ∀ (X : Set I) (A : Finset (Fin 6)) (c : Fin 6) (p : I × I),
      (if c ∈ A then (p.1 ∈ X ↔ p.2 ∉ X) else (p.1 ∈ X ↔ p.2 ∈ X)) ↔
        (c ∈ A ↔ ¬ (p.1 ∈ X ↔ p.2 ∈ X)) := by
    intro X A c p
    by_cases hc : c ∈ A <;> simp only [hc, ↓reduceIte, true_iff, false_iff] <;> tauto
  simp only [key]
  constructor
  · rintro ⟨X, hX, A, hA, h⟩
    exact ⟨X, A, hX, hA, (G.isSplitWrt_iff_ae hX A).mp h⟩
  · rintro ⟨X, A, hX, hA, h⟩
    exact ⟨X, hX, A, hA, (G.isSplitWrt_iff_ae hX A).mpr h⟩

/-- (B3) quantified over bijective functions `a : Fin 6 → Fin 6` instead of `Equiv.Perm (Fin 6)`. -/
theorem b3_iff_bijective :
    G.B3 ↔ ∀ a : Fin 6 → Fin 6, Function.Bijective a → G.tdens a = 0 := by
  constructor
  · intro h a ha
    exact h (Equiv.ofBijective a ha)
  · intro h a
    exact h a a.bijective

end ColourGraphon

/-! ### A split colour-graphon with (B1)–(B3) -/

/-- The left half `[0, 1/2]` of the unit interval. -/
def leftHalf : Set I := {x | (x : ℝ) ≤ 1 / 2}

theorem measurableSet_leftHalf : MeasurableSet leftHalf :=
  measurableSet_le measurable_subtypeVal measurable_const

theorem measurable_mem_leftHalf_iff :
    Measurable fun p : I × I => (p.1 ∈ leftHalf ↔ p.2 ∈ leftHalf) :=
  Measurable.iff (measurableSet_setOfPred.mp (measurable_fst measurableSet_leftHalf))
    (measurableSet_setOfPred.mp (measurable_snd measurableSet_leftHalf))

theorem volume_leftHalf : (volume : Measure I).real leftHalf = 1 / 2 := by
  have h : leftHalf = Set.Iic (⟨1 / 2, by norm_num, by norm_num⟩ : I) := by
    ext x
    exact Iff.rfl
  rw [h, Measure.real, unitInterval.volume_Iic]
  simp

theorem volume_leftHalf_compl : (volume : Measure I).real leftHalfᶜ = 1 / 2 := by
  rw [probReal_compl_eq_one_sub measurableSet_leftHalf, volume_leftHalf]
  norm_num

open Classical in
/-- The colour-graphon with `W_c = 1/3` inside the two halves for `c ∈ {0,1,2}`, `W_c = 1/3`
across the two halves for `c ∈ {3,4,5}`, and `W_c = 0` otherwise. -/
noncomputable def splitExample : ColourGraphon where
  W c p := if (c ∈ ({0, 1, 2} : Finset (Fin 6)) ↔ (p.1 ∈ leftHalf ↔ p.2 ∈ leftHalf)) then 1 / 3 else 0
  meas c := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_setOfPred.mpr (Measurable.iff measurable_const measurable_mem_leftHalf_iff)
  symm c x y := if_congr (by constructor <;> intro h <;> exact h.trans Iff.comm) rfl rfl
  nonneg c p := by
    split_ifs <;> norm_num
  le_one c p := by
    split_ifs <;> norm_num

open Classical in
theorem splitExample_W (c : Fin 6) (p : I × I) :
    splitExample.W c p =
      if (c ∈ ({0, 1, 2} : Finset (Fin 6)) ↔ (p.1 ∈ leftHalf ↔ p.2 ∈ leftHalf)) then 1 / 3 else 0 :=
  rfl

theorem splitExample_B1 : splitExample.B1 := by
  refine ae_of_all _ fun p => ?_
  simp only [splitExample_W, Fin.sum_univ_six]
  by_cases h : (p.1 ∈ leftHalf ↔ p.2 ∈ leftHalf) <;> simp [h] <;> norm_num

theorem splitExample_B2 : splitExample.B2 := by
  classical
  intro c
  refine ae_of_all _ fun x => ?_
  simp only [splitExample_W]
  by_cases h : (c ∈ ({0, 1, 2} : Finset (Fin 6)) ↔ x ∈ leftHalf)
  · have : (fun y : I => if (c ∈ ({0, 1, 2} : Finset (Fin 6)) ↔ (x ∈ leftHalf ↔ y ∈ leftHalf))
        then (1 / 3 : ℝ) else 0) = leftHalf.indicator (fun _ => (1 / 3 : ℝ)) := by
      funext y
      by_cases hy : y ∈ leftHalf <;> by_cases hx : x ∈ leftHalf <;> simp_all
    rw [this, integral_indicator_const _ measurableSet_leftHalf, volume_leftHalf]
    norm_num
  · have : (fun y : I => if (c ∈ ({0, 1, 2} : Finset (Fin 6)) ↔ (x ∈ leftHalf ↔ y ∈ leftHalf))
        then (1 / 3 : ℝ) else 0) = leftHalfᶜ.indicator (fun _ => (1 / 3 : ℝ)) := by
      funext y
      by_cases hy : y ∈ leftHalf <;> by_cases hx : x ∈ leftHalf <;> simp_all
    rw [this, integral_indicator_const _ measurableSet_leftHalf.compl, volume_leftHalf_compl]
    norm_num

/-- A closed 6-walk cannot change sides exactly three times. -/
theorem no_three_changes : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    (if b0 = b1 then 0 else 1) + (if b1 = b2 then 0 else 1) + (if b2 = b3 then 0 else 1) +
      (if b3 = b4 then 0 else 1) + (if b4 = b5 then 0 else 1) + (if b5 = b0 then 0 else 1) ≠ 3 := by
  decide

/-- The integrand of `t_a(splitExample)` vanishes everywhere: a rainbow closed 6-walk has three
edges with colours in `{3,4,5}`, which would have to change sides. -/
theorem splitExample_prod_eq_zero (a : Equiv.Perm (Fin 6)) (x : Fin 6 → I) :
    ∏ t : Fin 6, splitExample.W (a t) (x t, x (t + 1)) = 0 := by
  classical
  by_contra hne
  rw [← Ne, Finset.prod_ne_zero_iff] at hne
  have h : ∀ t, (a t ∈ ({0, 1, 2} : Finset (Fin 6)) ↔ (x t ∈ leftHalf ↔ x (t + 1) ∈ leftHalf)) := by
    intro t
    by_contra h'
    exact hne t (Finset.mem_univ t) (by simp only [splitExample_W]; rw [ite_eq_right h'])
  have hsum : ∑ t : Fin 6, (if a t ∈ ({0, 1, 2} : Finset (Fin 6)) then 0 else 1) = 3 := by
    rw [Equiv.sum_comp a (fun c => if c ∈ ({0, 1, 2} : Finset (Fin 6)) then 0 else 1)]
    decide
  have hsum' : ∑ t : Fin 6, (if a t ∈ ({0, 1, 2} : Finset (Fin 6)) then 0 else 1) =
      ∑ t : Fin 6, (if decide (x t ∈ leftHalf) = decide (x (t + 1) ∈ leftHalf) then 0 else 1) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    refine if_congr ?_ rfl rfl
    rw [h t, decide_eq_decide]
  rw [hsum', Fin.sum_univ_six] at hsum
  exact no_three_changes _ _ _ _ _ _ hsum

theorem splitExample_B3 : splitExample.B3 := by
  intro a
  unfold ColourGraphon.tdens
  simp only [splitExample_prod_eq_zero, integral_zero]

theorem splitExample_isSplit : splitExample.IsSplit := by
  refine ⟨leftHalf, measurableSet_leftHalf, {0, 1, 2}, by decide, ?_⟩
  rw [ColourGraphon.isSplitWrt_iff_ae _ measurableSet_leftHalf]
  intro c
  refine ae_of_all _ fun p hp => ?_
  rw [splitExample_W, ite_eq_right]
  rw [hp]
  tauto

/-- The hypotheses (B1), (B2), (B3) of `Core` are satisfiable, by a split colour-graphon. -/
theorem exists_B1_B2_B3_isSplit : ∃ G : ColourGraphon, G.B1 ∧ G.B2 ∧ G.B3 ∧ G.IsSplit :=
  ⟨splitExample, splitExample_B1, splitExample_B2, splitExample_B3, splitExample_isSplit⟩

/-! ### The constant colour-graphon: (B1), (B2), not (B3), not split -/

/-- The constant colour-graphon `W_c = 1/6`. -/
noncomputable def constExample : ColourGraphon where
  W _ _ := 1 / 6
  meas _ := measurable_const
  symm _ _ _ := rfl
  nonneg _ _ := by norm_num
  le_one _ _ := by norm_num

theorem constExample_B1 : constExample.B1 := by
  refine ae_of_all _ fun p => ?_
  simp [constExample]

theorem constExample_B2 : constExample.B2 := by
  intro c
  refine ae_of_all _ fun x => ?_
  simp [constExample]

theorem constExample_tdens (a : Fin 6 → Fin 6) : constExample.tdens a = (1 / 6) ^ 6 := by
  simp [ColourGraphon.tdens, constExample]

theorem constExample_not_B3 : ¬ constExample.B3 := by
  intro h
  have := h 1
  rw [constExample_tdens] at this
  norm_num at this

/-- `Σ_c q^A_c(s,t) = 3` for a 3-set `A`: the two formulas of `q` add up to 1. -/
theorem sum_q_eq_three {A : Finset (Fin 6)} (hA : #A = 3) (s t : ℝ) : ∑ c, q A c s t = 3 := by
  have hAc : #Aᶜ = 3 := by rw [Finset.card_compl, hA]; rfl
  unfold q
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.filter_mem_eq_inter,
    Finset.univ_inter, hA]
  have : (Finset.univ.filter fun c : Fin 6 => c ∉ A) = Aᶜ := by
    ext c; simp
  rw [this, hAc]
  simp only [nsmul_eq_mul]
  push_cast
  ring

/-- For the constant colour-graphon, every measurable `f : I → [0,1]` and every 3-set `A` have
`cost = 1/2`. -/
theorem constExample_cost {f : I → ℝ} (hf : Measurable f) (hf01 : ∀ t, f t ∈ Set.Icc (0 : ℝ) 1)
    {A : Finset (Fin 6)} (hA : #A = 3) : constExample.cost f A = 1 / 2 := by
  unfold ColourGraphon.cost
  rw [← integral_finsetSum _ fun c _ => constExample.integrable_integrand hf hf01 A c]
  have : ∀ p : I × I, ∑ c, constExample.W c p * q A c (f p.1) (f p.2) = 1 / 2 := by
    intro p
    simp only [constExample]
    rw [← Finset.mul_sum, sum_q_eq_three hA]
    norm_num
  simp [this]

/-- The constant colour-graphon is not split: `IsSplit` is not trivially true. -/
theorem constExample_not_isSplit : ¬ constExample.IsSplit := by
  rintro ⟨X, hX, A, hA, h⟩
  have := constExample_cost (ColourGraphon.measurable_indicator_one hX)
    (ColourGraphon.indicator_one_mem_Icc X) hA
  rw [ColourGraphon.IsSplitWrt] at h
  rw [h] at this
  norm_num at this

/-! ### The finite cost on the cyclic colouring of `K₁₃` -/

/-- `cost_χ(1_X; A) = 2 · 21 / 13²` for the cyclic colouring of `K₁₃`, `X = {0,…,5}`,
`A = {0,1,2}` (21 bad edges, see the `example` in `Erdos811/L5/Main.lean`). -/
example : cost χ13 (indVec {0, 1, 2, 3, 4, 5}) {0, 1, 2} = 42 / 169 := by
  have h : #(badGraph χ13 {0, 1, 2, 3, 4, 5} {0, 1, 2}).edgeFinset = 21 := by decide
  rw [cost_indVec, h]
  norm_num

/-- `cost_χ(x; A) ≥ 0` for `x ∈ [0,1]^V`. -/
theorem cost_nonneg {V : Type*} [Fintype V] [DecidableEq V] (χ : Colouring V) (A : Finset (Fin 6))
    {x : V → ℝ} (hx : ∀ v, x v ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ cost χ x A := by
  unfold cost
  refine mul_nonneg (inv_nonneg.mpr (by positivity))
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
  split_ifs with h
  · exact q_nonneg A _ (hx i) (hx j)
  · exact le_rfl

/-- `cost_χ(x; A) ≤ 1` for `x ∈ [0,1]^V`. -/
theorem cost_le_one {V : Type*} [Fintype V] [DecidableEq V] (χ : Colouring V) (A : Finset (Fin 6))
    {x : V → ℝ} (hx : ∀ v, x v ∈ Set.Icc (0 : ℝ) 1) : cost χ x A ≤ 1 := by
  unfold cost
  have h : (∑ i, ∑ j, if h : i ≠ j then q A (χ.get i j h) (x i) (x j) else 0) ≤
      (Fintype.card V : ℝ) ^ 2 := by
    calc (∑ i, ∑ j, if h : i ≠ j then q A (χ.get i j h) (x i) (x j) else 0)
        ≤ ∑ _i : V, ∑ _j : V, (1 : ℝ) := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          split_ifs with h
          · exact q_le_one A _ (hx i) (hx j)
          · exact zero_le_one
      _ = (Fintype.card V : ℝ) ^ 2 := by simp [sq]
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · simp [h0]
  · have hN : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := by positivity
    rw [inv_mul_le_iff₀ hN]
    simpa using h

/-- The cost of the constant vector `1/2` is `(N−1)/(2N)` for every colouring and every `A`: each
of the `N(N−1)` ordered pairs contributes `q(1/2, 1/2) = 1/2`. -/
theorem cost_half {V : Type*} [Fintype V] [DecidableEq V] (χ : Colouring V) (A : Finset (Fin 6)) :
    cost χ (fun _ => 1 / 2) A =
      ((Fintype.card V : ℝ) ^ 2)⁻¹ * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2) := by
  unfold cost
  congr 1
  have hq : ∀ c : Fin 6, q A c (1 / 2) (1 / 2) = 1 / 2 := by
    intro c; unfold q; split_ifs <;> norm_num
  have : ∀ i : V, (∑ j, if h : i ≠ j then q A (χ.get i j h) (1 / 2) (1 / 2) else 0) =
      ((Fintype.card V : ℝ) - 1) / 2 := by
    intro i
    have h1 : ∀ j : V, (if h : i ≠ j then q A (χ.get i j h) (1 / 2) (1 / 2) else 0) =
        if i ≠ j then (1 / 2 : ℝ) else 0 := by
      intro j
      by_cases h : i ≠ j
      · rw [dite_eq_left h, ite_eq_left h, hq]
      · rw [dite_eq_right h, ite_eq_right h]
    simp only [h1]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    have : (Finset.univ.filter fun j : V => i ≠ j) = Finset.univ.erase i := by
      ext j; simp [eq_comm]
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩)]
    push_cast
    ring
  simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end Erdos811
