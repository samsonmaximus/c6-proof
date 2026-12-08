/-
TOP_v2 Part C: **Theorem LIM**, assembled from the finite part (`Lim/Finite.lean`, C.1–C.2) and
the limit part (`Lim/StepGraphon.lean`, C.3–C.5), and its corollary: `Core` implies Erdős Problem
811 for `C₆`.

* `Erdos811.lim : LIM` (`LIM` is the proposition of `Top/Defs.lean`);
* `Erdos811.erdos811_C6_of_Core : Core → (the statement of Erdos811.erdos811_C6)`.
-/
import Erdos811.Lim.Finite
import Erdos811.Lim.StepGraphon
import Erdos811.Top.Main

open Finset Filter Topology MeasureTheory
open scoped unitInterval

namespace Erdos811

namespace Lim

instance (k : ℕ) : NeZero (bseq k) := ⟨(bseq_pos k).ne'⟩

end Lim

open Lim

/-- **Theorem LIM** (TOP_v2 B.2, proved in Part C).  Let `(χ_n)` be balanced 6-colourings of
`K_{N_n}` with `N_n → ∞` and `r(χ_n)/N_n⁶ → 0`.  Then there are `n_1 < n_2 < …` and a
colour-graphon `U` with (B1), (B2), (B3) and the transfer property (TR). -/
theorem lim : LIM := by
  intro N χ hbal hN hr
  -- C.1, C.2: the labellings, the subsequence, the limit statistics
  obtain ⟨φ, S, hφ, hm, hT⟩ := finite_side N χ hbal hN hr
  -- C.3: the limit object, with (B1), (B2)
  obtain ⟨U, η, hη, hB1, hB2, htd, hcost⟩ := analytic_side S
  refine ⟨φ, U, hφ, hB1, hB2, ?_, ?_⟩
  · -- C.4 (B3): `t_a(U) ≤ T_{a,k+1} + η_{k+1} ≤ 6/(k+1) + η_{k+1}` for every `k`
    intro a
    refine le_antisymm ?_ (tdens_nonneg U a)
    have hlim : Tendsto (fun k : ℕ => 6 / ((k : ℝ) + 1) + η (k + 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => 6 / ((k : ℝ) + 1)) atTop (𝓝 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 6
        simpa [div_eq_mul_inv] using this
      have h2 := hη.comp (tendsto_add_atTop_nat 1)
      simpa using h1.add h2
    refine ge_of_tendsto' hlim (fun k => ?_)
    have h1 := htd (k + 1) a
    have h2 := hT k a a.injective
    linarith
  · -- C.5 (TR)
    intro f hf hf01 ε hε
    -- choose `k` with `η_k < ε/2`
    obtain ⟨k, hk⟩ := ((tendsto_order.1 hη).2 (ε / 2) (by positivity)).exists
    obtain ⟨ξ, hξ, hcostk⟩ := hcost k f hf hf01
    -- `θ_{j,k} → 0`
    have hθ : Tendsto (fun j => ∑ c, ∑ P, ∑ Q,
        |mfin (χ (φ j)) (lab (χ (φ j))) k c P Q - S.m k c P Q|) atTop (𝓝 0) := by
      have h1 : ∀ c P Q, Tendsto (fun j =>
          |mfin (χ (φ j)) (lab (χ (φ j))) k c P Q - S.m k c P Q|) atTop (𝓝 0) := fun c P Q => by
        have := ((hm k c P Q).sub_const (S.m k c P Q)).abs
        simpa using this
      have := tendsto_finsetSum (univ : Finset (Fin 6)) (fun c _ =>
        tendsto_finsetSum (univ : Finset (Lab bseq k)) (fun P _ =>
          tendsto_finsetSum (univ : Finset (Lab bseq k)) (fun Q _ => h1 c P Q)))
      simpa using this
    obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp ((tendsto_order.1 hθ).2 (ε / 2) (by positivity))
    refine ⟨j₀, fun j hj => ⟨fun v => ξ (trunc k (lab (χ (φ j)) v)), fun i => hξ _,
      fun A _ => ?_⟩⟩
    -- (f): the cost of `x = ξ ∘ ℓ_{n_j,k}` is an exact finite sum
    rw [cost_eq_sum_mfin]
    have h1 := hcostk A
    have h2 : |(∑ c, ∑ P, ∑ Q, mfin (χ (φ j)) (lab (χ (φ j))) k c P Q * q A c (ξ P) (ξ Q)) -
        ∑ c, ∑ P, ∑ Q, S.m k c P Q * q A c (ξ P) (ξ Q)| ≤
        ∑ c, ∑ P, ∑ Q, |mfin (χ (φ j)) (lab (χ (φ j))) k c P Q - S.m k c P Q| := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun P _ => ?_)
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun Q _ => ?_)
      rw [← sub_mul, abs_mul, abs_of_nonneg (q_nonneg A c (hξ P) (hξ Q))]
      exact mul_le_of_le_one_right (abs_nonneg _) (q_le_one A c (hξ P) (hξ Q))
    have h3 := hj₀ j hj
    calc |(∑ c, ∑ P, ∑ Q, mfin (χ (φ j)) (lab (χ (φ j))) k c P Q * q A c (ξ P) (ξ Q)) -
          U.cost f A|
        ≤ |(∑ c, ∑ P, ∑ Q, mfin (χ (φ j)) (lab (χ (φ j))) k c P Q * q A c (ξ P) (ξ Q)) -
            ∑ c, ∑ P, ∑ Q, S.m k c P Q * q A c (ξ P) (ξ Q)| +
          |(∑ c, ∑ P, ∑ Q, S.m k c P Q * q A c (ξ P) (ξ Q)) - U.cost f A| := abs_sub_le _ _ _
      _ ≤ ε := by linarith

/-- **Core implies Erdős Problem 811 for `C₆`** (TOP_v2, Theorem B2 with Theorem LIM proved): if
every colour-graphon satisfying (B1)–(B3) is split, then for all large `d` every balanced
6-colouring of `K_{6d+1}` has a rainbow 6-cycle. -/
theorem erdos811_C6_of_Core (hCore : Core) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ χ : Colouring (Fin (6 * d + 1)), Balanced d χ → HasRainbowC6 χ :=
  erdos811_C6_of_Core_LIM hCore lim

/-- The conclusion of `erdos811_C6_of_Core` is the statement of the target `erdos811_C6` of
`Statement.lean` (only the type of `erdos811_C6` is used). -/
example (hCore : Core) : type_of% @erdos811_C6 := erdos811_C6_of_Core hCore

/- The same checks on the kernel terms: the type of `lim` is the constant `LIM` of `Top/Defs.lean`,
and the type of `erdos811_C6_of_Core` is `Core → T` where `T` is, as an expression, the type of
`erdos811_C6`.  (The build fails here if the statements ever differ.) -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let some target := env.find? ``Erdos811.erdos811_C6 | throwError "erdos811_C6 not found"
  let some thm := env.find? ``Erdos811.erdos811_C6_of_Core | throwError "theorem not found"
  let some l := env.find? ``Erdos811.lim | throwError "lim not found"
  unless l.type == mkConst ``Erdos811.LIM do throwError "the type of `lim` is not `LIM`"
  match thm.type with
  | .forallE _ hC concl _ =>
    unless hC == mkConst ``Erdos811.Core do throwError "the hypothesis is not `Core`"
    unless concl == target.type do throwError "conclusion differs from the type of erdos811_C6"
    logInfo "lim : LIM and erdos811_C6_of_Core : Core → (the statement of erdos811_C6), checked"
  | _ => throwError "unexpected shape"

end Erdos811
