/-
TOP_v2 A.0: normalisation.  A colour-graphon with (B1) is changed on the `Leb²`-null set
`N₁ = {p : Σ_c W_c(p) ≠ 1}` so that `Σ_c W_c = 1` **everywhere**; (B2), (B3) and "split" are not
affected.

  `normalize G`           the colour-graphon `W°` of A.0;
  `normalize_sum`         `Σ_c W°_c = 1` everywhere;
  `normalize_B2`, `normalize_B3`   (B2), (B3) for `W°`;
  `isSplit_of_normalize`  if `W°` is split, so is `W`.
-/
import Erdos811.Top.Sanity
import Erdos811.ThmA.Trials

open Finset MeasureTheory
open scoped unitInterval

namespace Erdos811.ThmA

/-- TOP_v2 A.0: "`W°_c := W_c` off `N₁`, and on `N₁`: `W°_0 := 1`, `W°_c := 0` for `c ≠ 0`", where
`N₁ := {(x,y) : Σ_c W_c(x,y) ≠ 1}`. -/
noncomputable def normalize (G : ColourGraphon) : ColourGraphon where
  W c p := if ∑ c', G.W c' p = 1 then G.W c p else if c = 0 then 1 else 0
  meas c := by
    have hs : Measurable fun p => ∑ c', G.W c' p :=
      Finset.measurable_sum _ fun c _ => G.meas c
    exact Measurable.ite (measurableSet_eq_fun hs measurable_const) (G.meas c) measurable_const
  symm c x y := by simp only [G.symm _ x y]
  nonneg c p := by
    split_ifs
    · exact G.nonneg c p
    · exact zero_le_one
    · exact le_rfl
  le_one c p := by
    split_ifs
    · exact G.le_one c p
    · exact le_rfl
    · exact zero_le_one

variable (G : ColourGraphon)

/-- TOP_v2 A.0: "`Σ_c W°_c = 1` **everywhere**". -/
theorem normalize_sum (p : I × I) : ∑ c, (normalize G).W c p = 1 := by
  by_cases h : ∑ c', G.W c' p = 1
  · simp [normalize, h]
  · simp [normalize, h]

/-- TOP_v2 A.0: "`W° = W` `Leb²`-a.e." (from (B1)). -/
theorem normalize_ae (h1 : G.B1) :
    ∀ᵐ p ∂((volume : Measure I).prod (volume : Measure I)), ∀ c, (normalize G).W c p = G.W c p := by
  filter_upwards [h1] with p hp c
  simp [normalize, hp]

/-- TOP_v2 A.0: "(B2) holds for `W°`: by Tonelli, for a.e. `x` the section `(N₁)_x` is null". -/
theorem normalize_B2 (h1 : G.B1) (h2 : G.B2) : (normalize G).B2 := by
  intro c
  have h := Measure.ae_ae_of_ae_prod (normalize_ae G h1)
  filter_upwards [h2 c, h] with x hx hxy
  rw [← hx]
  exact integral_congr_ae (hxy.mono fun y hy => hy c)

/-- For `t : Fin 6`, the pair of coordinates `(x t, x (t+1))` of a point of `[0,1]^6` is
distributed as `Leb²`: a null set of pairs has a null preimage. -/
theorem ae_pair {P : I × I → Prop}
    (hP : ∀ᵐ p ∂((volume : Measure I).prod (volume : Measure I)), P p) (t : Fin 6) :
    ∀ᵐ x : Fin 6 → I, P (x t, x (t + 1)) := by
  have he : Function.Injective (![t, t + 1] : Fin 2 → Fin 6) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hij; fin_cases t <;> decide)
  have mp1 := measurePreserving_comp_injective (volume : Measure I) he
  have mp2 := measurePreserving_finTwoArrow (volume : Measure I)
  have h := (mp2.comp mp1).quasiMeasurePreserving.ae hP
  rw [volume_pi]
  filter_upwards [h] with x hx
  exact hx

/-- TOP_v2 A.0: "(B3) holds for `W°`: the two integrands differ only on
`⋃_t {x ∈ [0,1]^6 : (x_t, x_{t+1}) ∈ N₁}`, a `Leb^6`-null set." -/
theorem normalize_B3 (h1 : G.B1) (h3 : G.B3) : (normalize G).B3 := by
  intro a
  rw [← h3 a]
  unfold ColourGraphon.tdens
  refine integral_congr_ae ?_
  have key : ∀ t : Fin 6, ∀ᵐ x : Fin 6 → I,
      ∀ c, (normalize G).W c (x t, x (t + 1)) = G.W c (x t, x (t + 1)) :=
    fun t => ae_pair (normalize_ae G h1) t
  filter_upwards [ae_all_iff.mpr key] with x hx
  exact Finset.prod_congr rfl fun t _ => hx t (a t)

/-- TOP_v2 A.0: "`W` is split iff `W°` is" (the direction used). -/
theorem isSplit_of_normalize (h1 : G.B1) (h : (normalize G).IsSplit) : G.IsSplit := by
  obtain ⟨X, hX, A, hA, hs⟩ := h
  refine ⟨X, hX, A, hA, ?_⟩
  rw [ColourGraphon.isSplitWrt_iff_ae _ hX] at hs ⊢
  intro c
  filter_upwards [hs c, normalize_ae G h1] with p hp hn hcond
  rw [← hn c]
  exact hp hcond

end Erdos811.ThmA
