/-
Lemma 5.4 of `prover/proofs/L5_v3.md`: the Sidorenko inequality for the path with three edges in a
bipartite graph, `e³ ≤ l · r · Σ_{xy ∈ E} deg x · deg y`.

The source proves it with logarithms (AM–GM and Jensen for `t log t`).  Here the proof is the
elementary three-term AM–GM in polynomial form: for `x, y, e ≥ 0`,
`3 e² x y ≤ x² y² + e³ x + e³ y`, applied with `x = l · deg a`, `y = r · deg b`, divided by
`deg a · deg b` and summed over the edges, using `Σ_{ab ∈ E} 1 / deg a ≤ l`.
-/
import Mathlib

open Finset

namespace Erdos811.L5

/-- Three-term AM–GM, polynomial form: `x²y² + e³x + e³y ≥ 3 e² x y` for nonnegative reals. -/
theorem amgm_poly (x y e : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (he : 0 ≤ e) :
    3 * e ^ 2 * (x * y) ≤ x ^ 2 * y ^ 2 + e ^ 3 * x + e ^ 3 * y := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 ≤ s ∧ x = s ^ 2 :=
    ⟨Real.sqrt x, Real.sqrt_nonneg x, (Real.sq_sqrt hx).symm⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t, 0 ≤ t ∧ y = t ^ 2 :=
    ⟨Real.sqrt y, Real.sqrt_nonneg y, (Real.sq_sqrt hy).symm⟩
  have h1 : 0 ≤ e ^ 3 * (s - t) ^ 2 := by positivity
  have h2 : 0 ≤ s * t * (s * t - e) ^ 2 * (s * t + 2 * e) := by positivity
  have h3 : (s ^ 2) ^ 2 * (t ^ 2) ^ 2 + e ^ 3 * s ^ 2 + e ^ 3 * t ^ 2 - 3 * e ^ 2 * (s ^ 2 * t ^ 2)
      = e ^ 3 * (s - t) ^ 2 + s * t * (s * t - e) ^ 2 * (s * t + 2 * e) := by ring
  linarith

/-- If every fibre of `f : F → U` over `a` has at most `dg a` elements, then
`Σ_{t ∈ F} 1 / dg (f t) ≤ |U|`. -/
theorem sum_inv_le {α β : Type*} [DecidableEq α] (U : Finset α) (F : Finset β) (f : β → α)
    (dg : α → ℕ) (hF : ∀ t ∈ F, f t ∈ U) (hL : ∀ a ∈ U, #{t ∈ F | f t = a} ≤ dg a) :
    ∑ t ∈ F, (1 : ℝ) / dg (f t) ≤ #U := by
  rw [← Finset.sum_fiberwise_of_maps_to hF]
  calc ∑ a ∈ U, ∑ t ∈ F with f t = a, (1 : ℝ) / dg (f t)
      = ∑ a ∈ U, (#{t ∈ F | f t = a} : ℝ) / dg a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_congr rfl (fun t ht => by rw [(Finset.mem_filter.mp ht).2])]
        simp [div_eq_mul_inv]
    _ ≤ ∑ a ∈ U, (1 : ℝ) := by
        refine Finset.sum_le_sum fun a ha => ?_
        apply div_le_one_of_le₀
        · exact_mod_cast hL a ha
        · positivity
    _ = #U := by simp

/-- **Lemma 5.4 (Sidorenko for the 3-edge path).**  `F ⊆ U × W` is the edge set of a bipartite
graph; `dL`, `dR` are upper bounds for the degrees (in the application: the degrees).  Then
`|F|³ ≤ |U| · |W| · Σ_{(a,b) ∈ F} dL a · dR b`. -/
theorem sidorenko_P4 {α β : Type*} [DecidableEq α] [DecidableEq β] (U : Finset α) (W : Finset β)
    (F : Finset (α × β)) (hF : F ⊆ U ×ˢ W) (dL : α → ℕ) (dR : β → ℕ)
    (hL : ∀ a ∈ U, #{t ∈ F | t.1 = a} ≤ dL a) (hR : ∀ b ∈ W, #{t ∈ F | t.2 = b} ≤ dR b) :
    #F ^ 3 ≤ #U * #W * ∑ t ∈ F, dL t.1 * dR t.2 := by
  rcases Finset.eq_empty_or_nonempty F with rfl | hne
  · simp
  have hFU : ∀ t ∈ F, t.1 ∈ U := fun t ht => (Finset.mem_product.mp (hF ht)).1
  have hFW : ∀ t ∈ F, t.2 ∈ W := fun t ht => (Finset.mem_product.mp (hF ht)).2
  obtain ⟨t0, ht0⟩ := hne
  have hl : (0 : ℝ) < #U := by
    exact_mod_cast Finset.card_pos.mpr ⟨_, hFU t0 ht0⟩
  have hr : (0 : ℝ) < #W := by
    exact_mod_cast Finset.card_pos.mpr ⟨_, hFW t0 ht0⟩
  have he : (0 : ℝ) < #F := by
    exact_mod_cast Finset.card_pos.mpr ⟨_, ht0⟩
  set e : ℝ := ((#F : ℕ) : ℝ) with he_def
  set l : ℝ := ((#U : ℕ) : ℝ) with hl_def
  set r : ℝ := ((#W : ℕ) : ℝ) with hr_def
  -- degrees at the ends of an edge are positive
  have hposL : ∀ t ∈ F, (1 : ℝ) ≤ dL t.1 := by
    intro t ht
    have : 1 ≤ #{t' ∈ F | t'.1 = t.1} :=
      Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, rfl⟩⟩
    exact_mod_cast this.trans (hL _ (hFU t ht))
  have hposR : ∀ t ∈ F, (1 : ℝ) ≤ dR t.2 := by
    intro t ht
    have : 1 ≤ #{t' ∈ F | t'.2 = t.2} :=
      Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, rfl⟩⟩
    exact_mod_cast this.trans (hR _ (hFW t ht))
  -- pointwise inequality
  have hpt : ∀ t ∈ F, 3 * e ^ 2 * (l * r) ≤
      l ^ 2 * r ^ 2 * ((dL t.1 : ℝ) * dR t.2) + e ^ 3 * l * (1 / (dR t.2 : ℝ))
        + e ^ 3 * r * (1 / (dL t.1 : ℝ)) := by
    intro t ht
    have ha := hposL t ht
    have hb := hposR t ht
    have ha0 : (0 : ℝ) < dL t.1 := by linarith
    have hb0 : (0 : ℝ) < dR t.2 := by linarith
    have h := amgm_poly (l * dL t.1) (r * dR t.2) e (by positivity) (by positivity) he.le
    have hab : (0 : ℝ) < (dL t.1 : ℝ) * dR t.2 := by positivity
    rw [← sub_nonneg]
    have : l ^ 2 * r ^ 2 * ((dL t.1 : ℝ) * dR t.2) + e ^ 3 * l * (1 / (dR t.2 : ℝ))
        + e ^ 3 * r * (1 / (dL t.1 : ℝ)) - 3 * e ^ 2 * (l * r)
        = ((l * dL t.1) ^ 2 * (r * dR t.2) ^ 2 + e ^ 3 * (l * dL t.1) + e ^ 3 * (r * dR t.2)
            - 3 * e ^ 2 * (l * dL t.1 * (r * dR t.2))) / ((dL t.1 : ℝ) * dR t.2) := by
      field_simp
    rw [this]
    apply div_nonneg _ hab.le
    linarith
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have h1 : ∑ t ∈ F, (1 : ℝ) / dL t.1 ≤ l := sum_inv_le U F Prod.fst dL hFU hL
  have h2 : ∑ t ∈ F, (1 : ℝ) / dR t.2 ≤ r := sum_inv_le W F Prod.snd dR hFW hR
  set P : ℝ := ∑ t ∈ F, (dL t.1 : ℝ) * dR t.2 with hP
  have h3 : e ^ 3 * l * (∑ t ∈ F, (1 : ℝ) / dR t.2) ≤ e ^ 3 * l * r :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : e ^ 3 * r * (∑ t ∈ F, (1 : ℝ) / dL t.1) ≤ e ^ 3 * r * l :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h5 : e ^ 3 * (l * r) ≤ l ^ 2 * r ^ 2 * P := by nlinarith
  have h6 : e ^ 3 ≤ l * r * P := by
    have hlr : 0 < l * r := by positivity
    have : (l * r) * e ^ 3 ≤ (l * r) * (l * r * P) := by nlinarith
    exact le_of_mul_le_mul_left this hlr
  have h7 : ((#F ^ 3 : ℕ) : ℝ) ≤ ((#U * #W * ∑ t ∈ F, dL t.1 * dR t.2 : ℕ) : ℝ) := by
    push_cast
    exact h6
  exact_mod_cast h7

end Erdos811.L5
