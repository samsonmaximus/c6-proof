/-
TOP_v2 Part C, section C.1: Lemma C.2 (bilinear bound from the cut norm) and Lemma C.3 (counting
lemma for closed 6-walks).  Finite; no measure theory.
-/
import Erdos811.Lim.Stepping

open Finset

namespace Erdos811.Lim

variable {V : Type*} [Fintype V]

/-- A linear form on the cube `[0,1]^V` is bounded by its values at the vertices of the cube. -/
theorem abs_linear_le (a : V → ℝ) (M : ℝ) (h : ∀ S : Finset V, |∑ i ∈ S, a i| ≤ M) (f : V → ℝ)
    (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) : |∑ i, a i * f i| ≤ M := by
  classical
  rw [abs_le]
  constructor
  · have h1 := (abs_le.mp (h (univ.filter fun i => a i < 0))).1
    rw [Finset.sum_filter] at h1
    refine h1.trans (Finset.sum_le_sum fun i _ => ?_)
    obtain ⟨h0, h1'⟩ := hf i
    split_ifs with hi
    · nlinarith
    · exact mul_nonneg (not_lt.mp hi) h0
  · have h1 := (abs_le.mp (h (univ.filter fun i => 0 ≤ a i))).2
    rw [Finset.sum_filter] at h1
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) h1
    obtain ⟨h0, h1'⟩ := hf i
    split_ifs with hi
    · nlinarith
    · nlinarith [not_le.mp hi]

/-- TOP_v2 **Lemma C.2** (bilinear bound).  For `F : V×V → ℝ` and `f, g : V → [0,1]`:
`|Σ_{i,j} F(i,j) f(i) g(j)| ≤ N² ‖F‖_□`. -/
theorem bilinear_le {F : V → V → ℝ} {ε : ℝ} (hF : CutLE F ε) {f g : V → ℝ}
    (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) (hg : ∀ j, g j ∈ Set.Icc (0 : ℝ) 1) :
    |∑ i, ∑ j, F i j * f i * g j| ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
  have h1 : ∑ i, ∑ j, F i j * f i * g j = ∑ i, (∑ j, F i j * g j) * f i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1]
  refine abs_linear_le _ _ (fun S => ?_) f hf
  have h2 : ∑ i ∈ S, ∑ j, F i j * g j = ∑ j, (∑ i ∈ S, F i j) * g j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
  rw [h2]
  refine abs_linear_le _ _ (fun T => ?_) g hg
  rw [Finset.sum_comm]
  exact hF S T

theorem CutLE.nonneg {F : V → V → ℝ} {ε : ℝ} (hF : CutLE F ε) :
    0 ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
  have := hF ∅ ∅
  simpa using this

/-- TOP_v2 C.1: `N⁶ t(F) = Σ_{i∈V⁶} Π_{t∈Z_6} F_t(i_t, i_{t+1})` (not normalized). -/
def wsum (F : Fin 6 → V → V → ℝ) : ℝ :=
  ∑ i : Fin 6 → V, ∏ t, F t (i t) (i (t + 1))

/-- `wsum` is invariant under a cyclic shift of the six matrices. -/
theorem wsum_rotate (F : Fin 6 → V → V → ℝ) (s : Fin 6) : wsum (fun t => F (t + s)) = wsum F := by
  unfold wsum
  refine Fintype.sum_equiv ((Equiv.addRight s).arrowCongr (Equiv.refl V)) _ _ (fun i => ?_)
  refine Fintype.prod_equiv (Equiv.addRight s) _ _ (fun t => ?_)
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq,
    Equiv.coe_addRight, Equiv.addRight_symm]
  rw [add_neg_cancel_right, add_right_comm t s 1, add_neg_cancel_right]

/-- An explicit parametrization of `V⁶`, with the coordinates `0, 1` last. -/
def e6 (V : Type*) : (V × V × V × V) × (V × V) ≃ (Fin 6 → V) where
  toFun p := ![p.2.1, p.2.2, p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2]
  invFun i := ((i 2, i 3, i 4, i 5), (i 0, i 1))
  left_inv _ := rfl
  right_inv i := by
    funext t
    fin_cases t <;> rfl

/-- The step of Lemma C.3 at position `0`: if `‖H_0‖_□ ≤ ε` and the five other matrices have values
in `[0,1]`, then `|Σ_i Π_t H_t(i_t,i_{t+1})| ≤ ε N⁶`. -/
theorem abs_wsum_le_of_cut_zero (H : Fin 6 → V → V → ℝ) {ε : ℝ} (hD : CutLE (H 0) ε)
    (hH : ∀ t, t ≠ 0 → ∀ i j, H t i j ∈ Set.Icc (0 : ℝ) 1) :
    |wsum H| ≤ ε * (Fintype.card V : ℝ) ^ 6 := by
  have hexp : ∀ p : (V × V × V × V) × (V × V),
      ∏ t, H t (e6 V p t) (e6 V p (t + 1)) =
        (H 2 p.1.1 p.1.2.1 * H 3 p.1.2.1 p.1.2.2.1 * H 4 p.1.2.2.1 p.1.2.2.2) *
          (H 0 p.2.1 p.2.2 * H 5 p.1.2.2.2 p.2.1 * H 1 p.2.2 p.1.1) := by
    intro p
    rw [Fin.prod_univ_six]
    change H 0 p.2.1 p.2.2 * H 1 p.2.2 p.1.1 * H 2 p.1.1 p.1.2.1 * H 3 p.1.2.1 p.1.2.2.1 *
      H 4 p.1.2.2.1 p.1.2.2.2 * H 5 p.1.2.2.2 p.2.1 = _
    ring
  unfold wsum
  rw [← (e6 V).sum_comp]
  simp only [hexp]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ w : V × V × V × V,
      |∑ ab : V × V, (H 2 w.1 w.2.1 * H 3 w.2.1 w.2.2.1 * H 4 w.2.2.1 w.2.2.2) *
          (H 0 ab.1 ab.2 * H 5 w.2.2.2 ab.1 * H 1 ab.2 w.1)| ≤
        ε * (Fintype.card V : ℝ) ^ 2 := by
    intro w
    rw [← Finset.mul_sum, Fintype.sum_prod_type, abs_mul]
    have hb := bilinear_le hD (f := fun a => H 5 w.2.2.2 a) (g := fun b => H 1 b w.1)
      (fun a => hH 5 (by decide) _ _) (fun b => hH 1 (by decide) _ _)
    obtain ⟨a0, a1⟩ := hH 2 (by decide) w.1 w.2.1
    obtain ⟨b0, b1⟩ := hH 3 (by decide) w.2.1 w.2.2.1
    obtain ⟨c0, c1⟩ := hH 4 (by decide) w.2.2.1 w.2.2.2
    have hC0 : 0 ≤ H 2 w.1 w.2.1 * H 3 w.2.1 w.2.2.1 * H 4 w.2.2.1 w.2.2.2 := by positivity
    have hC1 : H 2 w.1 w.2.1 * H 3 w.2.1 w.2.2.1 * H 4 w.2.2.1 w.2.2.2 ≤ 1 := by
      calc H 2 w.1 w.2.1 * H 3 w.2.1 w.2.2.1 * H 4 w.2.2.1 w.2.2.2 ≤ 1 * 1 * 1 := by gcongr
        _ = 1 := by norm_num
    rw [abs_of_nonneg hC0]
    calc _ ≤ 1 * |∑ a, ∑ b, H 0 a b * H 5 w.2.2.2 a * H 1 b w.1| :=
          mul_le_mul_of_nonneg_right hC1 (abs_nonneg _)
      _ ≤ ε * (Fintype.card V : ℝ) ^ 2 := by rw [one_mul]; exact hb
  calc |∑ w : V × V × V × V, ∑ ab : V × V,
          (H 2 w.1 w.2.1 * H 3 w.2.1 w.2.2.1 * H 4 w.2.2.1 w.2.2.2) *
            (H 0 ab.1 ab.2 * H 5 w.2.2.2 ab.1 * H 1 ab.2 w.1)|
      ≤ ∑ w : V × V × V × V, |∑ ab : V × V,
          (H 2 w.1 w.2.1 * H 3 w.2.1 w.2.2.1 * H 4 w.2.2.1 w.2.2.2) *
            (H 0 ab.1 ab.2 * H 5 w.2.2.2 ab.1 * H 1 ab.2 w.1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _w : V × V × V × V, ε * (Fintype.card V : ℝ) ^ 2 :=
        Finset.sum_le_sum fun w _ => hinner w
    _ = ε * (Fintype.card V : ℝ) ^ 6 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
        push_cast
        ring

/-- Telescoping for a product of six factors. -/
theorem tele6 (p q : Fin 6 → ℝ) :
    ∏ t, p t - ∏ t, q t =
      ∑ s : Fin 6, ∏ t : Fin 6, (if t < s then q t else if t = s then p t - q t else p t) := by
  simp [Fin.prod_univ_six, Fin.sum_univ_six]
  ring

/-- TOP_v2 **Lemma C.3** (counting closed 6-walks, finite; not normalized).  For
`F_t, F′_t : V×V → [0,1]`: `|N⁶ t(F) − N⁶ t(F′)| ≤ N⁶ Σ_s ‖F_s − F′_s‖_□`. -/
theorem counting (F F' : Fin 6 → V → V → ℝ) (hF : ∀ t i j, F t i j ∈ Set.Icc (0 : ℝ) 1)
    (hF' : ∀ t i j, F' t i j ∈ Set.Icc (0 : ℝ) 1) (ε : Fin 6 → ℝ)
    (h : ∀ t, CutLE (fun i j => F t i j - F' t i j) (ε t)) :
    |wsum F - wsum F'| ≤ (∑ t, ε t) * (Fintype.card V : ℝ) ^ 6 := by
  -- the hybrids
  let hyb : Fin 6 → Fin 6 → V → V → ℝ := fun s t i j =>
    if t < s then F' t i j else if t = s then F t i j - F' t i j else F t i j
  have htele : wsum F - wsum F' = ∑ s, wsum (hyb s) := by
    unfold wsum
    rw [← Finset.sum_sub_distrib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact tele6 (fun t => F t (i t) (i (t + 1))) (fun t => F' t (i t) (i (t + 1)))
  have hs : ∀ s, |wsum (hyb s)| ≤ ε s * (Fintype.card V : ℝ) ^ 6 := by
    intro s
    rw [← wsum_rotate (hyb s) s]
    refine abs_wsum_le_of_cut_zero _ ?_ ?_
    · have : hyb s (0 + s) = fun i j => F s i j - F' s i j := by
        funext i j
        simp [hyb]
      rw [this]
      exact h s
    · intro t ht i j
      have hts : t + s ≠ s := by
        intro h'
        exact ht (by simpa using h')
      simp only [hyb, hts, ite_false]
      split_ifs
      · exact hF' _ _ _
      · exact hF _ _ _
  rw [htele, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => hs s)

end Erdos811.Lim
