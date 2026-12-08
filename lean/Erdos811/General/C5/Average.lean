/-
Lane L-LEANC5: the finite averaging (Theorem B of `prover/frontier/C5/NOTES.md` §3, with crude
explicit constants).

Let `col : Fin n → Fin n → Fin 5` be a symmetric colouring of `K_n` (`n = 5d + 1`) in which every
vertex has exactly `d` neighbours of each colour. Sum Lemma C (`lemmaC : Λ₀ ≤ Vdef H`) over all
injective `v : Fin 5 → Fin n`, `H = Hloc col v`:

* vertex symmetrisation: `Σ_v Vdef(H_v) = 120 · Σ_v Tdef(H_v)` (reindex `v ↦ v ∘ π`);
* σ-blocks (`sumK_lb`): for fixed type vertices the sum over the free pair is a Gram form (PSD, since
  `G_s = L_s L_sᵀ`) minus the diagonal, so `Σ ≥ -120 Mσ n⁴`;
* block "one" (`sumK1_lb`): Gram form over ordered pairs minus overlapping pairs, `Σ ≥ -480 M1 n⁴`;
* balance (`sumB_ub`): summing out `u` uses `d - 3 ≤ #{u ∉ {x,v₁,v₂,v₃} : col x u = c} ≤ d`, so
  `Σ ≤ 75 My n⁴`;
* hence `120 · cA · #{v injective, rainbow} ≥ Λ₀ (n)₅ - 120 (120 Mσ + 480 M1 + 75 cC My) n⁴ > 0`
  for `n ≥ 25001`, i.e. `d ≥ 5000` (`main_count`).
-/
import Erdos811.General.C5.Check
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin

open Finset

namespace Erdos811Gen.C5

set_option linter.unusedSectionVars false

/-! ### Gram forms -/

theorem psd_GL (s : Fin 4) {X : Type*} [Fintype X] (w : X → ℤ) (φ : X → Fin 125) :
    0 ≤ ∑ x, ∑ y, w x * w y * GL s (φ x) (φ y) := by
  have h : ∑ x, ∑ y, w x * w y * GL s (φ x) (φ y) =
      ∑ k ∈ range (rk s), (∑ x, w x * Lf s (φ x) k) ^ 2 := by
    calc ∑ x, ∑ y, w x * w y * GL s (φ x) (φ y)
        = ∑ x, ∑ y, ∑ k ∈ range (rk s), (w x * Lf s (φ x) k) * (w y * Lf s (φ y) k) := by
          refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
          rw [GL, mul_sum]
          exact sum_congr rfl fun k _ => by ring
      _ = ∑ x, ∑ k ∈ range (rk s), ∑ y, (w x * Lf s (φ x) k) * (w y * Lf s (φ y) k) :=
          sum_congr rfl fun x _ => sum_comm
      _ = ∑ k ∈ range (rk s), ∑ x, ∑ y, (w x * Lf s (φ x) k) * (w y * Lf s (φ y) k) := sum_comm
      _ = ∑ k ∈ range (rk s), (∑ x, w x * Lf s (φ x) k) ^ 2 :=
          sum_congr rfl fun k _ => by rw [sq, sum_mul_sum]
  rw [h]
  exact sum_nonneg fun k _ => sq_nonneg _

theorem sig_psd (a b c : Fin 5) {X : Type*} [Fintype X] (w : X → ℤ) (φ : X → Fin 125) :
    0 ≤ ∑ x, ∑ y, w x * w y * sig GL a b c (φ x) (φ y) := by
  unfold sig
  split_ifs
  · exact psd_GL 0 w φ
  · exact psd_GL 1 w φ
  · exact psd_GL 2 w φ
  · simp

theorem Mσ_nonneg : 0 ≤ Mσ := by norm_num [Mσ]
theorem M1_nonneg : 0 ≤ M1 := by norm_num [M1]

theorem sig_bound (a b c : Fin 5) (f g : Fin 125) : |sig GL a b c f g| ≤ Mσ := by
  unfold sig
  split_ifs
  · simpa using bound_G 0 f g
  · simpa using bound_G 1 f g
  · simpa using bound_G 2 f g
  · simpa using Mσ_nonneg

theorem G3_bound (f g : Fin 125) : |GL 3 f g| ≤ M1 := by simpa using bound_G 3 f g

/-- A Gram-type form restricted to non-overlapping pairs. -/
theorem pair_lb {X : Type*} [Fintype X] (P : X → Prop) [DecidablePred P] (R : X → X → Prop)
    [∀ x y, Decidable (R x y)] (g : X → X → ℤ)
    (hpsd : 0 ≤ ∑ x, ∑ y, (if P x then (1 : ℤ) else 0) * (if P y then 1 else 0) * g x y)
    (M : ℤ) (hM : ∀ x y, |g x y| ≤ M) :
    -(M * ∑ x, ∑ y, if R x y then (1 : ℤ) else 0) ≤
      ∑ x, ∑ y, if P x ∧ P y ∧ ¬ R x y then g x y else 0 := by
  have key : ∀ x y, (if P x then (1 : ℤ) else 0) * (if P y then 1 else 0) * g x y -
      M * (if R x y then 1 else 0) ≤ if P x ∧ P y ∧ ¬ R x y then g x y else 0 := by
    intro x y
    have h1 := hM x y
    have h2 := le_abs_self (g x y)
    have h3 := abs_nonneg (g x y)
    by_cases hx : P x <;> by_cases hy : P y <;> by_cases hr : R x y <;> simp [hx, hy, hr] <;> linarith
  calc -(M * ∑ x, ∑ y, if R x y then (1 : ℤ) else 0)
      ≤ ∑ x, ∑ y, ((if P x then (1 : ℤ) else 0) * (if P y then 1 else 0) * g x y -
          M * (if R x y then 1 else 0)) := by
        simp only [sum_sub_distrib, mul_sum]
        linarith
    _ ≤ _ := sum_le_sum fun x _ => sum_le_sum fun y _ => key x y

theorem sum_lb_const {X : Type*} [Fintype X] (f : X → ℤ) (c : ℤ) (h : ∀ x, c ≤ f x) :
    (Fintype.card X : ℤ) * c ≤ ∑ x, f x := by
  have := Finset.card_nsmul_le_sum (univ : Finset X) f c (fun x _ => h x)
  simpa [nsmul_eq_mul] using this

theorem sum_ub_const {X : Type*} [Fintype X] (f : X → ℤ) (c : ℤ) (h : ∀ x, f x ≤ c) :
    ∑ x, f x ≤ (Fintype.card X : ℤ) * c := by
  have := Finset.sum_le_card_nsmul (univ : Finset X) f c (fun x _ => h x)
  simpa [nsmul_eq_mul] using this

/-! ### Five-tuples -/

variable {n : ℕ}

/-- `![a,b,c,d,e]` is injective iff the five vertices are distinct. -/
theorem inj5 {X : Type*} (a b c d e : X) :
    Function.Injective ![a, b, c, d, e] ↔
      (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e) := by
  constructor
  · intro h
    have k : ∀ i j : Fin 5, i ≠ j → ![a, b, c, d, e] i ≠ ![a, b, c, d, e] j :=
      fun i j hij hv => hij (h hv)
    exact ⟨k 0 1 (by decide), k 0 2 (by decide), k 0 3 (by decide), k 0 4 (by decide),
      k 1 2 (by decide), k 1 3 (by decide), k 1 4 (by decide), k 2 3 (by decide), k 2 4 (by decide),
      k 3 4 (by decide)⟩
  · rintro ⟨h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩ i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

/-- Sums over functions `Fin 5 → X` as five nested sums. -/
theorem sum_fun5 {X : Type*} [Fintype X] {M : Type*} [AddCommMonoid M] (F : (Fin 5 → X) → M) :
    ∑ v, F v = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F ![a, b, c, d, e] := by
  let e5 : (X × X × X × X × X) ≃ (Fin 5 → X) :=
    { toFun := fun x => ![x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2]
      invFun := fun v => (v 0, v 1, v 2, v 3, v 4)
      left_inv := fun x => rfl
      right_inv := fun v => by funext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e5]
  simp only [Fintype.sum_prod_type]
  rfl

/-- The colouring of `K₅` induced on `v 0, …, v 4`. -/
def Hloc (col : Fin n → Fin n → Fin 5) (v : Fin 5 → Fin n) : Fin 10 → Fin 5 :=
  fun k => col (v (pa k)) (v (pb k))

theorem pa_ne_pb : ∀ k : Fin 10, pa k ≠ pb k := by decide

theorem pidx_spec : ∀ x y : Fin 5, x ≠ y →
    (pa (pidx x y) = x ∧ pb (pidx x y) = y) ∨ (pa (pidx x y) = y ∧ pb (pidx x y) = x) := by decide

theorem vact_Hloc {col : Fin n → Fin n → Fin 5} (hsym : ∀ a b, col a b = col b a)
    (i : Fin 120) (v : Fin 5 → Fin n) : vact (perm i) (Hloc col v) = Hloc col (v ∘ perm i) := by
  funext k
  simp only [vact, Hloc, Function.comp_apply]
  have hne : perm i (pa k) ≠ perm i (pb k) := (nd_perm_inj i).ne (pa_ne_pb k)
  rcases pidx_spec _ _ hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, hsym]

/-- Sum over injective `v`. -/
def Isum (F : (Fin 5 → Fin n) → ℤ) : ℤ := ∑ v ∈ univ.filter Function.Injective, F v

theorem Isum_eq (F : (Fin 5 → Fin n) → ℤ) :
    Isum F = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
      if Function.Injective ![a, b, c, d, e] then F ![a, b, c, d, e] else 0 := by
  rw [Isum, sum_filter, sum_fun5]

theorem Isum_comp (σ : Equiv.Perm (Fin 5)) (F : (Fin 5 → Fin n) → ℤ) :
    Isum (fun v => F (v ∘ σ)) = Isum F := by
  unfold Isum
  rw [sum_filter, sum_filter]
  let e : (Fin 5 → Fin n) ≃ (Fin 5 → Fin n) := Equiv.arrowCongr σ.symm (Equiv.refl _)
  have he : ∀ v, e v = v ∘ σ := fun v => by
    funext k; simp [e, Equiv.arrowCongr_apply]
  refine Fintype.sum_equiv e _ _ fun v => ?_
  have hi := Equiv.injective_comp σ v
  simp only [he, hi]

theorem card_inj : Isum (n := n) (fun _ => 1) = (n.descFactorial 5 : ℤ) := by
  unfold Isum
  rw [sum_const, nsmul_eq_mul, mul_one]
  congr 1
  rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
    Fintype.card_embedding_eq]
  simp

/-! ### The three error terms -/

/-- The σ-block part of `Tdef`. -/
def KH (H : Fin 10 → Fin 5) : ℤ := Kdef GL (H 0) (H 1) (H 4) (H 2) (H 5) (H 7) (H 3) (H 6) (H 8)

/-- The block "one" part of `Tdef`. -/
def K1H (H : Fin 10 → Fin 5) : ℤ := K1def GL (H 0) (H 1) (H 4) (H 2) (H 3) (H 9)

theorem Tdef_split (H : Fin 10 → Fin 5) : Tdef H = cA * rb H - KH H - K1H H + cC * bal H := rfl

theorem ite_sum_fin120 (p : Prop) [Decidable p] (f : Fin 120 → ℤ) :
    (if p then ∑ i, f i else 0) = ∑ i, if p then f i else 0 := by
  split_ifs <;> simp

theorem sum3_comm {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I] (F : X → Y → I → ℤ) :
    ∑ x, ∑ y, ∑ i, F x y i = ∑ i, ∑ x, ∑ y, F x y i := by
  rw [sum_congr rfl fun x _ => sum_comm]
  exact sum_comm

theorem sum_lb_fin (f : Fin n → ℤ) (c : ℤ) (h : ∀ x, c ≤ f x) : (n : ℤ) * c ≤ ∑ x, f x := by
  simpa using sum_lb_const f c h

theorem sum_ub_fin (f : Fin n → ℤ) (c : ℤ) (h : ∀ x, f x ≤ c) : ∑ x, f x ≤ (n : ℤ) * c := by
  simpa using sum_ub_const f c h

theorem sigma_inner (τa τb τc : Fin 5) (φ : Fin n → Fin 125) (P : Fin n → Prop) [DecidablePred P] :
    -(Mσ * n) ≤ ∑ d, ∑ e, if P d ∧ P e ∧ ¬ d = e then sig GL τa τb τc (φ d) (φ e) else 0 := by
  have h := pair_lb P (fun d e => d = e) (fun d e => sig GL τa τb τc (φ d) (φ e))
    (sig_psd τa τb τc (fun x => if P x then (1 : ℤ) else 0) φ) Mσ (fun _ _ => sig_bound _ _ _ _ _)
  have hc : ∑ d : Fin n, ∑ e : Fin n, (if d = e then (1 : ℤ) else 0) = n := by simp
  rw [hc] at h
  exact h

theorem sumK_lb (col : Fin n → Fin n → Fin 5) :
    -(120 * Mσ * (n : ℤ) ^ 4) ≤ Isum fun v => KH (Hloc col v) := by
  rw [Isum_eq]
  have inner : ∀ a b c : Fin n, -(120 * (Mσ * n)) ≤ ∑ d, ∑ e,
      if Function.Injective ![a, b, c, d, e] then KH (Hloc col ![a, b, c, d, e]) else 0 := by
    intro a b c
    by_cases h3 : a ≠ b ∧ a ≠ c ∧ b ≠ c
    · have hiff : ∀ d e : Fin n, Function.Injective ![a, b, c, d, e] ↔
          ((d ≠ a ∧ d ≠ b ∧ d ≠ c) ∧ (e ≠ a ∧ e ≠ b ∧ e ≠ c) ∧ ¬ d = e) := by
        intro d e
        rw [inj5]
        constructor
        · rintro ⟨_, _, h03, h04, _, h13, h14, h23, h24, h34⟩
          exact ⟨⟨Ne.symm h03, Ne.symm h13, Ne.symm h23⟩, ⟨Ne.symm h04, Ne.symm h14, Ne.symm h24⟩, h34⟩
        · rintro ⟨⟨h03, h13, h23⟩, ⟨h04, h14, h24⟩, h34⟩
          exact ⟨h3.1, h3.2.1, Ne.symm h03, Ne.symm h04, h3.2.2, Ne.symm h13, Ne.symm h14,
            Ne.symm h23, Ne.symm h24, h34⟩
      have hKH : ∀ d e : Fin n, KH (Hloc col ![a, b, c, d, e]) = ∑ i : Fin 120,
          sig GL (perm i (col a b)) (perm i (col a c)) (perm i (col b c))
            (fl (perm i (col a d)) (perm i (col b d)) (perm i (col c d)))
            (fl (perm i (col a e)) (perm i (col b e)) (perm i (col c e))) := fun d e => rfl
      simp only [hiff, hKH, ite_sum_fin120]
      rw [sum3_comm]
      have := sum_lb_const (X := Fin 120) _ (-(Mσ * n)) fun i =>
        sigma_inner (perm i (col a b)) (perm i (col a c)) (perm i (col b c))
          (fun x => fl (perm i (col a x)) (perm i (col b x)) (perm i (col c x)))
          (fun x => x ≠ a ∧ x ≠ b ∧ x ≠ c)
      simpa using this
    · have hz : ∀ d e : Fin n, ¬ Function.Injective ![a, b, c, d, e] := by
        intro d e h
        rw [inj5] at h
        exact h3 ⟨h.1, h.2.1, h.2.2.2.2.1⟩
      simp only [hz, ite_false, sum_const_zero]
      have := Mσ_nonneg
      have : (0 : ℤ) ≤ n := by positivity
      nlinarith
  calc -(120 * Mσ * (n : ℤ) ^ 4) = n * (n * (n * (-(120 * (Mσ * n))))) := by ring
    _ ≤ _ := sum_lb_fin _ _ fun a => sum_lb_fin _ _ fun b => sum_lb_fin _ _ fun c => inner a b c

/-- Pairs `(b, c)` of distinct vertices avoiding the root `a`, and overlap of two pairs. -/
def Pr (a : Fin n) (x : Fin n × Fin n) : Prop := x.1 ≠ a ∧ x.2 ≠ a ∧ x.1 ≠ x.2

def Ov (x y : Fin n × Fin n) : Prop := x.1 = y.1 ∨ x.1 = y.2 ∨ x.2 = y.1 ∨ x.2 = y.2

instance (a : Fin n) : DecidablePred (Pr a) := fun x => by unfold Pr; infer_instance
instance : ∀ x y : Fin n × Fin n, Decidable (Ov x y) := fun x y => by unfold Ov; infer_instance

theorem count_Ov : ∑ x : Fin n × Fin n, ∑ y : Fin n × Fin n, (if Ov x y then (1 : ℤ) else 0) ≤ 4 * (n : ℤ) ^ 3 := by
  have gen : ∀ (p q r s : Prop) [Decidable p] [Decidable q] [Decidable r] [Decidable s],
      (if p ∨ q ∨ r ∨ s then (1 : ℤ) else 0) ≤
        (if p then 1 else 0) + (if q then 1 else 0) + (if r then 1 else 0) + (if s then 1 else 0) := by
    intro p q r s _ _ _ _
    by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> by_cases hs : s <;> simp [hp, hq, hr, hs]
  have hpt : ∀ x y : Fin n × Fin n, (if Ov x y then (1 : ℤ) else 0) ≤
      (if x.1 = y.1 then 1 else 0) + (if x.1 = y.2 then 1 else 0) + (if x.2 = y.1 then 1 else 0) +
        (if x.2 = y.2 then 1 else 0) := fun x y => gen _ _ _ _
  have hrow : ∀ x : Fin n × Fin n, ∑ y : Fin n × Fin n, ((if x.1 = y.1 then (1 : ℤ) else 0) +
      (if x.1 = y.2 then 1 else 0) + (if x.2 = y.1 then 1 else 0) + (if x.2 = y.2 then 1 else 0)) =
        4 * n := by
    intro x
    have e1 : ∀ z : Fin n, ∑ y : Fin n × Fin n, (if z = y.1 then (1 : ℤ) else 0) = n := by
      intro z; rw [Fintype.sum_prod_type, sum_comm]; simp
    have e2 : ∀ z : Fin n, ∑ y : Fin n × Fin n, (if z = y.2 then (1 : ℤ) else 0) = n := by
      intro z; rw [Fintype.sum_prod_type]; simp
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, e1, e2, e1, e2]
    ring
  calc ∑ x : Fin n × Fin n, ∑ y : Fin n × Fin n, (if Ov x y then (1 : ℤ) else 0)
      ≤ ∑ x : Fin n × Fin n, (4 * (n : ℤ)) := by
        refine sum_le_sum fun x _ => ?_
        rw [← hrow x]
        exact sum_le_sum fun y _ => hpt x y
    _ = 4 * (n : ℤ) ^ 3 := by simp; ring

theorem one_inner (a : Fin n) (ψ : Fin n × Fin n → Fin 125) :
    -(M1 * (4 * (n : ℤ) ^ 3)) ≤
      ∑ x, ∑ y, if Pr a x ∧ Pr a y ∧ ¬ Ov x y then GL 3 (ψ x) (ψ y) else 0 := by
  have h := pair_lb (Pr a) Ov (fun x y => GL 3 (ψ x) (ψ y))
    (psd_GL 3 (fun x => if Pr a x then (1 : ℤ) else 0) ψ) M1 (fun _ _ => G3_bound _ _)
  have := count_Ov (n := n)
  have := M1_nonneg
  nlinarith

theorem sumK1_lb (col : Fin n → Fin n → Fin 5) :
    -(480 * M1 * (n : ℤ) ^ 4) ≤ Isum fun v => K1H (Hloc col v) := by
  rw [Isum_eq]
  have inner : ∀ a : Fin n, -(120 * (M1 * (4 * (n : ℤ) ^ 3))) ≤ ∑ b, ∑ c, ∑ d, ∑ e,
      if Function.Injective ![a, b, c, d, e] then K1H (Hloc col ![a, b, c, d, e]) else 0 := by
    intro a
    have hiff : ∀ b c d e : Fin n, Function.Injective ![a, b, c, d, e] ↔
        (Pr a (b, c) ∧ Pr a (d, e) ∧ ¬ Ov (b, c) (d, e)) := by
      intro b c d e
      rw [inj5]
      simp only [Pr, Ov, not_or]
      constructor
      · rintro ⟨h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩
        exact ⟨⟨Ne.symm h01, Ne.symm h02, h12⟩, ⟨Ne.symm h03, Ne.symm h04, h34⟩, h13, h14, h23, h24⟩
      · rintro ⟨⟨h01, h02, h12⟩, ⟨h03, h04, h34⟩, h13, h14, h23, h24⟩
        exact ⟨Ne.symm h01, Ne.symm h02, Ne.symm h03, Ne.symm h04, h12, h13, h14, h23, h24, h34⟩
    have hK : ∀ b c d e : Fin n, K1H (Hloc col ![a, b, c, d, e]) = ∑ i : Fin 120,
        GL 3 (fl (perm i (col a b)) (perm i (col a c)) (perm i (col b c)))
          (fl (perm i (col a d)) (perm i (col a e)) (perm i (col d e))) := fun b c d e => rfl
    simp only [hiff, hK, ite_sum_fin120]
    have hpairs : ∀ F : Fin n → Fin n → Fin n → Fin n → ℤ,
        ∑ b, ∑ c, ∑ d, ∑ e, F b c d e = ∑ x : Fin n × Fin n, ∑ y : Fin n × Fin n, F x.1 x.2 y.1 y.2 := by
      intro F
      simp only [Fintype.sum_prod_type]
    rw [hpairs, sum3_comm]
    have := sum_lb_const (X := Fin 120) _ (-(M1 * (4 * (n : ℤ) ^ 3))) fun i =>
      one_inner a (fun x => fl (perm i (col a x.1)) (perm i (col a x.2)) (perm i (col x.1 x.2)))
    simpa using this
  calc -(480 * M1 * (n : ℤ) ^ 4) = n * (-(120 * (M1 * (4 * (n : ℤ) ^ 3)))) := by ring
    _ ≤ _ := sum_lb_fin _ _ inner

/-! ### The balance term -/

theorem My_nonneg : 0 ≤ My := by norm_num [My]

theorem bal_inner {d : ℕ} {col : Fin n → Fin n → Fin 5}
    (hbal : ∀ (x : Fin n) (c' : Fin 5), #(univ.filter fun b => b ≠ x ∧ col x b = c') = d)
    (a c f e : Fin n) :
    ∑ b, (if Function.Injective ![a, b, c, f, e] then
      Bdef (col a b) (col a c) (col a f) (col a e) (col c f) (col c e) (col f e) else 0) ≤ 75 * My := by
  by_cases h4 : a ≠ c ∧ a ≠ f ∧ a ≠ e ∧ c ≠ f ∧ c ≠ e ∧ f ≠ e
  · set Q : Fin n → Prop := fun b => b ≠ a ∧ b ≠ c ∧ b ≠ f ∧ b ≠ e with hQ
    have hiff : ∀ b, Function.Injective ![a, b, c, f, e] ↔ Q b := by
      intro b
      rw [inj5]
      constructor
      · rintro ⟨h01, _, _, _, h12, h13, h14, _, _, _⟩
        exact ⟨Ne.symm h01, h12, h13, h14⟩
      · rintro ⟨h01, h12, h13, h14⟩
        exact ⟨Ne.symm h01, h4.1, h4.2.1, h4.2.2.1, h12, h13, h14, h4.2.2.2.1, h4.2.2.2.2.1,
          h4.2.2.2.2.2⟩
    simp only [hiff]
    rw [← sum_filter]
    set s := univ.filter Q with hs
    set t0 := col a c; set t1 := col a f; set t2 := col a e
    set t3 := col c f; set t4 := col c e; set t5 := col f e
    set N : Fin 5 → ℤ := fun c' => (#(s.filter fun b => col a b = c') : ℤ) with hN
    -- the counts
    have hNb : ∀ c', (d : ℤ) - 3 ≤ N c' ∧ N c' ≤ d := by
      intro c'
      have heq : s.filter (fun b => col a b = c') = univ.filter (fun b => Q b ∧ col a b = c') := by
        rw [hs, filter_filter]
      have hup : #(univ.filter (fun b => Q b ∧ col a b = c')) ≤ d := by
        rw [← hbal a c']
        apply card_le_card
        intro b hb
        simp only [mem_filter, mem_univ, true_and] at hb ⊢
        exact ⟨hb.1.1, hb.2⟩
      have hlo : d ≤ #(univ.filter (fun b => Q b ∧ col a b = c')) + 3 := by
        rw [← hbal a c']
        calc #(univ.filter fun b => b ≠ a ∧ col a b = c')
            ≤ #(univ.filter (fun b => Q b ∧ col a b = c') ∪ {c, f, e}) := by
              apply card_le_card
              intro b hb
              simp only [mem_filter, mem_univ, true_and, mem_union, mem_insert, mem_singleton] at hb ⊢
              by_cases hbc : b = c
              · right; left; exact hbc
              by_cases hbf : b = f
              · right; right; left; exact hbf
              by_cases hbe : b = e
              · right; right; right; exact hbe
              left; exact ⟨⟨hb.1, hbc, hbf, hbe⟩, hb.2⟩
          _ ≤ _ := (card_union_le _ _).trans (Nat.add_le_add_left card_le_three _)
      simp only [hN, heq]
      constructor <;> omega
    -- rewrite the sum
    have hfib : ∑ b ∈ s, Y7 (col a b) t0 t1 t2 t3 t4 t5 = ∑ c', N c' * Y7 c' t0 t1 t2 t3 t4 t5 := by
      rw [← sum_fiberwise' s (col a) (fun c' => Y7 c' t0 t1 t2 t3 t4 t5)]
      simp [hN]
    have hcard : (#s : ℤ) = ∑ c', N c' := by
      have := sum_fiberwise' s (col a) (fun _ => (1 : ℤ))
      simp only [sum_const, nsmul_eq_mul, mul_one] at this
      simp only [hN]
      rw [this]
    have hsum : ∑ b ∈ s, Bdef (col a b) t0 t1 t2 t3 t4 t5 =
        ∑ c', (5 * N c' - ∑ c'', N c'') * Y7 c' t0 t1 t2 t3 t4 t5 := by
      calc ∑ b ∈ s, Bdef (col a b) t0 t1 t2 t3 t4 t5
          = ∑ b ∈ s, (5 * Y7 (col a b) t0 t1 t2 t3 t4 t5 - ∑ c', Y7 c' t0 t1 t2 t3 t4 t5) := rfl
        _ = 5 * ∑ b ∈ s, Y7 (col a b) t0 t1 t2 t3 t4 t5 - (#s : ℤ) * ∑ c', Y7 c' t0 t1 t2 t3 t4 t5 := by
          rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
        _ = 5 * ∑ c', N c' * Y7 c' t0 t1 t2 t3 t4 t5 -
              (∑ c'', N c'') * ∑ c', Y7 c' t0 t1 t2 t3 t4 t5 := by rw [hfib, hcard]
        _ = _ := by
          rw [mul_sum, mul_sum, ← sum_sub_distrib]
          exact sum_congr rfl fun c' _ => by ring
    rw [hsum]
    have hterm : ∀ c' : Fin 5, (5 * N c' - ∑ c'', N c'') * Y7 c' t0 t1 t2 t3 t4 t5 ≤ 15 * My := by
      intro c'
      have hY := bound_Y c' t0 t1 t2 t3 t4 t5
      have hA : |5 * N c' - ∑ c'', N c''| ≤ 15 := by
        rw [Fin.sum_univ_five]
        have := hNb c'; have := hNb 0; have := hNb 1; have := hNb 2; have := hNb 3; have := hNb 4
        rw [abs_le]; constructor <;> linarith
      calc (5 * N c' - ∑ c'', N c'') * Y7 c' t0 t1 t2 t3 t4 t5
          ≤ |(5 * N c' - ∑ c'', N c'') * Y7 c' t0 t1 t2 t3 t4 t5| := le_abs_self _
        _ = |5 * N c' - ∑ c'', N c''| * |Y7 c' t0 t1 t2 t3 t4 t5| := abs_mul _ _
        _ ≤ 15 * My := mul_le_mul hA hY (abs_nonneg _) (by norm_num)
    calc ∑ c', (5 * N c' - ∑ c'', N c'') * Y7 c' t0 t1 t2 t3 t4 t5 ≤ ∑ _c' : Fin 5, 15 * My :=
          sum_le_sum fun c' _ => hterm c'
      _ = 75 * My := by simp; ring
  · have hz : ∀ b : Fin n, ¬ Function.Injective ![a, b, c, f, e] := by
      intro b h
      rw [inj5] at h
      exact h4 ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.2.2⟩
    simp only [hz, ite_false, sum_const_zero]
    have := My_nonneg
    linarith

theorem sumB_ub {d : ℕ} {col : Fin n → Fin n → Fin 5}
    (hbal : ∀ (x : Fin n) (c' : Fin 5), #(univ.filter fun b => b ≠ x ∧ col x b = c') = d) :
    (Isum fun v => bal (Hloc col v)) ≤ 75 * My * (n : ℤ) ^ 4 := by
  rw [Isum_eq]
  have hB : ∀ a b c f e : Fin n, bal (Hloc col ![a, b, c, f, e]) =
      Bdef (col a b) (col a c) (col a f) (col a e) (col c f) (col c e) (col f e) := fun _ _ _ _ _ => rfl
  simp only [hB]
  have hre : ∀ a : Fin n, ∀ F : Fin n → Fin n → Fin n → Fin n → ℤ,
      ∑ b, ∑ c, ∑ f, ∑ e, F b c f e = ∑ c, ∑ f, ∑ e, ∑ b, F b c f e := by
    intro a F
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun f _ => ?_
    rw [sum_comm]
  calc _ = ∑ a : Fin n, ∑ c, ∑ f, ∑ e, ∑ b : Fin n, (if Function.Injective ![a, b, c, f, e] then
          Bdef (col a b) (col a c) (col a f) (col a e) (col c f) (col c e) (col f e) else 0) :=
        sum_congr rfl fun a _ => hre a _
    _ ≤ n * (n * (n * (n * (75 * My)))) :=
        sum_ub_fin _ _ fun a => sum_ub_fin _ _ fun c => sum_ub_fin _ _ fun f =>
          sum_ub_fin _ _ fun e => bal_inner hbal a c f e
    _ = 75 * My * (n : ℤ) ^ 4 := by ring

/-! ### Assembly -/

theorem Isum_Vdef {col : Fin n → Fin n → Fin 5} (hsym : ∀ a b, col a b = col b a) :
    (Isum fun v => Vdef (Hloc col v)) = 120 * Isum fun v => Tdef (Hloc col v) := by
  unfold Vdef
  simp only [vact_Hloc hsym]
  unfold Isum
  rw [sum_comm]
  have : ∀ i : Fin 120, ∑ v ∈ univ.filter Function.Injective, Tdef (Hloc col (v ∘ perm i)) =
      ∑ v ∈ univ.filter Function.Injective, Tdef (Hloc col v) := fun i =>
    Isum_comp (toPerm i) (fun v => Tdef (Hloc col v))
  simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- The explicit constant of the error terms. -/
def Kc : ℤ := 120 * (120 * Mσ + 480 * M1 + 75 * cC * My)

theorem final_ineq (m : ℕ) (hm : 24997 ≤ m) : Kc * ((m : ℤ) + 4) ^ 4 < Λ₀ * (m : ℤ) ^ 5 := by
  have h1 : ((m : ℤ) + 4) * 24997 ≤ (m : ℤ) * 25001 := by
    have : (24997 : ℤ) ≤ m := by exact_mod_cast hm
    linarith
  have h0 : (0 : ℤ) ≤ ((m : ℤ) + 4) * 24997 := by positivity
  have h2 : (((m : ℤ) + 4) * 24997) ^ 4 ≤ ((m : ℤ) * 25001) ^ 4 := pow_le_pow_left₀ h0 h1 4
  have h3 : Kc * 25001 ^ 4 < Λ₀ * 24997 ^ 4 * 24997 := by norm_num [Kc, Mσ, M1, My, cC, Λ₀]
  have hm' : (24997 : ℤ) ≤ m := by exact_mod_cast hm
  have hKc : 0 ≤ Kc := by norm_num [Kc, Mσ, M1, My, cC]
  have hΛ : 0 ≤ Λ₀ * 24997 ^ 4 := by norm_num [Λ₀]
  have hm4 : 0 < (m : ℤ) ^ 4 := by positivity
  have h4 : Kc * 25001 ^ 4 < Λ₀ * 24997 ^ 4 * m :=
    lt_of_lt_of_le h3 (mul_le_mul_of_nonneg_left hm' hΛ)
  have h5 : Kc * (((m : ℤ) + 4) * 24997) ^ 4 ≤ Kc * ((m : ℤ) * 25001) ^ 4 :=
    mul_le_mul_of_nonneg_left h2 hKc
  have h6 : Kc * ((m : ℤ) * 25001) ^ 4 < (Λ₀ * 24997 ^ 4 * m) * (m : ℤ) ^ 4 := by
    have := mul_lt_mul_of_pos_left h4 hm4
    nlinarith
  have h7 : (Kc * ((m : ℤ) + 4) ^ 4) * 24997 ^ 4 < (Λ₀ * (m : ℤ) ^ 5) * 24997 ^ 4 := by
    have e1 : Kc * (((m : ℤ) + 4) * 24997) ^ 4 = (Kc * ((m : ℤ) + 4) ^ 4) * 24997 ^ 4 := by ring
    have e2 : (Λ₀ * 24997 ^ 4 * m) * (m : ℤ) ^ 4 = (Λ₀ * (m : ℤ) ^ 5) * 24997 ^ 4 := by ring
    rw [← e1, ← e2]
    exact lt_of_le_of_lt h5 h6
  exact lt_of_mul_lt_mul_right h7 (by norm_num)

/-- **Finite statement (Theorem B, explicit `d₀ = 5000`).** Let `col` be a symmetric 5-colouring
of `K_{5d+1}` in which every vertex has exactly `d` neighbours of each colour. If `d ≥ 5000`,
some injective `v : Fin 5 → Fin (5d+1)` spans a rainbow 5-cycle `v 0 v 1 v 2 v 3 v 4`; in fact the
number of such `v` is positive (`count_pos`). -/
theorem count_pos (n d : ℕ) (hn : n = 5 * d + 1) (hd : 5000 ≤ d) (col : Fin n → Fin n → Fin 5)
    (hsym : ∀ a b, col a b = col b a)
    (hbal : ∀ (x : Fin n) (c' : Fin 5), #(univ.filter fun b => b ≠ x ∧ col x b = c') = d) :
    0 < Isum fun v => rb (Hloc col v) := by
  have hC : ∀ v : Fin 5 → Fin n, Λ₀ ≤ Vdef (Hloc col v) := fun v => lemmaC _
  have h1 : Λ₀ * (n.descFactorial 5 : ℤ) ≤ Isum fun v => Vdef (Hloc col v) := by
    rw [← card_inj, Isum, Isum, mul_sum]
    exact sum_le_sum fun v _ => by rw [mul_one]; exact hC v
  rw [Isum_Vdef hsym] at h1
  have h2 : (Isum fun v => Tdef (Hloc col v)) = cA * (Isum fun v => rb (Hloc col v)) -
      (Isum fun v => KH (Hloc col v)) - (Isum fun v => K1H (Hloc col v)) +
        cC * (Isum fun v => bal (Hloc col v)) := by
    simp only [Isum, Tdef_split, sum_add_distrib, sum_sub_distrib, mul_sum]
  have hK := sumK_lb col
  have hK1 := sumK1_lb col
  have hB := sumB_ub hbal
  have hdesc : ((n - 4 : ℕ) : ℤ) ^ 5 ≤ (n.descFactorial 5 : ℤ) := by
    have := Nat.pow_sub_le_descFactorial n 5
    have e : n + 1 - 5 = n - 4 := by omega
    rw [e] at this
    exact_mod_cast this
  have hm : 24997 ≤ n - 4 := by omega
  have hfin := final_ineq (n - 4) hm
  have hn4 : ((n - 4 : ℕ) : ℤ) + 4 = n := by push_cast [show 4 ≤ n by omega]; ring
  rw [hn4] at hfin
  have hΛ : (0 : ℤ) ≤ Λ₀ := by norm_num [Λ₀]
  have hcC : (0 : ℤ) < cC := by norm_num [cC]
  have hcA : (0 : ℤ) < cA := by norm_num [cA]
  have hmain : Λ₀ * ((n - 4 : ℕ) : ℤ) ^ 5 ≤ Λ₀ * (n.descFactorial 5 : ℤ) :=
    mul_le_mul_of_nonneg_left hdesc hΛ
  have hcCB : cC * (Isum fun v => bal (Hloc col v)) ≤ cC * (75 * My * (n : ℤ) ^ 4) :=
    mul_le_mul_of_nonneg_left hB hcC.le
  unfold Kc at hfin
  have : 0 < 120 * cA * (Isum fun v => rb (Hloc col v)) := by nlinarith
  have h120 : (0 : ℤ) < 120 * cA := by positivity
  exact pos_of_mul_pos_right this h120.le

theorem exists_rainbow (d : ℕ) (hd : 5000 ≤ d) (col : Fin (5 * d + 1) → Fin (5 * d + 1) → Fin 5)
    (hsym : ∀ a b, col a b = col b a)
    (hbal : ∀ (x : Fin (5 * d + 1)) (c' : Fin 5), #(univ.filter fun b => b ≠ x ∧ col x b = c') = d) :
    ∃ v : Fin 5 → Fin (5 * d + 1), Function.Injective v ∧
      col (v 0) (v 1) ≠ col (v 1) (v 2) ∧ col (v 0) (v 1) ≠ col (v 2) (v 3) ∧
      col (v 0) (v 1) ≠ col (v 3) (v 4) ∧ col (v 0) (v 1) ≠ col (v 0) (v 4) ∧
      col (v 1) (v 2) ≠ col (v 2) (v 3) ∧ col (v 1) (v 2) ≠ col (v 3) (v 4) ∧
      col (v 1) (v 2) ≠ col (v 0) (v 4) ∧ col (v 2) (v 3) ≠ col (v 3) (v 4) ∧
      col (v 2) (v 3) ≠ col (v 0) (v 4) ∧ col (v 3) (v 4) ≠ col (v 0) (v 4) := by
  have h := count_pos (5 * d + 1) d rfl hd col hsym hbal
  unfold Isum at h
  obtain ⟨v, hv, hne⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
  refine ⟨v, (mem_filter.mp hv).2, ?_⟩
  unfold rb at hne
  split_ifs at hne with hr
  · exact hr
  · exact absurd rfl hne

end Erdos811Gen.C5
