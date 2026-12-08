/-
TOP_v2 §1.5 (last line) and B.3 (Lemma B.3, rounding).

* `cost_indVec`: `cost_χ(1_X; A) = 2 · #(bad edges of (X, A)) / N²`, with the bad edges of
  `Erdos811.badGraph` (`Erdos811/L5/Main.lean`), the graph used in Theorem L5;
* `cost_update`: `cost_χ(x; A)` is affine in each coordinate of `x`;
* `exists_cost_indVec_le`: Lemma B.3.
-/
import Erdos811.Top.Defs
import Erdos811.L5.Main

open Finset

namespace Erdos811

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The cost of a 0/1 vector -/

omit [Fintype V] in
/-- `q^A_c(1_X(i), 1_X(j))` is the indicator of "`(i,j)` is bad for `(X, A)`" when `c = χ(ij)`. -/
theorem q_indVec (A : Finset (Fin 6)) (c : Fin 6) (X : Finset V) (i j : V) :
    q A c (indVec X i) (indVec X j) = if (c ∈ A ↔ ¬ (i ∈ X ↔ j ∈ X)) then 1 else 0 :=
  q_ite A c (i ∈ X) (j ∈ X)

/-- `Σ_{i≠j} q^A_{χ(ij)}(1_X(i), 1_X(j)) = 2 · #(bad edges)`. -/
theorem sum_q_indVec (χ : Colouring V) (X : Finset V) (A : Finset (Fin 6)) :
    (∑ i, ∑ j, if h : i ≠ j then q A (χ.get i j h) (indVec X i) (indVec X j) else 0) =
      2 * (#(badGraph χ X A).edgeFinset : ℝ) := by
  have h2 := (badGraph χ X A).sum_degrees_eq_twice_card_edges
  have h3 : (2 * #(badGraph χ X A).edgeFinset : ℝ) = ((∑ v, (badGraph χ X A).degree v : ℕ) : ℝ) := by
    rw [h2]; push_cast; ring
  rw [h3]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i ≠ j
  · rw [dite_eq_left h, q_indVec]
    refine if_congr ?_ rfl rfl
    rw [badGraph_adj]
    exact ⟨fun hb => ⟨h, hb⟩, fun ⟨_, hb⟩ => hb⟩
  · rw [dite_eq_right h]
    have : ¬ (badGraph χ X A).Adj i j := fun ⟨h', _⟩ => h h'
    simp [this]

/-- TOP_v2 §1.5, last line: `cost_χ(1_X; A) = 2 · #(bad edges of (X, A)) / N²`.  The bad edges are
the edges of `badGraph χ X A`, the graph of Theorem L5 (`Erdos811.L5`). -/
theorem cost_indVec (χ : Colouring V) (X : Finset V) (A : Finset (Fin 6)) :
    cost χ (indVec X) A = 2 * (#(badGraph χ X A).edgeFinset : ℝ) / (Fintype.card V : ℝ) ^ 2 := by
  unfold cost
  rw [sum_q_indVec, div_eq_inv_mul]

/-! ### Lemma B.3 -/

omit [Fintype V] in
/-- A function on `ℝ^V` that is affine in each coordinate takes, at some 0/1 vector, a value not
larger than its value at a given point of `[0,1]^V`.  ("Replacing `x_v` by 0 or by 1, whichever
gives the smaller value, does not increase it.  Do this for the vertices one after the other.") -/
theorem exists_indVec_le [Finite V] {F : (V → ℝ) → ℝ}
    (hF : ∀ (x : V → ℝ) (v : V) (s : ℝ), F (Function.update x v s) =
      (1 - s) * F (Function.update x v 0) + s * F (Function.update x v 1))
    (x : V → ℝ) (hx : ∀ v, x v ∈ Set.Icc (0 : ℝ) 1) : ∃ X : Finset V, F (indVec X) ≤ F x := by
  classical
  have := Fintype.ofFinite V
  have key : ∀ S : Finset V, ∃ y : V → ℝ, (∀ v ∈ S, y v = 0 ∨ y v = 1) ∧
      (∀ v, y v ∈ Set.Icc (0 : ℝ) 1) ∧ F y ≤ F x := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨x, by simp, hx, le_rfl⟩
    | insert v S hv ih =>
      obtain ⟨y, hy1, hy2, hy3⟩ := ih
      have h := hF y v (y v)
      rw [Function.update_eq_self] at h
      obtain ⟨h0, h1⟩ := hy2 v
      have hstep : ∀ b : ℝ, (b = 0 ∨ b = 1) → F (Function.update y v b) ≤ F y →
          ∃ y' : V → ℝ, (∀ w ∈ insert v S, y' w = 0 ∨ y' w = 1) ∧
            (∀ w, y' w ∈ Set.Icc (0 : ℝ) 1) ∧ F y' ≤ F x := by
        intro b hb hle
        refine ⟨Function.update y v b, ?_, ?_, hle.trans hy3⟩
        · intro w hw
          by_cases hwv : w = v
          · subst hwv; simpa using hb
          · rw [Function.update_of_ne hwv]
            exact hy1 w ((Finset.mem_insert.mp hw).resolve_left hwv)
        · intro w
          by_cases hwv : w = v
          · subst hwv
            rcases hb with rfl | rfl <;> simp
          · rw [Function.update_of_ne hwv]
            exact hy2 w
      by_cases hle : F (Function.update y v 0) ≤ F (Function.update y v 1)
      · refine hstep 0 (Or.inl rfl) ?_
        rw [h]
        nlinarith [mul_nonneg h0 (sub_nonneg.mpr hle)]
      · have hle' := (not_le.mp hle).le
        refine hstep 1 (Or.inr rfl) ?_
        rw [h]
        nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hle')]
  obtain ⟨y, hy1, -, hy3⟩ := key Finset.univ
  refine ⟨Finset.univ.filter (fun v => y v = 1), ?_⟩
  have hy : indVec (Finset.univ.filter (fun v => y v = 1)) = y := by
    funext v
    rcases hy1 v (Finset.mem_univ v) with h | h <;> simp [indVec, h]
  rwa [hy]

/-- TOP_v2 B.3: "the cost is an affine function of `x_v` when the other coordinates are fixed". -/
theorem cost_update (χ : Colouring V) (A : Finset (Fin 6)) (x : V → ℝ) (v : V) (s : ℝ) :
    cost χ (Function.update x v s) A =
      (1 - s) * cost χ (Function.update x v 0) A + s * cost χ (Function.update x v 1) A := by
  have hterm : ∀ i j : V,
      (if h : i ≠ j then q A (χ.get i j h) (Function.update x v s i) (Function.update x v s j)
        else 0) =
      (1 - s) * (if h : i ≠ j then
          q A (χ.get i j h) (Function.update x v 0 i) (Function.update x v 0 j) else 0) +
        s * (if h : i ≠ j then
          q A (χ.get i j h) (Function.update x v 1 i) (Function.update x v 1 j) else 0) := by
    intro i j
    by_cases h : i ≠ j
    · simp only [dite_eq_left h]
      by_cases hi : i = v
      · have hj : j ≠ v := fun hj => h (hi.trans hj.symm)
        simp only [hi, Function.update_self, Function.update_of_ne hj]
        exact q_affine_left _ _ _ _
      · by_cases hj : j = v
        · simp only [hj, Function.update_self, Function.update_of_ne hi]
          exact q_affine_right _ _ _ _
        · simp only [Function.update_of_ne hi, Function.update_of_ne hj]
          ring
    · simp only [dite_eq_right h]
      ring
  simp only [cost, hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- **Lemma B.3** (TOP_v2 B.3).  For every 6-colouring `χ` of `K_N`, every set `A` of colours and
every `x ∈ [0,1]^V` there is `X ⊆ V` with `cost_χ(1_X; A) ≤ cost_χ(x; A)`. -/
theorem exists_cost_indVec_le (χ : Colouring V) (A : Finset (Fin 6)) (x : V → ℝ)
    (hx : ∀ v, x v ∈ Set.Icc (0 : ℝ) 1) : ∃ X : Finset V, cost χ (indVec X) A ≤ cost χ x A :=
  exists_indVec_le (F := fun y => cost χ y A) (fun y v s => cost_update χ A y v s) x hx

/-- **Lemma B.3**, second form: "that is, the split `(X, A)` has at most `cost_χ(x; A) · N²/2` bad
edges". -/
theorem exists_badGraph_le (χ : Colouring V) (A : Finset (Fin 6)) (x : V → ℝ)
    (hx : ∀ v, x v ∈ Set.Icc (0 : ℝ) 1) :
    ∃ X : Finset V, (#(badGraph χ X A).edgeFinset : ℝ) ≤ cost χ x A * (Fintype.card V : ℝ) ^ 2 / 2 := by
  obtain ⟨X, hX⟩ := exists_cost_indVec_le χ A x hx
  refine ⟨X, ?_⟩
  rw [cost_indVec] at hX
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · have hV : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
    have : #(badGraph χ X A).edgeFinset = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e
      induction e using Sym2.ind with
      | _ u v => exact isEmptyElim u
    simp [this]
  · have hN : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := by positivity
    rw [div_le_iff₀ hN] at hX
    linarith

end Erdos811
