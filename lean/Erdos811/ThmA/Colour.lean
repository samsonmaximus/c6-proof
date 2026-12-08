/-
TOP_v2 A.1: the colour function.  For a colour-graphon with `Σ_c W_c = 1` everywhere,
`col (x, y) z` is the colour `a` with `S_{a−1}(x,y) ≤ z < S_a(x,y)` (`S_a = Σ_{b≤a} W_b`), and
`col (x,y) z = 5` when no such `a` exists (i.e. `z = 1`).  It is jointly measurable and

  `Leb{z : col (x,y) z = a} = W_a(x,y)` for **every** `(x,y)` and `a`   (A.1.1; `volume_col_eq`).

Also `WS G A = Σ_{a∈A} W_a` (the `W_B` of A.0) and `volume_col_mem`.
-/
import Erdos811.Top.Defs

open Finset MeasureTheory
open scoped unitInterval

namespace Erdos811.ThmA

variable (G : ColourGraphon)

/-! ### `W_A = Σ_{a∈A} W_a` -/

/-- TOP_v2 A.0: "`W_B := Σ_{a∈B} W_a` for a set `B` of colours". -/
noncomputable def WS (A : Finset (Fin 6)) (p : I × I) : ℝ := ∑ a ∈ A, G.W a p

theorem WS_nonneg (A : Finset (Fin 6)) (p : I × I) : 0 ≤ WS G A p :=
  Finset.sum_nonneg fun a _ => G.nonneg a p

theorem measurable_WS (A : Finset (Fin 6)) : Measurable (WS G A) :=
  Finset.measurable_sum _ fun a _ => G.meas a

theorem WS_symm (A : Finset (Fin 6)) (x y : I) : WS G A (x, y) = WS G A (y, x) :=
  Finset.sum_congr rfl fun a _ => G.symm a x y

@[simp] theorem WS_singleton (a : Fin 6) (p : I × I) : WS G {a} p = G.W a p := by
  simp [WS]

@[simp] theorem WS_empty (p : I × I) : WS G ∅ p = 0 := by
  simp [WS]

theorem W_le_WS {A : Finset (Fin 6)} {a : Fin 6} (ha : a ∈ A) (p : I × I) : G.W a p ≤ WS G A p :=
  Finset.single_le_sum (f := fun a => G.W a p) (fun b _ => G.nonneg b p) ha

variable {G}

section Sum

variable (hsum : ∀ p, ∑ c, G.W c p = 1)
include hsum

theorem WS_univ (p : I × I) : WS G univ p = 1 := hsum p

/-- TOP_v2 A.0: "`W_{Bᶜ} = 1 − W_B` everywhere". -/
theorem WS_compl (A : Finset (Fin 6)) (p : I × I) : WS G Aᶜ p = 1 - WS G A p := by
  have := Finset.sum_add_sum_compl A fun a => G.W a p
  rw [hsum p] at this
  unfold WS
  linarith

theorem WS_le_one (A : Finset (Fin 6)) (p : I × I) : WS G A p ≤ 1 := by
  have := WS_nonneg G Aᶜ p
  rw [WS_compl hsum] at this
  linarith

end Sum

variable (G)

/-! ### Partial sums and the colour function -/

/-- `cum G k p = Σ_{b < k} W_b(p)`: the partial sum `S_{k−1}` of TOP_v2 A.1. -/
noncomputable def cum (k : ℕ) (p : I × I) : ℝ :=
  ∑ b ∈ univ.filter (fun b : Fin 6 => b.val < k), G.W b p

theorem measurable_cum (k : ℕ) : Measurable (cum G k) :=
  Finset.measurable_sum _ fun a _ => G.meas a

theorem cum_zero (p : I × I) : cum G 0 p = 0 := by
  simp [cum]

theorem cum_succ (a : Fin 6) (p : I × I) : cum G (a.val + 1) p = cum G a.val p + G.W a p := by
  unfold cum
  have h : (univ.filter fun b : Fin 6 => b.val < a.val + 1) =
      insert a (univ.filter fun b : Fin 6 => b.val < a.val) := by
    ext b
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · intro hb
      rcases Nat.lt_succ_iff_lt_or_eq.mp hb with h | h
      · exact Or.inr h
      · exact Or.inl (Fin.ext h)
    · rintro (rfl | h)
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt h
  rw [h, Finset.sum_insert (by simp)]
  ring

theorem cum_le_succ (a : Fin 6) (p : I × I) : cum G a.val p ≤ cum G (a.val + 1) p := by
  rw [cum_succ]
  linarith [G.nonneg a p]

theorem cum_nonneg (k : ℕ) (p : I × I) : 0 ≤ cum G k p :=
  Finset.sum_nonneg fun a _ => G.nonneg a p

theorem cum_six (hsum : ∀ p, ∑ c, G.W c p = 1) (p : I × I) : cum G 6 p = 1 := by
  rw [← hsum p]
  unfold cum
  rw [Finset.filter_true_of_mem fun b _ => b.isLt]

theorem cum_le_one (hsum : ∀ p, ∑ c, G.W c p = 1) (k : ℕ) (p : I × I) : cum G k p ≤ 1 := by
  rw [← hsum p]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun b _ _ => G.nonneg b p

open Classical in
/-- TOP_v2 A.1, **the colour function**: "`col(x,y,z)` is the unique `a` with
`S_{a−1}(x,y) ≤ z < S_a(x,y)` if `z < 1`, and `col(x,y,1) := 5`."  Here: the first `a ≤ 4` with
`z < S_a`, and `5` if there is none. -/
noncomputable def col (p : I × I) (z : I) : Fin 6 :=
  if (z : ℝ) < cum G 1 p then 0
  else if (z : ℝ) < cum G 2 p then 1
  else if (z : ℝ) < cum G 3 p then 2
  else if (z : ℝ) < cum G 4 p then 3
  else if (z : ℝ) < cum G 5 p then 4
  else 5

/-- TOP_v2 A.1: "`col : [0,1]³ → [6]` is Borel". -/
theorem measurable_col : Measurable fun q : (I × I) × I => col G q.1 q.2 := by
  have hlt : ∀ k, MeasurableSet {q : (I × I) × I | (q.2 : ℝ) < cum G k q.1} := fun k =>
    measurableSet_lt (measurable_subtypeVal.comp measurable_snd)
      ((measurable_cum G k).comp measurable_fst)
  unfold col
  exact Measurable.ite (hlt 1) measurable_const <| Measurable.ite (hlt 2) measurable_const <|
    Measurable.ite (hlt 3) measurable_const <| Measurable.ite (hlt 4) measurable_const <|
    Measurable.ite (hlt 5) measurable_const measurable_const

theorem measurable_col_right (p : I × I) : Measurable (col G p) :=
  (measurable_col G).comp (measurable_const.prodMk measurable_id)

/-- The colour classes in terms of the partial sums. -/
theorem col_eq_iff (p : I × I) (z : I) (a : Fin 6) :
    col G p z = a ↔ cum G a.val p ≤ z ∧ (a = 5 ∨ (z : ℝ) < cum G (a.val + 1) p) := by
  have h0 := cum_zero G p
  have m0 := cum_le_succ G 0 p
  have m1 := cum_le_succ G 1 p
  have m2 := cum_le_succ G 2 p
  have m3 := cum_le_succ G 3 p
  have m4 := cum_le_succ G 4 p
  have hz : (0 : ℝ) ≤ z := z.2.1
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, show ((3 : Fin 6) : ℕ) = 3 from rfl,
    show ((4 : Fin 6) : ℕ) = 4 from rfl, show (1 + 1 : ℕ) = 2 from rfl,
    show (2 + 1 : ℕ) = 3 from rfl, show (3 + 1 : ℕ) = 4 from rfl,
    show (4 + 1 : ℕ) = 5 from rfl] at m0 m1 m2 m3 m4
  unfold col
  fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, zero_add,
      show (1 + 1 : ℕ) = 2 from rfl, show (2 + 1 : ℕ) = 3 from rfl,
      show (3 + 1 : ℕ) = 4 from rfl, show (4 + 1 : ℕ) = 5 from rfl] <;>
    split_ifs <;>
    simp only [Fin.reduceEq, false_or, true_or, and_true, false_iff, true_iff, not_and, not_lt,
      Fin.isValue] <;>
    first
      | (constructor <;> linarith)
      | linarith
      | (intro _; linarith)

/-! ### The measure of the colour classes -/

/-- `Leb{z ∈ [0,1] : z < c} = c` for `c ≤ 1` (and `0 ≤ c`; for `c < 0` both sides are 0). -/
theorem volume_lt (c : ℝ) (h1 : c ≤ 1) :
    volume {z : I | (z : ℝ) < c} = ENNReal.ofReal c := by
  rw [unitInterval.volume_apply]
  have h : Subtype.val '' {z : I | (z : ℝ) < c} = Set.Ico 0 c := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.2.1, hz⟩
    · rintro ⟨hx0, hxc⟩
      exact ⟨⟨x, hx0, by linarith⟩, hxc, rfl⟩
  rw [h, Real.volume_Ico, sub_zero]

theorem measurableSet_lt_cum (k : ℕ) (p : I × I) : MeasurableSet {z : I | (z : ℝ) < cum G k p} :=
  measurableSet_lt measurable_subtypeVal measurable_const

/-- TOP_v2 (A.1.1): "`Leb{z : col(x,y,z) = a} = S_a(x,y) − S_{a−1}(x,y) = W_a(x,y)` for **every**
`(x,y)` and `a`." -/
theorem volume_col_eq (hsum : ∀ p, ∑ c, G.W c p = 1) (p : I × I) (a : Fin 6) :
    volume {z : I | col G p z = a} = ENNReal.ofReal (G.W a p) := by
  have hW : G.W a p = cum G (a.val + 1) p - cum G a.val p := by
    rw [cum_succ]; ring
  by_cases ha : a = 5
  · subst ha
    have hset : {z : I | col G p z = 5} = {z : I | (z : ℝ) < cum G 5 p}ᶜ := by
      ext z
      simp only [Set.mem_ofPred_eq, col_eq_iff, true_or, and_true, Set.mem_compl_iff, not_lt]
      rfl
    have h6 : cum G ((5 : Fin 6).val + 1) p = 1 := cum_six G hsum p
    rw [hset, measure_compl (measurableSet_lt_cum G 5 p) (measure_ne_top _ _), measure_univ,
      volume_lt _ (cum_le_one G hsum 5 p), hW, h6,
      ENNReal.ofReal_sub _ (cum_nonneg G _ p), ENNReal.ofReal_one]
    rfl
  · have hset : {z : I | col G p z = a} =
        {z : I | (z : ℝ) < cum G (a.val + 1) p} \ {z : I | (z : ℝ) < cum G a.val p} := by
      ext z
      simp only [Set.mem_ofPred_eq, col_eq_iff, ha, false_or, Set.mem_sdiff, not_lt]
      exact and_comm
    have hsub : {z : I | (z : ℝ) < cum G a.val p} ⊆ {z : I | (z : ℝ) < cum G (a.val + 1) p} :=
      fun z hz => lt_of_lt_of_le hz (cum_le_succ G a p)
    rw [hset, measure_sdiff hsub (measurableSet_lt_cum G _ p).nullMeasurableSet
      (measure_ne_top _ _), volume_lt _ (cum_le_one G hsum _ p),
      volume_lt _ (cum_le_one G hsum _ p), hW,
      ENNReal.ofReal_sub _ (cum_nonneg G _ p)]

/-- The measure of a set of colours: `Leb{z : col(x,y,z) ∈ A} = W_A(x,y)`. -/
theorem volume_col_mem (hsum : ∀ p, ∑ c, G.W c p = 1) (p : I × I) (A : Finset (Fin 6)) :
    volume {z : I | col G p z ∈ A} = ENNReal.ofReal (WS G A p) := by
  have hset : {z : I | col G p z ∈ A} = ⋃ a ∈ A, {z : I | col G p z = a} := by
    ext z
    simp
  have hd : (↑A : Set (Fin 6)).PairwiseDisjoint fun a => {z : I | col G p z = a} := by
    intro a _ b _ hab
    exact Set.disjoint_left.mpr fun z hz hz' => hab (hz.symm.trans hz')
  rw [hset, measure_biUnion_finset hd fun a _ =>
    measurable_col_right G p (measurableSet_singleton a)]
  simp only [volume_col_eq G hsum]
  rw [WS, ENNReal.ofReal_sum_of_nonneg fun a _ => G.nonneg a p]

end Erdos811.ThmA
