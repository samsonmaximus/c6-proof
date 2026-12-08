/-
TOP_v2 Part C, section C.3, "Intervals": the nested partitions of `[0,1]` into intervals
`J_k(I)` of length `α(I)`.

Here the partition of level `k` is given by a measurable map `cell S k : I → Lab b k` (the cell
containing `x`); the interval `J_k(J)` is the fibre `cell S k ⁻¹' {J}` (up to the point `1`).
The maps are `cell S k = trunc k ∘ code S` for one map `code S : I → Dig b`, so the nestedness
`proj h (cell S l x) = cell S k x` holds by definition.  The digits are defined by recursion: digit
`k` of `x` is the position of `x − lo k (cell k x)` among the partial sums of the weights of the
children of `cell k x` (`lo k J` is the left endpoint of `J_k(J)`).

Main results: `measurable_cell`, `volume_cell : volume (cell S k ⁻¹' {J}) = ofReal (α k J)`, and the
integral formulas `integral_cell`, `integral_cell_prod`, `integral_cell_pi`.
-/
import Erdos811.Lim.Labels

open Finset MeasureTheory
open scoped unitInterval

namespace Erdos811.Lim

noncomputable section

/-! ### Partial sums and the position of a point among them -/

/-- `Σ_{i < r} w i`. -/
def psum {n : ℕ} (w : Fin n → ℝ) (r : ℕ) : ℝ := ∑ i : Fin n, if (i : ℕ) < r then w i else 0

theorem psum_zero {n : ℕ} (w : Fin n → ℝ) : psum w 0 = 0 := by simp [psum]

theorem psum_top {n : ℕ} (w : Fin n → ℝ) : psum w n = ∑ i, w i := by
  simp [psum]

theorem psum_succ {n : ℕ} (w : Fin n → ℝ) (r : Fin n) : psum w (r + 1) = psum w r + w r := by
  unfold psum
  have : ∀ i : Fin n, (if (i : ℕ) < r + 1 then w i else 0) =
      (if (i : ℕ) < r then w i else 0) + (if i = r then w i else 0) := by
    intro i
    by_cases h1 : (i : ℕ) < r
    · have : i ≠ r := fun h => by rw [h] at h1; exact lt_irrefl _ h1
      simp [h1, Nat.lt_succ_of_lt h1, this]
    · by_cases h2 : i = r
      · simp [h2]
      · have : ¬ (i : ℕ) < r + 1 := by
          intro h3
          exact h2 (Fin.ext (by omega))
        simp [h1, h2, this]
  simp only [this, Finset.sum_add_distrib]
  simp

theorem psum_mono {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {r r' : ℕ} (h : r ≤ r') :
    psum w r ≤ psum w r' := by
  unfold psum
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h1 : (i : ℕ) < r
  · simp [h1, lt_of_lt_of_le h1 h]
  · simp only [h1, ite_false]
    split_ifs
    · exact hw i
    · exact le_rfl

theorem psum_nonneg {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (r : ℕ) : 0 ≤ psum w r := by
  rw [← psum_zero w]
  exact psum_mono hw (Nat.zero_le r)

/-- The index `r` with `psum w r ≤ t < psum w (r+1)` (and `0` if there is none). -/
def pick {n : ℕ} [NeZero n] (w : Fin n → ℝ) (t : ℝ) : Fin n :=
  if h : ∃ r : Fin n, psum w r ≤ t ∧ t < psum w (r + 1) then Classical.choose h else 0

theorem pick_unique {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {t : ℝ} {r r' : Fin n}
    (h : psum w r ≤ t ∧ t < psum w (r + 1)) (h' : psum w r' ≤ t ∧ t < psum w (r' + 1)) :
    r = r' := by
  apply Fin.ext
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := psum_mono hw (Nat.succ_le_of_lt hlt)
    linarith [h.2, h'.1]
  · have := psum_mono hw (Nat.succ_le_of_lt hlt)
    linarith [h'.2, h.1]

theorem pick_exists {n : ℕ} {w : Fin n → ℝ} {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t < psum w n) : ∃ r : Fin n, psum w r ≤ t ∧ t < psum w (r + 1) := by
  classical
  have hex : ∃ r : ℕ, t < psum w (r + 1) := ⟨n, by
    have : psum w (n + 1) = psum w n := by
      unfold psum
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [i.2, Nat.lt_succ_of_lt i.2]
    rw [this]; exact h1⟩
  have hfind := Nat.find_spec hex
  have hlt : Nat.find hex < n := by
    by_contra hge
    have hn : 0 < n := by
      by_contra h0'
      have : n = 0 := by omega
      subst this
      simp [psum] at h1
      exact absurd h1 (not_lt.mpr h0)
    have hm := Nat.find_min' hex (m := n - 1) (by
      have : n - 1 + 1 = n := by omega
      rw [this]; exact h1)
    omega
  refine ⟨⟨Nat.find hex, hlt⟩, ?_, hfind⟩
  by_cases hz : Nat.find hex = 0
  · simp only [hz, psum_zero]
    exact h0
  · have hm := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
    have : Nat.find hex - 1 + 1 = Nat.find hex := by omega
    rw [this] at hm
    exact not_lt.mp hm

theorem pick_eq_iff {n : ℕ} [NeZero n] {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t < psum w n) (r : Fin n) :
    pick w t = r ↔ psum w r ≤ t ∧ t < psum w (r + 1) := by
  have hex := pick_exists h0 h1
  have hp : pick w t = Classical.choose hex := by
    unfold pick
    split_ifs
    rfl
  constructor
  · intro h
    rw [← h, hp]
    exact Classical.choose_spec hex
  · intro h
    rw [hp]
    exact pick_unique hw (Classical.choose_spec hex) h

/-! ### Children of a label -/

variable {b : ℕ → ℕ}

/-- The child `(J, r)` of a label `J` of level `k`. -/
def snoc {k : ℕ} (J : Lab b k) (r : Fin (b k)) : Lab b (k + 1) :=
  Fin.snoc (α := fun i : Fin (k + 1) => Fin (b i)) J r

theorem proj_snoc {k : ℕ} (J : Lab b k) (r : Fin (b k)) : proj (Nat.le_succ k) (snoc J r) = J := by
  funext i
  exact Fin.snoc_castSucc (α := fun i : Fin (k + 1) => Fin (b i)) r J i

theorem snoc_last {k : ℕ} (J : Lab b k) (r : Fin (b k)) : snoc J r (Fin.last k) = r :=
  Fin.snoc_last (α := fun i : Fin (k + 1) => Fin (b i)) r J

theorem snoc_proj {k : ℕ} (J : Lab b (k + 1)) :
    snoc (proj (Nat.le_succ k) J) (J (Fin.last k)) = J :=
  Fin.snoc_init_self (α := fun i : Fin (k + 1) => Fin (b i)) J

theorem eq_snoc_iff {k : ℕ} (J' : Lab b (k + 1)) (J : Lab b k) (r : Fin (b k)) :
    J' = snoc J r ↔ proj (Nat.le_succ k) J' = J ∧ J' (Fin.last k) = r := by
  constructor
  · rintro rfl
    exact ⟨proj_snoc J r, snoc_last J r⟩
  · rintro ⟨rfl, rfl⟩
    exact (snoc_proj J').symm

/-- A sum over the labels above `J` is a sum over the children of `J`. -/
theorem sum_fiber_snoc {k : ℕ} (J : Lab b k) (F : Lab b (k + 1) → ℝ) :
    ∑ J' : Lab b (k + 1), (if proj (Nat.le_succ k) J' = J then F J' else 0) =
      ∑ r : Fin (b k), F (snoc J r) := by
  classical
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun J' _ => J' (Fin.last k)) (fun r _ => snoc J r) ?_ ?_ ?_ ?_ ?_
  · intro J' _; exact Finset.mem_univ _
  · intro r _
    simp [proj_snoc]
  · intro J' hJ'
    have := (Finset.mem_filter.mp hJ').2
    rw [← this]
    exact snoc_proj J'
  · intro r _
    exact snoc_last J r
  · intro J' hJ'
    have := (Finset.mem_filter.mp hJ').2
    rw [← this, snoc_proj J']

/-! ### Left endpoints, digits, cells -/

variable (S : LimSys b)

/-- The weights of the children of `J`. -/
def wt (k : ℕ) (J : Lab b k) : Fin (b k) → ℝ := fun r => S.α (k + 1) (snoc J r)

theorem wt_nonneg (k : ℕ) (J : Lab b k) (r : Fin (b k)) : 0 ≤ wt S k J r := S.α_nonneg _ _

/-- (a): the weights of the children of `J` sum to `α(J)`. -/
theorem sum_wt (k : ℕ) (J : Lab b k) : ∑ r, wt S k J r = S.α k J := by
  rw [S.α_proj k (k + 1) (Nat.le_succ k) J, sum_fiber_snoc]
  rfl

theorem psum_wt_top (k : ℕ) (J : Lab b k) : psum (wt S k J) (b k) = S.α k J := by
  rw [psum_top, sum_wt]

/-- TOP_v2 C.3: the left endpoint `a_k(J)` of the interval `J_k(J)`. -/
def lo : (k : ℕ) → Lab b k → ℝ
  | 0, _ => 0
  | k + 1, J => lo k (proj (Nat.le_succ k) J) +
      psum (wt S k (proj (Nat.le_succ k) J)) (J (Fin.last k))

theorem lo_nonneg : ∀ (k : ℕ) (J : Lab b k), 0 ≤ lo S k J
  | 0, _ => le_rfl
  | k + 1, _ => add_nonneg (lo_nonneg k _) (psum_nonneg (wt_nonneg S k _) _)

theorem lo_add_le : ∀ (k : ℕ) (J : Lab b k), lo S k J + S.α k J ≤ 1
  | 0, J => by simp [lo, S.α_zero J]
  | k + 1, J => by
    have h1 := lo_add_le k (proj (Nat.le_succ k) J)
    have h2 : S.α (k + 1) J = wt S k (proj (Nat.le_succ k) J) (J (Fin.last k)) := by
      unfold wt
      rw [snoc_proj]
    have h3 := psum_succ (wt S k (proj (Nat.le_succ k) J)) (J (Fin.last k))
    have h4 : psum (wt S k (proj (Nat.le_succ k) J)) ((J (Fin.last k) : ℕ) + 1) ≤
        psum (wt S k (proj (Nat.le_succ k) J)) (b k) :=
      psum_mono (wt_nonneg S k (proj (Nat.le_succ k) J)) (Nat.succ_le_of_lt (J (Fin.last k)).2)
    rw [psum_wt_top] at h4
    simp only [lo]
    linarith

variable [∀ i, NeZero (b i)]

/-- Digit `k` of the point `x`. -/
def dig : (k : ℕ) → I → Fin (b k)
  | k => fun x => pick (wt S k (fun i : Fin k => dig i x))
      ((x : ℝ) - lo S k (fun i : Fin k => dig i x))

/-- The digit sequence of a point. -/
def code (x : I) : Dig b := fun i => dig S i x

/-- The cell of level `k` containing `x`. -/
def cell (k : ℕ) (x : I) : Lab b k := trunc k (code S x)

/-- Nestedness of the partitions (TOP_v2 C.3: `J_k(I) = ⊔_i J_{k+1}(I,i)`). -/
theorem cell_proj {k l : ℕ} (h : k ≤ l) (x : I) : proj h (cell S l x) = cell S k x := rfl

theorem code_apply (k : ℕ) (x : I) :
    code S x k = pick (wt S k (cell S k x)) ((x : ℝ) - lo S k (cell S k x)) := by
  unfold code
  rw [dig]
  rfl

omit [∀ i, NeZero (b i)] in
theorem trunc_succ_eq_iff' (k : ℕ) (y : Dig b) (J : Lab b (k + 1)) :
    trunc (k + 1) y = J ↔ trunc k y = proj (Nat.le_succ k) J ∧ y k = J (Fin.last k) := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    rw [← snoc_proj J, ← h1, ← h2]
    exact (snoc_proj (trunc (k + 1) y)).symm

/-- The invariant: for `x < 1`, `x` lies in the cell `J` of level `k` iff
`lo k J ≤ x < lo k J + α k J`. -/
theorem cell_eq_iff : ∀ (k : ℕ) (x : I), (x : ℝ) < 1 → ∀ J : Lab b k,
    (cell S k x = J ↔ lo S k J ≤ x ∧ (x : ℝ) < lo S k J + S.α k J)
  | 0, x, hx, J => by
    have : cell S 0 x = J := Subsingleton.elim _ _
    simp only [this, true_iff, lo, S.α_zero J, zero_add]
    exact ⟨x.2.1, hx⟩
  | k + 1, x, hx, J => by
    have ih := cell_eq_iff k x hx (proj (Nat.le_succ k) J)
    have hα : S.α (k + 1) J = wt S k (proj (Nat.le_succ k) J) (J (Fin.last k)) := by
      unfold wt
      rw [snoc_proj]
    have hsucc := psum_succ (wt S k (proj (Nat.le_succ k) J)) (J (Fin.last k))
    have hmono : psum (wt S k (proj (Nat.le_succ k) J)) ((J (Fin.last k) : ℕ) + 1) ≤
        psum (wt S k (proj (Nat.le_succ k) J)) (b k) :=
      psum_mono (wt_nonneg S k (proj (Nat.le_succ k) J)) (Nat.succ_le_of_lt (J (Fin.last k)).2)
    rw [psum_wt_top] at hmono
    have hnn := psum_nonneg (wt_nonneg S k (proj (Nat.le_succ k) J)) (J (Fin.last k))
    unfold cell at ih ⊢
    rw [trunc_succ_eq_iff']
    simp only [lo]
    constructor
    · rintro ⟨h1, h2⟩
      have hc := ih.mp h1
      rw [code_apply] at h2
      unfold cell at h2
      rw [h1] at h2
      have := (pick_eq_iff (wt_nonneg S k _) (by linarith [hc.1])
        (by rw [psum_wt_top]; linarith [hc.2]) _).mp h2
      constructor
      · linarith [this.1]
      · linarith [this.2]
    · rintro ⟨h1, h2⟩
      have hc : trunc k (code S x) = proj (Nat.le_succ k) J :=
        ih.mpr ⟨by linarith, by linarith⟩
      refine ⟨hc, ?_⟩
      rw [code_apply]
      unfold cell
      rw [hc]
      exact (pick_eq_iff (wt_nonneg S k _) (by linarith [(ih.mp hc).1])
        (by rw [psum_wt_top]; linarith [(ih.mp hc).2]) _).mpr ⟨by linarith, by linarith⟩

/-! ### Measurability and volume of the cells -/

theorem measurableSet_cell (k : ℕ) (J : Lab b k) : MeasurableSet (cell S k ⁻¹' {J}) := by
  have h1 : cell S k ⁻¹' {J} =
      ({x : I | lo S k J ≤ x ∧ (x : ℝ) < lo S k J + S.α k J} ∩ {x : I | (x : ℝ) < 1}) ∪
        (cell S k ⁻¹' {J} ∩ {x : I | ¬ (x : ℝ) < 1}) := by
    ext x
    change cell S k x = J ↔ ((lo S k J ≤ x ∧ (x : ℝ) < lo S k J + S.α k J) ∧ (x : ℝ) < 1) ∨
      (cell S k x = J ∧ ¬ (x : ℝ) < 1)
    by_cases hx : (x : ℝ) < 1
    · rw [cell_eq_iff S k x hx J]
      tauto
    · tauto
  rw [h1]
  refine MeasurableSet.union (MeasurableSet.inter ?_ ?_) ?_
  · exact (measurableSet_le measurable_const measurable_subtypeVal).inter
      (measurableSet_lt measurable_subtypeVal measurable_const)
  · exact measurableSet_lt measurable_subtypeVal measurable_const
  · refine Set.Subsingleton.measurableSet ?_
    intro x hx y hy
    have hx1 : (x : ℝ) = 1 := le_antisymm x.2.2 (not_lt.mp hx.2)
    have hy1 : (y : ℝ) = 1 := le_antisymm y.2.2 (not_lt.mp hy.2)
    exact Subtype.ext (hx1.trans hy1.symm)

theorem measurable_cell (k : ℕ) : Measurable (cell S k) :=
  measurable_to_countable' fun J => measurableSet_cell S k J

/-- TOP_v2 C.3: the interval `J_k(J)` has length `α(J)`. -/
theorem volume_cell (k : ℕ) (J : Lab b k) :
    (volume : Measure I) (cell S k ⁻¹' {J}) = ENNReal.ofReal (S.α k J) := by
  have hnull : (volume : Measure I) {x : I | (x : ℝ) < 1}ᶜ = 0 := by
    refine measure_mono_null (t := {(1 : I)}) ?_ (measure_singleton _)
    intro x hx
    exact Subtype.ext (le_antisymm x.2.2 (not_lt.mp hx))
  rw [← measure_inter_conull hnull]
  have h0 := lo_nonneg S k J
  have h1 := lo_add_le S k J
  have hα := S.α_nonneg k J
  have hset : cell S k ⁻¹' {J} ∩ {x : I | (x : ℝ) < 1} =
      Set.Ico (⟨lo S k J, h0, by linarith⟩ : I) ⟨lo S k J + S.α k J, by linarith, h1⟩ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      Set.mem_Ico, ← Subtype.coe_le_coe, ← Subtype.coe_lt_coe]
    constructor
    · rintro ⟨h, hx⟩
      exact (cell_eq_iff S k x hx J).mp h
    · intro h
      have hx : (x : ℝ) < 1 := by linarith [h.2]
      exact ⟨(cell_eq_iff S k x hx J).mpr h, hx⟩
  rw [hset, unitInterval.volume_Ico]
  congr 1
  simp

theorem volume_real_cell (k : ℕ) (J : Lab b k) :
    (volume : Measure I).real (cell S k ⁻¹' {J}) = S.α k J := by
  rw [measureReal_def, volume_cell, ENNReal.toReal_ofReal (S.α_nonneg k J)]

end

end Erdos811.Lim
