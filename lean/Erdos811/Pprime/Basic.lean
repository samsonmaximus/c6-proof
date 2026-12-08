/-
P′ (paper `rainbow_c6.tex` §8): supports of tables as Boolean functions, the conditions (M) and (H) for
tables of balanced words, common splits, iterated covering (Remark 3.4, `rem:iterated`), and the
invariance of the hypotheses under renaming the colours (Lemma 4.4, `lem:sym`, for what §8 uses).
-/
import Mathlib
import Erdos811.Words
import Erdos811.Pprime.Enum

open MeasureTheory

set_option linter.unusedSectionVars false

namespace Erdos811.Pp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-! ### Lists of colours and cells -/

theorem mem_allCols (c : Fin 6) : c ∈ allCols := List.mem_finRange c

theorem mem_allCells (p : Fin 6 × Fin 6) : p ∈ allCells := by
  simp only [allCells, List.mem_flatMap, List.mem_map]
  exact ⟨p.1, mem_allCols _, p.2, mem_allCols _, rfl⟩

theorem length_filter_allCols (f : Fin 6 → Bool) :
    (allCols.filter f).length = (Finset.univ.filter fun c => f c = true).card := by
  rw [Fin.univ_def]
  simp [Finset.card, Finset.filter_val, allCols]

theorem popc_eq_card (A : Nat) :
    popc A = (Finset.univ.filter fun c => bitIn A c = true).card := length_filter_allCols _

/-! ### Supports -/

/-- The support of the table of `(p, q)`. -/
noncomputable def suppB (μ : Measure Ω) (p q : Ω → Fin 6) : Supp :=
  fun a b => decide (0 < table μ p q a b)

theorem suppB_eq_true {p q : Ω → Fin 6} {a b : Fin 6} :
    suppB μ p q a b = true ↔ 0 < table μ p q a b := by
  simp [suppB]

theorem inMaskAll_suppB {p q : Ω → Fin 6} {m : Nat} :
    inMaskAll m (suppB μ p q) = true ↔ ∀ a b, 0 < table μ p q a b → inMask m a b = true := by
  simp only [inMaskAll, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    suppB, decide_eq_false_iff_not, not_lt]
  constructor
  · intro h a b hab
    rcases h (a, b) (mem_allCells _) with h1 | h1
    · exact absurd hab (not_lt.mpr h1)
    · exact h1
  · intro h c _
    by_cases hc : 0 < table μ p q c.1 c.2
    · exact Or.inr (h _ _ hc)
    · exact Or.inl (not_lt.mp hc)

theorem meets_eq_true {S : Supp} {pa pb : Fin 6 → Bool} :
    meets S pa pb = true ↔ ∃ a b, pa a = true ∧ pb b = true ∧ S a b = true := by
  simp only [meets, List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨p, -, ⟨h1, h2⟩, h3⟩
    exact ⟨p.1, p.2, h1, h2, h3⟩
  · rintro ⟨a, b, h1, h2, h3⟩
    exact ⟨(a, b), mem_allCells _, ⟨h1, h2⟩, h3⟩

/-! ### Masses -/

section Mass

variable [IsFiniteMeasure μ]

/-- A measurable set is the disjoint union of its parts on which a word has the colours `c`. -/
theorem sum_inter_word {E : Set Ω} (hE : MeasurableSet E) {w : Ω → Fin 6} (hw : Measurable w) :
    ∑ c, μ.real (E ∩ w ⁻¹' {c}) = μ.real E := by
  have hd : (↑(Finset.univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint
      (fun c => E ∩ w ⁻¹' {c}) := by
    intro b _ c _ hbc
    exact Set.disjoint_left.mpr fun x hx hx' => hbc (hx.2.symm.trans hx'.2)
  have hU : (⋃ c ∈ (Finset.univ : Finset (Fin 6)), E ∩ w ⁻¹' {c}) = E := by
    ext x
    simp
  have := measureReal_biUnion_finset (μ := μ) hd
    (fun c _ => hE.inter (hw (measurableSet_singleton c)))
  rw [hU] at this
  exact this.symm

/-- A set of positive mass has a part of positive mass on which a word has one colour. -/
theorem exists_pos_inter_word {E : Set Ω} (hE : MeasurableSet E) {w : Ω → Fin 6}
    (hw : Measurable w) (h : 0 < μ.real E) : ∃ c, 0 < μ.real (E ∩ w ⁻¹' {c}) := by
  by_contra hne
  push Not at hne
  have : ∑ c, μ.real (E ∩ w ⁻¹' {c}) = 0 :=
    Finset.sum_eq_zero fun c _ => le_antisymm (hne c) measureReal_nonneg
  rw [sum_inter_word hE hw] at this
  exact lt_irrefl _ (this ▸ h)

theorem measureReal_eq_zero' {s : Set Ω} (h : μ.real s = 0) : μ s = 0 :=
  (measureReal_eq_zero_iff (measure_ne_top μ s)).mp h

/-- If the cells of a property are all absent from the table of `(p, q)`, the rows with that property
form a null set. -/
theorem null_of_cells {p q : Ω → Fin 6} (P : Fin 6 → Fin 6 → Prop)
    (h : ∀ a b, P a b → table μ p q a b = 0) : μ {x | P (p x) (q x)} = 0 := by
  classical
  have hsub : {x | P (p x) (q x)} ⊆
      ⋃ a : Fin 6, ⋃ b : Fin 6, (if P a b then {x | p x = a ∧ q x = b} else ∅) := by
    intro x hx
    simp only [Set.mem_iUnion]
    refine ⟨p x, q x, ?_⟩
    simp only [Set.mem_ofPred_eq] at hx
    simp [hx]
  refine measure_mono_null hsub (measure_iUnion_null fun a => measure_iUnion_null fun b => ?_)
  by_cases hab : P a b
  · simp only [hab, ite_true]
    exact measureReal_eq_zero' (h a b hab)
  · simp [hab]

theorem table_eq_zero_of_not_pos {p q : Ω → Fin 6} {a b : Fin 6} (h : ¬ 0 < table μ p q a b) :
    table μ p q a b = 0 := le_antisymm (not_lt.mp h) (table_nonneg a b)

/-- (M), rows. -/
theorem rowsNE_suppB {p q : Ω → Fin 6} (hp : IsBalancedWord μ p) (hq : IsBalancedWord μ q) :
    rowsNE (suppB μ p q) = true := by
  simp only [rowsNE, List.all_eq_true, List.any_eq_true]
  intro a _
  by_contra hne
  have h0 : ∑ b, table μ p q a b = 0 :=
    Finset.sum_eq_zero fun b _ => table_eq_zero_of_not_pos fun hb =>
      hne ⟨b, mem_allCols b, suppB_eq_true.mpr hb⟩
  rw [sum_table_row_balanced hp hq] at h0
  norm_num at h0

/-- (M), columns. -/
theorem colsNE_suppB {p q : Ω → Fin 6} (hp : IsBalancedWord μ p) (hq : IsBalancedWord μ q) :
    colsNE (suppB μ p q) = true := by
  simp only [colsNE, List.all_eq_true, List.any_eq_true]
  intro b _
  by_contra hne
  have h0 : ∑ a, table μ p q a b = 0 :=
    Finset.sum_eq_zero fun a _ => table_eq_zero_of_not_pos fun hb =>
      hne ⟨a, mem_allCols a, suppB_eq_true.mpr hb⟩
  rw [sum_table_col_balanced hp hq] at h0
  norm_num at h0

/-- The indicator of a Boolean. -/
def ind (x : Bool) : ℝ := if x then 1 else 0

theorem ind_nonneg (x : Bool) : 0 ≤ ind x := by cases x <;> simp [ind]

theorem ind_mul_split (x y : Bool) : ind x * ind (!y) + ind x * ind y = ind x := by
  cases x <;> cases y <;> simp [ind]

/-- The mass identity behind (H): for `|A| = |C|` the blocks `A × Cᶜ` and `Aᶜ × C` of the table of
two balanced words have the same mass. -/
theorem hall_mass {p q : Ω → Fin 6} (hp : IsBalancedWord μ p) (hq : IsBalancedWord μ q)
    (pa pc : Fin 6 → Bool)
    (hcard : (Finset.univ.filter fun a => pa a = true).card =
      (Finset.univ.filter fun c => pc c = true).card) :
    ∑ a, ∑ b, ind (pa a) * ind (!pc b) * table μ p q a b =
      ∑ a, ∑ b, ind (!pa a) * ind (pc b) * table μ p q a b := by
  set Z := ∑ a, ∑ b, ind (pa a) * ind (pc b) * table μ p q a b
  have hX : ∑ a, ∑ b, ind (pa a) * ind (!pc b) * table μ p q a b + Z = ∑ a, ind (pa a) / 6 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    have : ∀ b, ind (pa a) * ind (!pc b) * table μ p q a b + ind (pa a) * ind (pc b) * table μ p q a b =
        ind (pa a) * table μ p q a b := fun b => by rw [← add_mul, ind_mul_split]
    simp_rw [this, ← Finset.mul_sum, sum_table_row_balanced hp hq]
    ring
  have hY : ∑ a, ∑ b, ind (!pa a) * ind (pc b) * table μ p q a b + Z = ∑ b, ind (pc b) / 6 := by
    rw [← Finset.sum_add_distrib]
    have : ∀ a, ∑ b, ind (!pa a) * ind (pc b) * table μ p q a b + ∑ b, ind (pa a) * ind (pc b) * table μ p q a b =
        ∑ b, ind (pc b) * table μ p q a b := fun a => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      have := ind_mul_split (pc b) (pa a)
      rw [mul_comm (ind (pc b)) (ind (!pa a)), mul_comm (ind (pc b)) (ind (pa a))] at this
      rw [← add_mul, this]
    simp_rw [this]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_table_col_balanced hp hq]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hA : ∑ a, ind (pa a) = ((Finset.univ.filter fun a => pa a = true).card : ℝ) := by
    simp [ind, Finset.sum_boole]
  have hC : ∑ b, ind (pc b) = ((Finset.univ.filter fun c => pc c = true).card : ℝ) := by
    simp [ind, Finset.sum_boole]
  have h1 : ∑ a, ind (pa a) / 6 = ∑ b, ind (pc b) / 6 := by
    rw [← Finset.sum_div, ← Finset.sum_div, hA, hC, hcard]
  linarith

theorem pos_double_sum_iff {f : Fin 6 → Fin 6 → ℝ} (hf : ∀ a b, 0 ≤ f a b) :
    0 < ∑ a, ∑ b, f a b ↔ ∃ a b, 0 < f a b := by
  rw [Finset.sum_pos_iff_of_nonneg fun a _ => Finset.sum_nonneg fun b _ => hf a b]
  simp only [Finset.mem_univ, true_and]
  refine exists_congr fun a => ?_
  rw [Finset.sum_pos_iff_of_nonneg fun b _ => hf a b]
  simp

theorem ind_mul_ind_mul_pos {x y : Bool} {t : ℝ} : 0 < ind x * ind y * t ↔ x = true ∧ y = true ∧ 0 < t := by
  cases x <;> cases y <;> simp [ind]

/-- (H) for the table of two balanced words: for `|A| = |C|`, a present cell in `A × Cᶜ` exists iff
one in `Aᶜ × C` does. -/
theorem hall_cells {p q : Ω → Fin 6} (hp : IsBalancedWord μ p) (hq : IsBalancedWord μ q)
    (pa pc : Fin 6 → Bool)
    (hcard : (Finset.univ.filter fun a => pa a = true).card =
      (Finset.univ.filter fun c => pc c = true).card) :
    (∃ a b, pa a = true ∧ pc b = false ∧ 0 < table μ p q a b) ↔
      (∃ a b, pa a = false ∧ pc b = true ∧ 0 < table μ p q a b) := by
  have hnn : ∀ (x y : Fin 6 → Bool) a b, 0 ≤ ind (x a) * ind (y b) * table μ p q a b :=
    fun x y a b => mul_nonneg (mul_nonneg (ind_nonneg _) (ind_nonneg _)) (table_nonneg a b)
  have hX := pos_double_sum_iff (hnn pa (fun b => !pc b))
  have hY := pos_double_sum_iff (hnn (fun a => !pa a) pc)
  rw [hall_mass hp hq pa pc hcard] at hX
  simp only [ind_mul_ind_mul_pos, Bool.not_eq_eq_eq_not, Bool.not_true] at hX hY
  rw [← hX.symm.trans hY]

/-- (H) as checked by the enumeration. -/
theorem hallB_suppB {p q : Ω → Fin 6} (hp : IsBalancedWord μ p) (hq : IsBalancedWord μ q) :
    hallB (suppB μ p q) = true := by
  simp only [hallB, List.all_eq_true, beq_iff_eq]
  intro AC hAC
  have hpc : popc AC.1 = popc AC.2 := by
    simp only [hallPairs, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hAC
    exact hAC.2.1.2
  rw [popc_eq_card, popc_eq_card] at hpc
  have key := hall_cells hp hq (bitIn AC.1) (bitIn AC.2) hpc
  apply Bool.eq_iff_iff.mpr
  rw [meets_eq_true, meets_eq_true]
  simp only [suppB_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
  exact key

/-- The support of the table of two balanced words passes the enumeration's test. -/
theorem validB_suppB {p q : Ω → Fin 6} (hp : IsBalancedWord μ p) (hq : IsBalancedWord μ q) :
    validB (suppB μ p q) = true := by
  simp [validB, rowsNE_suppB hp hq, colsNE_suppB hp hq, hallB_suppB hp hq]

end Mass

/-! ### Common splits -/

/-- The 3-set number `m < 10` of `maskSets`. -/
def Bset (m : Nat) : Finset (Fin 6) := Finset.univ.filter fun a => inB m a = true

theorem inMask_lt {m : Nat} (hm : m < 10) (a b : Fin 6) :
    inMask m a b = true ↔ (a ∈ Bset m ↔ b ∈ Bset m) := by
  simp only [inMask, hm, ite_true, Bset, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq]
  cases inB m a <;> cases inB m b <;> simp

theorem inMask_add {m : Nat} (hm : m < 10) (a b : Fin 6) :
    inMask (m + 10) a b = true ↔ ¬(a ∈ Bset m ↔ b ∈ Bset m) := by
  have h1 : ¬ (m + 10 < 10) := by omega
  simp only [inMask, h1, ite_false, Nat.add_sub_cancel, Bset, Finset.mem_filter, Finset.mem_univ,
    true_and, bne_iff_ne, ne_eq]
  cases inB m a <;> cases inB m b <;> simp

theorem card_Bset : ∀ m : Fin 10, (Bset m.val).card = 3 := by decide

theorem Bset_ne : ∀ m₁ m₂ : Fin 10, m₁ ≠ m₂ → Bset m₂.val ≠ Bset m₁.val ∧ Bset m₂.val ≠ (Bset m₁.val)ᶜ := by
  decide

/-- The support of `(p, q)` fits the 3-set `B`: it lies in one of the two masks of `B`. -/
def FitsB (μ : Measure Ω) (p q : Ω → Fin 6) (B : Finset (Fin 6)) : Prop :=
  (∀ a b, 0 < table μ p q a b → (a ∈ B ↔ b ∈ B)) ∨ (∀ a b, 0 < table μ p q a b → ¬(a ∈ B ↔ b ∈ B))

/-- The pair `(p, q)` has at least two common splits (`cs(p, q) ≥ 2`): two 3-sets of different
classes `{B, Bᶜ}` that it fits. -/
def TwoSplits (μ : Measure Ω) (p q : Ω → Fin 6) : Prop :=
  ∃ B₁ B₂ : Finset (Fin 6), B₁.card = 3 ∧ B₂.card = 3 ∧ B₂ ≠ B₁ ∧ B₂ ≠ B₁ᶜ ∧
    FitsB μ p q B₁ ∧ FitsB μ p q B₂

/-- An sc pair has at least one common split. -/
theorem one_le_csB {p q : Ω → Fin 6} (h : IsSC μ p q) : 1 ≤ csB (suppB μ p q) := by
  obtain ⟨m, hm, hmask⟩ := isSC_iff_mask.mp h
  have hmem : m % 10 ∈ (List.range 10).filter fun m =>
      inMaskAll m (suppB μ p q) || inMaskAll (m + 10) (suppB μ p q) := by
    simp only [List.mem_filter, List.mem_range, Bool.or_eq_true, inMaskAll_suppB]
    refine ⟨Nat.mod_lt _ (by decide), ?_⟩
    by_cases h10 : m < 10
    · left; rw [Nat.mod_eq_of_lt h10]; exact hmask
    · right
      have : m % 10 + 10 = m := by omega
      rw [this]; exact hmask
  unfold csB
  exact List.length_pos_of_mem hmem

theorem fitsB_of_inMask {p q : Ω → Fin 6} {m : Nat} (hm : m < 10)
    (h : inMaskAll m (suppB μ p q) = true ∨ inMaskAll (m + 10) (suppB μ p q) = true) :
    FitsB μ p q (Bset m) := by
  rw [inMaskAll_suppB, inMaskAll_suppB] at h
  rcases h with h | h
  · exact Or.inl fun a b hab => (inMask_lt hm a b).mp (h a b hab)
  · exact Or.inr fun a b hab => (inMask_add hm a b).mp (h a b hab)

/-- At least two common splits in the count of the enumeration give `TwoSplits`. -/
theorem twoSplits_of_csB {p q : Ω → Fin 6} (h : 2 ≤ csB (suppB μ p q)) : TwoSplits μ p q := by
  set l := (List.range 10).filter fun m =>
    inMaskAll m (suppB μ p q) || inMaskAll (m + 10) (suppB μ p q) with hl
  have hlen : 2 ≤ l.length := h
  have hnd : l.Nodup := List.Nodup.filter _ List.nodup_range
  obtain ⟨m₁, m₂, rest, hl'⟩ : ∃ m₁ m₂ rest, l = m₁ :: m₂ :: rest := by
    match l, hlen with
    | x :: y :: r, _ => exact ⟨x, y, r, rfl⟩
  have h1 : m₁ ∈ l := by rw [hl']; simp
  have h2 : m₂ ∈ l := by rw [hl']; simp
  have hne : m₁ ≠ m₂ := by
    rw [hl'] at hnd
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    exact hnd.1.1
  simp only [hl, List.mem_filter, List.mem_range, Bool.or_eq_true] at h1 h2
  refine ⟨Bset m₁, Bset m₂, card_Bset ⟨m₁, h1.1⟩, card_Bset ⟨m₂, h2.1⟩, ?_, ?_,
    fitsB_of_inMask h1.1 h1.2, fitsB_of_inMask h2.1 h2.2⟩
  · exact (Bset_ne ⟨m₁, h1.1⟩ ⟨m₂, h2.1⟩ (fun h => hne (Fin.mk.inj_iff.mp h))).1
  · exact (Bset_ne ⟨m₁, h1.1⟩ ⟨m₂, h2.1⟩ (fun h => hne (Fin.mk.inj_iff.mp h))).2

/-- Two 3-sets with the same "same side" relation are equal or complementary. -/
theorem eq_or_eq_compl {B₁ B₂ : Finset (Fin 6)} (hne : B₁.Nonempty)
    (h : ∀ a b, (a ∈ B₁ ↔ b ∈ B₁) ↔ (a ∈ B₂ ↔ b ∈ B₂)) : B₂ = B₁ ∨ B₂ = B₁ᶜ := by
  obtain ⟨a, ha⟩ := hne
  by_cases ha2 : a ∈ B₂
  · left
    ext b
    have := h a b
    tauto
  · right
    ext b
    have := h a b
    simp only [Finset.mem_compl]
    tauto

/-- A fitting 3-set gives a mask index. -/
theorem exists_mask_of_fitsB {p q : Ω → Fin 6} {B : Finset (Fin 6)} (hB : B.card = 3)
    (h : FitsB μ p q B) : ∃ m : Fin 10, (∀ a b, (a ∈ B ↔ b ∈ B) ↔ inB m a = inB m b) ∧
      ∃ s < 20, s % 10 = m.val ∧ ∀ a b, 0 < table μ p q a b → inMask s a b = true := by
  obtain ⟨m, hm⟩ := exists_inB B hB
  refine ⟨m, hm, ?_⟩
  rcases h with h | h
  · refine ⟨m.val, by omega, Nat.mod_eq_of_lt m.isLt, fun a b hab => ?_⟩
    simp only [inMask, m.isLt, ite_true, beq_iff_eq]
    exact (hm a b).mp (h a b hab)
  · refine ⟨m.val + 10, by omega, by omega, fun a b hab => ?_⟩
    have h1 : ¬ (m.val + 10 < 10) := by omega
    simp only [inMask, h1, ite_false, Nat.add_sub_cancel, bne_iff_ne, ne_eq]
    exact fun he => h a b hab ((hm a b).mpr he)

/-- The clause form of `TwoSplits`: for every class `t`, a mask of another class. -/
theorem twoSplits_clause {p q : Ω → Fin 6} (h : TwoSplits μ p q) (t : Nat) :
    ∃ s < 20, s % 10 ≠ t ∧ ∀ a b, 0 < table μ p q a b → inMask s a b = true := by
  obtain ⟨B₁, B₂, h1, h2, hne1, hne2, hf1, hf2⟩ := h
  obtain ⟨m₁, hm₁, s₁, hs₁, hsm₁, hS₁⟩ := exists_mask_of_fitsB h1 hf1
  obtain ⟨m₂, hm₂, s₂, hs₂, hsm₂, hS₂⟩ := exists_mask_of_fitsB h2 hf2
  have hm : m₁ ≠ m₂ := by
    intro he
    subst he
    have hrel : ∀ a b, (a ∈ B₁ ↔ b ∈ B₁) ↔ (a ∈ B₂ ↔ b ∈ B₂) := fun a b => by
      rw [hm₁, hm₂]
    have hn : B₁.Nonempty := Finset.card_pos.mp (by omega)
    rcases eq_or_eq_compl hn hrel with h | h
    · exact hne1 h
    · exact hne2 h
  by_cases ht : t = m₁.val
  · refine ⟨s₂, hs₂, ?_, hS₂⟩
    rw [hsm₂, ht]
    exact fun h => hm (Fin.ext h.symm)
  · exact ⟨s₁, hs₁, by rw [hsm₁]; exact fun h => ht h.symm, hS₁⟩

/-! ### Classes of rows and iterated covering -/

/-- The rows on which the listed words have the listed colours. -/
def clsL (L : List ((Ω → Fin 6) × Fin 6)) : Set Ω := {x | ∀ p ∈ L, p.1 x = p.2}

theorem measurableSet_clsL {L : List ((Ω → Fin 6) × Fin 6)} (h : ∀ p ∈ L, Measurable p.1) :
    MeasurableSet (clsL L) := by
  induction L with
  | nil => simp [clsL]
  | cons p L ih =>
    have : clsL (p :: L) = p.1 ⁻¹' {p.2} ∩ clsL L := by
      ext x
      simp [clsL]
    rw [this]
    exact ((h p (by simp)) (measurableSet_singleton _)).inter
      (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

/-- One covering step for a list of (word, colour) pairs. -/
theorem cover_step {d : ℕ} {J : Set (Ω → Fin 6)} (hcov : Covering μ d J)
    (L : List ((Ω → Fin 6) × Fin 6)) (hL : L.length ≤ d) (hJ : ∀ p ∈ L, p.1 ∈ J)
    (hpos : 0 < μ.real (clsL L)) (c : Fin 6) : ∃ w ∈ J, 0 < μ.real (clsL ((w, c) :: L)) := by
  have hset : {x | ∀ i : Fin L.length, (L.get i).1 x = (L.get i).2} = clsL L := by
    ext x
    simp only [Set.mem_ofPred_eq, clsL]
    constructor
    · intro h p hp
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
      exact h i
    · intro h i
      exact h _ (List.get_mem L i)
  obtain ⟨w, hw, hpos'⟩ := hcov L.length hL (fun i => (L.get i).1)
    (fun i => hJ _ (List.get_mem L i)) (fun i => (L.get i).2) (by rw [hset]; exact hpos) c
  refine ⟨w, hw, ?_⟩
  have hset' : {x | (∀ i : Fin L.length, (L.get i).1 x = (L.get i).2) ∧ w x = c} =
      clsL ((w, c) :: L) := by
    ext x
    have := congrArg (x ∈ ·) hset
    simp only [eq_iff_iff] at this
    simp only [Set.mem_ofPred_eq] at this ⊢
    rw [this]
    simp [clsL, and_comm]
  rw [← hset']
  exact hpos'

/-- Remark 3.4 (`rem:iterated`), "several words on one class": a present class of `k` words can be
covered successively in `r` distinct colours if `k + r - 1 ≤ 6`. -/
theorem cover_iter {J : Set (Ω → Fin 6)} (hcov : Covering μ 6 J) {w₀ : Ω → Fin 6} (hw₀ : w₀ ∈ J) :
    ∀ (cs : List (Fin 6)) (L : List ((Ω → Fin 6) × Fin 6)), cs.Nodup → L.length + cs.length ≤ 7 →
      (∀ p ∈ L, p.1 ∈ J) → 0 < μ.real (clsL L) →
      ∃ t : Fin 6 → Ω → Fin 6, (∀ c, t c ∈ J) ∧
        0 < μ.real (clsL (cs.map (fun c => (t c, c)) ++ L)) := by
  intro cs
  induction cs with
  | nil =>
    intro L _ _ _ hpos
    exact ⟨fun _ => w₀, fun _ => hw₀, by simpa using hpos⟩
  | cons c cs ih =>
    intro L hnd hlen hJ hpos
    have hnd' := List.nodup_cons.mp hnd
    obtain ⟨t', ht'J, ht'⟩ := ih L hnd'.2 (by simp at hlen; omega) hJ hpos
    obtain ⟨w, hwJ, hw⟩ := cover_step hcov (cs.map (fun c => (t' c, c)) ++ L)
      (by simp at hlen ⊢; omega)
      (by
        intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · obtain ⟨c', -, rfl⟩ := List.mem_map.mp hp
          exact ht'J c'
        · exact hJ p hp) ht' c
    refine ⟨Function.update t' c w, fun c' => ?_, ?_⟩
    · by_cases h : c' = c
      · subst h; simp [hwJ]
      · simp [h, ht'J c']
    · have hmap : cs.map (fun c' => (Function.update t' c w c', c')) = cs.map (fun c' => (t' c', c')) := by
        refine List.map_congr_left fun c' hc' => ?_
        have : c' ≠ c := fun h => hnd'.1 (h ▸ hc')
        simp [this]
      simp only [List.map_cons, Function.update_self, List.cons_append, hmap]
      exact hw

end Erdos811.Pp
