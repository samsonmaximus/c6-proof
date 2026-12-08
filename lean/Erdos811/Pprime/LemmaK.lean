/-
Lemma 8.4 (paper `rainbow_c6.tex`, `lem:K`, Lemma K), in the form used by the proof of P′: a nonempty
6-covering family of balanced words on a probability space in which every pair of words has one of the
supports of `shapeB` (by Lemma 8.1 these are the supports with three or more common splits: (T), (S),
the diagonal, (M)) does not exist.

The paper states Lemma K for 3-covering families and the conclusion "some two words that differ on a set of
positive measure have cs < 4"; with Lemma 8.1 (`enum_classify`) the two are the same statement.  Only
3-covering is used below (the cover in colours 1, 2, 3 of a class of one word), through `Covering μ 6 J`.

The proof is the paper's (Steps 1–3), with supports in place of a.e. identities of words: a property of
the colours of two words at a row holds outside a null set as soon as it holds on every present cell.
-/
import Mathlib
import Erdos811.Pprime.Basic

open MeasureTheory

set_option linter.unusedSectionVars false

namespace Erdos811.Pp

/-- The set `{(π₁ x, π₂ x)}` for two of the fixed-point-free involutions. -/
def pairG (l₁ l₂ : List Nat) : Supp := fun a b =>
  allCols.any fun x => decide (permOf l₁ x = a) && decide (permOf l₂ x = b)

/-- Step 3, the finite part: the product of two fixed-point-free involutions `π₁, π₂` with
`π₁ 0 ≠ π₂ 0` has a permutation matrix of none of the shapes. -/
theorem shapeB_pairG : ∀ l₁ ∈ fpf15, ∀ l₂ ∈ fpf15, permOf l₁ 0 ≠ permOf l₂ 0 →
    shapeB (pairG l₁ l₂) = false := by decide

theorem fpf15_no_fix : ∀ l ∈ fpf15, ∀ c : Fin 6, permOf l c ≠ c := by decide

theorem fpf15_inj : ∀ l ∈ fpf15, ∀ a b : Fin 6, permOf l a = permOf l b → a = b := by decide

/-- The shapes, seen from a present cell `(x, y)` off the diagonal. -/
theorem shape_cases {S : Supp} (h : shapeB S = true) {x y : Fin 6} (hxy : x ≠ y) (hS : S x y = true) :
    (∀ a b, S a b = true → a = b ∨ (a, b) = (x, y) ∨ (a, b) = (y, x)) ∨
      ∃ l ∈ fpf15, S = graphB (permOf l) := by
  simp only [shapeB, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with h | ⟨l, hl, hS'⟩
  · left
    simp only [swapShape, List.any_eq_true, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨a0, b0⟩, -, -, hall⟩ := h
    have hf : ∀ a b, S a b = true → a = b ∨ (a = a0 ∧ b = b0) ∨ (a = b0 ∧ b = a0) := by
      intro a b hab
      have := hall (a, b) (mem_allCells _)
      simp [hab] at this
      tauto
    have hxy' := hf x y hS
    intro a b hab
    have := hf a b hab
    simp only [Prod.mk.injEq]
    rcases hxy' with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd h1 hxy
    · tauto
    · tauto
  · right
    exact ⟨l, hl, eq_of_suppEq' hS'⟩
where
  eq_of_suppEq' {S T : Supp} (h : suppEq S T = true) : S = T := by
    funext a b
    simp only [suppEq, List.all_eq_true, beq_iff_eq] at h
    exact h (a, b) (mem_allCells _)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem measureReal_le_of_subset_union_null {A B N : Set Ω} (h : A ⊆ B ∪ N) (hN : μ N = 0) :
    μ.real A ≤ μ.real B := by
  have h1 : μ A ≤ μ B := by
    calc μ A ≤ μ (B ∪ N) := measure_mono h
      _ ≤ μ B + μ N := measure_union_le B N
      _ = μ B := by rw [hN, add_zero]
  rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top μ B) h1

theorem exists_mem_not_mem_of_null {E N : Set Ω} (hE : 0 < μ.real E) (hN : μ N = 0) :
    ∃ x ∈ E, x ∉ N := by
  have hne : μ (E \ N) ≠ 0 := by
    rw [measure_sdiff_null hN]
    intro h0
    rw [measureReal_def, h0] at hE
    simp at hE
  obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero hne
  exact ⟨x, hx.1, hx.2⟩

/-- The rows at which the cell of `(p, q)` is absent form a null set. -/
def bad (μ : Measure Ω) (p q : Ω → Fin 6) : Set Ω := {x | ¬ 0 < table μ p q (p x) (q x)}

theorem bad_null (p q : Ω → Fin 6) : μ (bad μ p q) = 0 :=
  null_of_cells (fun a b => ¬ 0 < table μ p q a b) fun _ _ h => table_eq_zero_of_not_pos h

theorem good {p q : Ω → Fin 6} {x : Ω} (hx : x ∉ bad μ p q) : 0 < table μ p q (p x) (q x) := by
  by_contra h
  exact hx h

theorem measureReal_eq_word {w : Ω → Fin 6} (hw : IsBalancedWord μ w) (a : Fin 6) :
    μ.real {x | w x = a} = 1 / 6 := hw.2 a

/-- The kind of the pair `(u, q)` with a present cell `(0, c)`: swap type `{0, c}` or a fixed-point-free
involution. -/
def SwapK (μ : Measure Ω) (u q : Ω → Fin 6) (c : Fin 6) : Prop :=
  ∀ a b, 0 < table μ u q a b → a = b ∨ (a, b) = (0, c) ∨ (a, b) = (c, 0)

def FpfK (μ : Measure Ω) (u q : Ω → Fin 6) : Prop := ∃ l ∈ fpf15, suppB μ u q = graphB (permOf l)

theorem kind_of_shape {u q : Ω → Fin 6} {c : Fin 6} (hc : c ≠ 0) (h : shapeB (suppB μ u q) = true)
    (h0 : 0 < table μ u q 0 c) : SwapK μ u q c ∨ FpfK μ u q := by
  rcases shape_cases h (Ne.symm hc) (suppB_eq_true.mpr h0) with h1 | h1
  · left
    exact fun a b hab => h1 a b (suppB_eq_true.mpr hab)
  · right
    exact h1

/-- Step 2: two swap types are impossible. -/
theorem step2 {u qc qd : Ω → Fin 6} (hu : IsBalancedWord μ u) (hqc : IsBalancedWord μ qc)
    (_hqd : IsBalancedWord μ qd) {c d : Fin 6} (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hc4 : c ≠ 4) (hd4 : d ≠ 4)
    (hcd : c ≠ d) (hsc : SwapK μ u qc c) (hsd : SwapK μ u qd d)
    (hT : shapeB (suppB μ qc qd) = true) (h0c : 0 < table μ u qc 0 c) (hcdT : 0 < table μ qc qd c d) :
    False := by
  rcases shape_cases hT hcd (suppB_eq_true.mpr hcdT) with hT' | ⟨l, hl, hTl⟩
  · -- on `u = c`, `qc = c` almost everywhere; then `qc` has colour `c` on too much mass
    have hsub : {x | u x = c} ∪ {x | u x = 0 ∧ qc x = c} ⊆
        {x | qc x = c} ∪ (bad μ u qc ∪ bad μ u qd ∪ bad μ qc qd) := by
      intro x hx
      by_cases hN : x ∈ bad μ u qc ∪ bad μ u qd ∪ bad μ qc qd
      · exact Or.inr hN
      left
      simp only [Set.mem_union, not_or] at hN
      rcases hx with hx | hx
      · simp only [Set.mem_ofPred_eq] at hx ⊢
        have g1 := hsc _ _ (good hN.1.1)
        have g2 := hsd _ _ (good hN.1.2)
        have g3 := hT' _ _ (suppB_eq_true.mpr (good hN.2))
        rw [hx] at g1 g2
        simp only [Prod.mk.injEq] at g1 g2 g3
        rcases g2 with g2 | g2 | g2
        · rw [← g2] at g3
          rcases g3 with g3 | g3 | g3
          · exact g3
          · exact absurd g3.2 hcd
          · rcases g1 with g1 | g1 | g1
            · exact g1.symm
            · exact absurd g1.1 hc0
            · exact absurd (g3.1.symm.trans g1.2) hd0
        · exact absurd g2.1 hc0
        · exact absurd g2.1 hcd
      · exact hx.2
    have hdisj : Disjoint {x | u x = c} {x | u x = 0 ∧ qc x = c} :=
      Set.disjoint_left.mpr fun x h1 h2 => hc0 (h1.symm.trans h2.1)
    have hmeas : MeasurableSet {x | u x = 0 ∧ qc x = c} := measurableSet_cell hu.1 hqc.1 0 c
    have hle := measureReal_le_of_subset_union_null hsub
      (measure_union_null (measure_union_null (bad_null u qc) (bad_null u qd)) (bad_null qc qd))
    rw [measureReal_union hdisj hmeas, measureReal_eq_word hu c, measureReal_eq_word hqc c] at hle
    have : 0 < μ.real {x | u x = 0 ∧ qc x = c} := h0c
    linarith
  · -- `qc qd` would be a fixed-point-free involution, but it has the cell `(4, 4)`
    have hsub : {x | u x = 4} ⊆ {x | qc x = 4 ∧ qd x = 4} ∪ (bad μ u qc ∪ bad μ u qd) := by
      intro x hx
      by_cases hN : x ∈ bad μ u qc ∪ bad μ u qd
      · exact Or.inr hN
      left
      simp only [Set.mem_union, not_or] at hN
      simp only [Set.mem_ofPred_eq] at hx ⊢
      have g1 := hsc _ _ (good hN.1)
      have g2 := hsd _ _ (good hN.2)
      rw [hx] at g1 g2
      simp only [Prod.mk.injEq] at g1 g2
      refine ⟨?_, ?_⟩
      · rcases g1 with g1 | g1 | g1
        · exact g1.symm
        · exact absurd g1.1 (by decide)
        · exact absurd g1.1.symm hc4
      · rcases g2 with g2 | g2 | g2
        · exact g2.symm
        · exact absurd g2.1 (by decide)
        · exact absurd g2.1.symm hd4
    have hle := measureReal_le_of_subset_union_null hsub
      (measure_union_null (bad_null u qc) (bad_null u qd))
    rw [measureReal_eq_word hu 4] at hle
    have h44 : 0 < table μ qc qd 4 4 := lt_of_lt_of_le (by norm_num) hle
    have := congrFun (congrFun hTl 4) 4
    rw [suppB_eq_true.mpr h44] at this
    simp only [graphB, eq_comm (a := true), decide_eq_true_eq] at this
    exact fpf15_no_fix l hl 4 this

/-- Step 3: two fixed-point-free involutions are impossible. -/
theorem step3 {u qc qd : Ω → Fin 6} (hqc : IsBalancedWord μ qc) (hqd : IsBalancedWord μ qd)
    {c d : Fin 6} (hcd : c ≠ d) (hfc : FpfK μ u qc) (hfd : FpfK μ u qd)
    (hT : shapeB (suppB μ qc qd) = true) (h0c : 0 < table μ u qc 0 c) (h0d : 0 < table μ u qd 0 d) :
    False := by
  obtain ⟨lc, hlc, hSc⟩ := hfc
  obtain ⟨ld, hld, hSd⟩ := hfd
  have hgr : ∀ {q : Ω → Fin 6} {l : List Nat}, suppB μ u q = graphB (permOf l) →
      ∀ a b, 0 < table μ u q a b ↔ permOf l a = b := by
    intro q l h a b
    have := congrFun (congrFun h a) b
    rw [← suppB_eq_true, this]
    simp [graphB]
  have hc : permOf lc 0 = c := (hgr hSc 0 c).mp h0c
  have hd : permOf ld 0 = d := (hgr hSd 0 d).mp h0d
  -- the support of `(qc, qd)` lies in `pairG lc ld`
  have hsub : ∀ y z, 0 < table μ qc qd y z → pairG lc ld y z = true := by
    intro y z hyz
    obtain ⟨x, hx, hxN⟩ := exists_mem_not_mem_of_null hyz
      (measure_union_null (bad_null u qc) (bad_null u qd))
    simp only [Set.mem_union, not_or] at hxN
    simp only [Set.mem_ofPred_eq] at hx
    have g1 := (hgr hSc _ _).mp (good hxN.1)
    have g2 := (hgr hSd _ _).mp (good hxN.2)
    simp only [pairG, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨u x, mem_allCols _, by rw [g1, hx.1], by rw [g2, hx.2]⟩
  -- and equals it, since its rows are non-empty and `pairG lc ld` is a function graph
  have heq : suppB μ qc qd = pairG lc ld := by
    funext y z
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h; exact hsub y z (suppB_eq_true.mp h)
    · intro h
      have hrow := rowsNE_suppB hqc hqd
      simp only [rowsNE, List.all_eq_true, List.any_eq_true] at hrow
      obtain ⟨z', -, hz'⟩ := hrow y (mem_allCols y)
      have h2 := hsub y z' (suppB_eq_true.mp hz')
      simp only [pairG, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h h2
      obtain ⟨x, -, hx1, hx2⟩ := h
      obtain ⟨x', -, hx1', hx2'⟩ := h2
      have : x = x' := fpf15_inj lc hlc x x' (hx1.trans hx1'.symm)
      subst this
      rw [← hx2, hx2']
      exact hz'
  rw [heq, shapeB_pairG lc hlc ld hld (by rw [hc, hd]; exact hcd)] at hT
  exact absurd hT (by decide)

/-- **Lemma 8.4 (Lemma K)**, with Lemma 8.1: no nonempty 6-covering family of balanced words on a
probability space has all its pairs of the shapes of `shapeB`. -/
theorem lemmaK {J : Set (Ω → Fin 6)} (hbal : ∀ w ∈ J, IsBalancedWord μ w) (hcov : Covering μ 6 J)
    (hne : J.Nonempty) (hsh : ∀ p ∈ J, ∀ q ∈ J, shapeB (suppB μ p q) = true) : False := by
  obtain ⟨u, hu⟩ := hne
  have hu0 : 0 < μ.real (clsL [(u, (0 : Fin 6))]) := by
    have : clsL [(u, (0 : Fin 6))] = {x | u x = 0} := by ext x; simp [clsL]
    rw [this, measureReal_eq_word (hbal u hu) 0]
    norm_num
  obtain ⟨t, htJ, hpos⟩ := cover_iter hcov hu [1, 2, 3] [(u, 0)] (by decide) (by simp)
    (by simp [hu]) hu0
  set E := clsL ([1, 2, 3].map (fun c => (t c, c)) ++ [(u, (0 : Fin 6))])
  have hE : ∀ x ∈ E, u x = 0 ∧ t 1 x = 1 ∧ t 2 x = 2 ∧ t 3 x = 3 := by
    intro x hx
    simp only [E, clsL, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq, forall_eq_or_imp,
      forall_eq] at hx
    exact ⟨hx.2.2.2, hx.1, hx.2.1, hx.2.2.1⟩
  have hcell : ∀ (p q : Ω → Fin 6) (a b : Fin 6), (∀ x ∈ E, p x = a ∧ q x = b) →
      0 < table μ p q a b := by
    intro p q a b h
    refine lt_of_lt_of_le hpos (measureReal_mono fun x hx => h x hx)
  have h0 : ∀ c : Fin 6, c = 1 ∨ c = 2 ∨ c = 3 → 0 < table μ u (t c) 0 c := by
    rintro c (rfl | rfl | rfl)
    · exact hcell _ _ _ _ fun x hx => ⟨(hE x hx).1, (hE x hx).2.1⟩
    · exact hcell _ _ _ _ fun x hx => ⟨(hE x hx).1, (hE x hx).2.2.1⟩
    · exact hcell _ _ _ _ fun x hx => ⟨(hE x hx).1, (hE x hx).2.2.2⟩
  have hcd : ∀ c d : Fin 6, (c = 1 ∨ c = 2 ∨ c = 3) → (d = 1 ∨ d = 2 ∨ d = 3) →
      0 < table μ (t c) (t d) c d := by
    have hv : ∀ c : Fin 6, (c = 1 ∨ c = 2 ∨ c = 3) → ∀ x ∈ E, t c x = c := by
      rintro c (rfl | rfl | rfl) x hx
      · exact (hE x hx).2.1
      · exact (hE x hx).2.2.1
      · exact (hE x hx).2.2.2
    intro c d hc hd
    exact hcell _ _ _ _ fun x hx => ⟨hv c hc x hx, hv d hd x hx⟩
  have hk : ∀ c : Fin 6, (c = 1 ∨ c = 2 ∨ c = 3) → SwapK μ u (t c) c ∨ FpfK μ u (t c) := by
    intro c hc
    have hc0 : c ≠ 0 := by rcases hc with rfl | rfl | rfl <;> decide
    exact kind_of_shape hc0 (hsh u hu (t c) (htJ c)) (h0 c hc)
  have two : ∀ c d : Fin 6, (c = 1 ∨ c = 2 ∨ c = 3) → (d = 1 ∨ d = 2 ∨ d = 3) → c ≠ d →
      (SwapK μ u (t c) c ∧ SwapK μ u (t d) d) ∨ (FpfK μ u (t c) ∧ FpfK μ u (t d)) → False := by
    intro c d hc hd hne hkind
    have hc0 : c ≠ 0 := by rcases hc with rfl | rfl | rfl <;> decide
    have hd0 : d ≠ 0 := by rcases hd with rfl | rfl | rfl <;> decide
    have hc4 : c ≠ 4 := by rcases hc with rfl | rfl | rfl <;> decide
    have hd4 : d ≠ 4 := by rcases hd with rfl | rfl | rfl <;> decide
    rcases hkind with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact step2 (hbal u hu) (hbal _ (htJ c)) (hbal _ (htJ d)) hc0 hd0 hc4 hd4 hne h1 h2
        (hsh _ (htJ c) _ (htJ d)) (h0 c hc) (hcd c d hc hd)
    · exact step3 (hbal _ (htJ c)) (hbal _ (htJ d)) hne h1 h2 (hsh _ (htJ c) _ (htJ d))
        (h0 c hc) (h0 d hd)
  have k1 := hk 1 (by decide)
  have k2 := hk 2 (by decide)
  have k3 := hk 3 (by decide)
  rcases k1 with k1 | k1 <;> rcases k2 with k2 | k2
  · exact two 1 2 (by decide) (by decide) (by decide) (Or.inl ⟨k1, k2⟩)
  · rcases k3 with k3 | k3
    · exact two 1 3 (by decide) (by decide) (by decide) (Or.inl ⟨k1, k3⟩)
    · exact two 2 3 (by decide) (by decide) (by decide) (Or.inr ⟨k2, k3⟩)
  · rcases k3 with k3 | k3
    · exact two 2 3 (by decide) (by decide) (by decide) (Or.inl ⟨k2, k3⟩)
    · exact two 1 3 (by decide) (by decide) (by decide) (Or.inr ⟨k1, k3⟩)
  · exact two 1 2 (by decide) (by decide) (by decide) (Or.inr ⟨k1, k2⟩)

end Erdos811.Pp
