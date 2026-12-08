/-
Theorem L5, Lemma 5.3 and Step 6 of `prover/proofs/L5_v3.md`: counting rainbow 3-walks
`u — p — q — w` with `u ∈ U ⊆ Y`, `p ∈ X`, `q ∈ Y`, `w ∈ W ⊆ X`, all three edges `B`-coloured.

For fixed `(u, w)` a walk is stored as the pair `t = (q, p)`, so `t.1 = q ∈ Y` and `t.2 = p ∈ X`.
Its colours are `β = c u p`, `γ = c q p`, `β' = c q w`.
-/
import Erdos811.L5.Basic
import Erdos811.L5.Sidorenko

open Finset

namespace Erdos811.L5

variable {V : Type*} [Fintype V] [DecidableEq V]

section defs

variable (c : V → V → Fin 6) (B : Finset (Fin 6)) (side : V → Bool)

/-- The walks `u — p — q — w` for fixed ends, as pairs `(q, p)`. -/
def wk (u w : V) : Finset (V × V) :=
  Finset.univ.filter fun t : V × V =>
    side t.1 = false ∧ side t.2 = true ∧ c u t.2 ∈ B ∧ c t.1 t.2 ∈ B ∧ c t.1 w ∈ B

/-- Rainbow walks. -/
def rb (u w : V) : Finset (V × V) :=
  (wk c B side u w).filter fun t =>
    c u t.2 ≠ c t.1 t.2 ∧ c t.1 t.2 ≠ c t.1 w ∧ c u t.2 ≠ c t.1 w

/-- Monochromatic walks. -/
def mono (u w : V) : Finset (V × V) :=
  (wk c B side u w).filter fun t => c u t.2 = c t.1 t.2 ∧ c t.1 t.2 = c t.1 w

/-- Rainbow walks that avoid `p = x` and `q = y`. -/
def good (x y u w : V) : Finset (V × V) :=
  (rb c B side u w).filter fun t => t.2 ≠ x ∧ t.1 ≠ y

/-- `N^B(u)`: the `B`-neighbours of `u` in `X`. -/
def PU (u : V) : Finset V := Finset.univ.filter fun p => side p = true ∧ c u p ∈ B

/-- The `B`-neighbours of `w` in `Y`. -/
def QW (w : V) : Finset V := Finset.univ.filter fun q => side q = false ∧ c q w ∈ B

/-- The pairs `(q, p) ∈ Y × X` whose colour is not in `B`; `|ZA| = Z_A`. -/
def ZA : Finset (V × V) :=
  Finset.univ.filter fun t : V × V => side t.1 = false ∧ side t.2 = true ∧ c t.1 t.2 ∉ B

end defs

variable {c : V → V → Fin 6} {d : ℕ} {A B : Finset (Fin 6)} {side : V → Bool}

omit [DecidableEq V] in
theorem mem_wk {u w : V} {t : V × V} : t ∈ wk c B side u w ↔
    side t.1 = false ∧ side t.2 = true ∧ c u t.2 ∈ B ∧ c t.1 t.2 ∈ B ∧ c t.1 w ∈ B := by
  simp [wk]

omit [DecidableEq V] in
/-- (5.3c), the inclusion–exclusion identity, for fixed ends. -/
theorem wk_incl_excl (u w : V) :
    #(rb c B side u w) + #{t ∈ wk c B side u w | c u t.2 = c t.1 t.2}
      + #{t ∈ wk c B side u w | c t.1 t.2 = c t.1 w}
      + #{t ∈ wk c B side u w | c u t.2 = c t.1 w}
      = #(wk c B side u w) + 2 * #(mono c B side u w) := by
  unfold rb mono
  simp only [Finset.card_filter]
  rw [Finset.card_eq_sum_ones (wk c B side u w), Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h1 : c u t.2 = c t.1 t.2 <;> by_cases h2 : c t.1 t.2 = c t.1 w <;>
    by_cases h3 : c u t.2 = c t.1 w <;> simp_all

/-- Lemma 5.3 (ii), first bound, for fixed ends. -/
theorem n12_le (h : SymBal c d) (hB : #B = 3) {u : V} (w : V) (hu : side u = false) :
    #{t ∈ wk c B side u w | c u t.2 = c t.1 t.2} ≤ 3 * (d * d) := by
  have hP : #{p : V | p ≠ u ∧ c u p ∈ B} = 3 * d := by rw [h.degS, hB]
  calc #{t ∈ wk c B side u w | c u t.2 = c t.1 t.2}
      ≤ #{p : V | p ≠ u ∧ c u p ∈ B} * d := by
        apply card_le_of_snd
        · intro t ht
          rw [Finset.mem_filter, mem_wk] at ht
          obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨(ne_of_side hu h2).symm, h3⟩
        · intro b _
          refine ⟨Finset.univ.filter fun q => q ≠ b ∧ c q b = c u b, (h.deg' b _).le, ?_⟩
          intro t ht hb
          rw [Finset.mem_filter, mem_wk] at ht
          obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := ht
          subst hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨ne_of_side h1 h2, h6.symm⟩
    _ = 3 * (d * d) := by rw [hP]; ring

/-- Lemma 5.3 (ii), second bound, for fixed ends. -/
theorem n23_le (h : SymBal c d) (hB : #B = 3) (u : V) {w : V} (hw : side w = true) :
    #{t ∈ wk c B side u w | c t.1 t.2 = c t.1 w} ≤ 3 * (d * d) := by
  have hP : #{q : V | q ≠ w ∧ c q w ∈ B} = 3 * d := by rw [h.degS', hB]
  calc #{t ∈ wk c B side u w | c t.1 t.2 = c t.1 w}
      ≤ #{q : V | q ≠ w ∧ c q w ∈ B} * d := by
        apply card_le_of_fst
        · intro t ht
          rw [Finset.mem_filter, mem_wk] at ht
          obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨ne_of_side h1 hw, h5⟩
        · intro a _
          refine ⟨Finset.univ.filter fun p => p ≠ a ∧ c a p = c a w, (h.deg a _).le, ?_⟩
          intro t ht ha
          rw [Finset.mem_filter, mem_wk] at ht
          obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := ht
          subst ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨(ne_of_side h1 h2).symm, h6⟩
    _ = 3 * (d * d) := by rw [hP]; ring

/-- Lemma 5.3 (ii), third bound, for fixed ends. -/
theorem n13_le (h : SymBal c d) (hB : #B = 3) {u w : V} (hu : side u = false)
    (hw : side w = true) :
    #{t ∈ wk c B side u w | c u t.2 = c t.1 w} ≤ 3 * (d * d) := by
  have hP : #{p : V | p ≠ u ∧ c u p ∈ B} = 3 * d := by rw [h.degS, hB]
  calc #{t ∈ wk c B side u w | c u t.2 = c t.1 w}
      ≤ #{p : V | p ≠ u ∧ c u p ∈ B} * d := by
        apply card_le_of_snd
        · intro t ht
          rw [Finset.mem_filter, mem_wk] at ht
          obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨(ne_of_side hu h2).symm, h3⟩
        · intro b _
          refine ⟨Finset.univ.filter fun q => q ≠ w ∧ c q w = c u b, (h.deg' w _).le, ?_⟩
          intro t ht hb
          rw [Finset.mem_filter, mem_wk] at ht
          obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := ht
          subst hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨ne_of_side h1 hw, h6.symm⟩
    _ = 3 * (d * d) := by rw [hP]; ring

/-- Step 6: at most `3d` walks have `p = x`. -/
theorem dx_le (h : SymBal c d) (hB : #B = 3) (u w : V) {x : V} (hx : side x = true) :
    #{t ∈ wk c B side u w | t.2 = x} ≤ 3 * d := by
  have hP : #{q : V | q ≠ x ∧ c q x ∈ B} = 3 * d := by rw [h.degS', hB]
  rw [← hP]
  apply card_le_of_snd_eq _ _ x
  · intro t ht
    rw [Finset.mem_filter, mem_wk] at ht
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨ne_of_side h1 hx, h6 ▸ h4⟩
  · intro t ht
    exact (Finset.mem_filter.mp ht).2

/-- Step 6: at most `3d` walks have `q = y`. -/
theorem dy_le (h : SymBal c d) (hB : #B = 3) (u w : V) {y : V} (hy : side y = false) :
    #{t ∈ wk c B side u w | t.1 = y} ≤ 3 * d := by
  have hP : #{p : V | p ≠ y ∧ c y p ∈ B} = 3 * d := by rw [h.degS, hB]
  rw [← hP]
  apply card_le_of_fst_eq _ _ y
  · intro t ht
    rw [Finset.mem_filter, mem_wk] at ht
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(ne_of_side hy h2).symm, h6 ▸ h4⟩
  · intro t ht
    exact (Finset.mem_filter.mp ht).2

/-- (5.3c) with the bounds (ii) and the discarded walks of Step 6, for fixed ends. -/
theorem wk_good_ge (h : SymBal c d) (hB : #B = 3) {u w x y : V} (hu : side u = false)
    (hw : side w = true) (hx : side x = true) (hy : side y = false) :
    #(wk c B side u w) + 2 * #(mono c B side u w)
      ≤ #(good c B side x y u w) + 9 * (d * d) + 6 * d := by
  have h0 := wk_incl_excl (c := c) (B := B) (side := side) u w
  have h1 := n12_le h hB w hu
  have h2 := n23_le h hB u hw
  have h3 := n13_le h hB hu hw
  have h4 := dx_le h hB u w hx
  have h5 := dy_le h hB u w hy
  have h6 : #(rb c B side u w) ≤ #(good c B side x y u w)
      + #{t ∈ wk c B side u w | t.2 = x} + #{t ∈ wk c B side u w | t.1 = y} := by
    refine le_trans (Finset.card_le_card ?_)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    intro t ht
    simp only [good, Finset.mem_union, Finset.mem_filter]
    by_cases h7 : t.2 = x
    · exact Or.inl (Or.inr ⟨(Finset.mem_filter.mp ht).1, h7⟩)
    · by_cases h8 : t.1 = y
      · exact Or.inr ⟨(Finset.mem_filter.mp ht).1, h8⟩
      · exact Or.inl (Or.inl ⟨ht, h7, h8⟩)
  omega

/-- Lemma 5.3 (iii), for fixed ends: all pairs of `N^B(w) × N^B(u)` are walks except the
`A`-coloured ones. -/
theorem wk_ge (u w : V) :
    #(QW c B side w) * #(PU c B side u) ≤ #(wk c B side u w) + #(ZA c B side) := by
  rw [← Finset.card_product]
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro t ht
  simp only [Finset.mem_product, QW, PU, Finset.mem_filter, Finset.mem_univ, true_and] at ht
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ht
  rw [Finset.mem_union, mem_wk]
  by_cases h5 : c t.1 t.2 ∈ B
  · exact Or.inl ⟨h1, h3, h4, h5, h2⟩
  · refine Or.inr ?_
    simp only [ZA, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨h1, h3, h5⟩

/-- Lemma 5.3 (iii): `|N^B(u)| ≥ 3d − β(u)` for `u ∈ Y`. -/
theorem PU_ge (h : SymBal c d) (hB : #B = 3) (hAB : ∀ k, k ∈ B ↔ k ∉ A) {u : V}
    (hu : side u = false) : 3 * d ≤ #(PU c B side u) + bdeg c A side u := by
  have hP : #{p : V | p ≠ u ∧ c u p ∈ B} = 3 * d := by rw [h.degS, hB]
  rw [← hP]
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro v hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
  simp only [Finset.mem_union, PU, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hs : side v = true
  · exact Or.inl ⟨hs, hv.2⟩
  · refine Or.inr ⟨hv.1, ?_⟩
    have hs' : side v = false := by simpa using hs
    unfold Bad
    rw [hu, hs']
    simpa using (hAB _).mp hv.2

/-- Lemma 5.3 (iii): the same for `w ∈ X`. -/
theorem QW_ge (h : SymBal c d) (hB : #B = 3) (hAB : ∀ k, k ∈ B ↔ k ∉ A) {w : V}
    (hw : side w = true) : 3 * d ≤ #(QW c B side w) + bdeg c A side w := by
  have hP : #{q : V | q ≠ w ∧ c q w ∈ B} = 3 * d := by rw [h.degS', hB]
  rw [← hP]
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro v hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
  simp only [Finset.mem_union, QW, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hs : side v = false
  · exact Or.inl ⟨hs, hv.2⟩
  · refine Or.inr ⟨hv.1, ?_⟩
    have hs' : side v = true := by simpa using hs
    unfold Bad
    rw [hw, hs', h.symm w v]
    simpa using (hAB _).mp hv.2

/-- `Z_A ≤ Z`: an `A`-coloured crossing pair is a bad edge, counted from both ends. -/
theorem ZA_le (h : SymBal c d) (hAB : ∀ k, k ∈ B ↔ k ∉ A) :
    2 * #(ZA c B side) ≤ btot c A side := by
  have hmem : ∀ t ∈ ZA c B side, side t.1 = false ∧ side t.2 = true ∧ c t.1 t.2 ∈ A := by
    intro t ht
    simp only [ZA, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    refine ⟨ht.1, ht.2.1, ?_⟩
    by_contra hA
    exact ht.2.2 ((hAB _).mpr hA)
  have h1 : #(ZA c B side) ≤ ∑ v with side v = false, bdeg c A side v := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := {v | side v = false})
      (fun t ht => by simpa using (hmem t ht).1)]
    refine Finset.sum_le_sum fun q _ => ?_
    apply card_le_of_fst_eq _ _ q
    · intro t ht
      rw [Finset.mem_filter] at ht
      obtain ⟨h1, h2, h3⟩ := hmem t ht.1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨(ne_of_side (ht.2 ▸ h1) h2).symm, ?_⟩
      unfold Bad
      rw [← ht.2, h1, h2]
      simpa using h3
    · intro t ht
      exact (Finset.mem_filter.mp ht).2
  have h2 : #(ZA c B side) ≤ ∑ v with ¬ side v = false, bdeg c A side v := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := {v | ¬ side v = false})
      (fun t ht => by simpa using (hmem t ht).2.1)]
    refine Finset.sum_le_sum fun p _ => ?_
    apply card_le_of_snd_eq _ _ p
    · intro t ht
      rw [Finset.mem_filter] at ht
      obtain ⟨h1, h2, h3⟩ := hmem t ht.1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨ne_of_side h1 (ht.2 ▸ h2), ?_⟩
      unfold Bad
      rw [← ht.2, h1, h2, h.symm t.2 t.1]
      simpa using h3
    · intro t ht
      exact (Finset.mem_filter.mp ht).2
  have h3 : btot c A side = ∑ v with side v = false, bdeg c A side v
      + ∑ v with ¬ side v = false, bdeg c A side v :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
  omega

/-- `β(U) + β(W) ≤ 2Z` for `U ⊆ Y`, `W ⊆ X`. -/
theorem bdeg_sum_le (U W : Finset V) (hU : ∀ u ∈ U, side u = false)
    (hW : ∀ w ∈ W, side w = true) :
    ∑ u ∈ U, bdeg c A side u + ∑ w ∈ W, bdeg c A side w ≤ btot c A side := by
  have hdisj : Disjoint U W := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    exact ne_of_side (hU v hv) (hW v hv') rfl
  rw [← Finset.sum_union hdisj]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem cube_sum_three (x y z : ℕ) : (x + y + z) ^ 3 ≤ 9 * (x ^ 3 + y ^ 3 + z ^ 3) := by
  zify
  have hx : (0 : ℤ) ≤ x := Int.natCast_nonneg x
  have hy : (0 : ℤ) ≤ y := Int.natCast_nonneg y
  have hz : (0 : ℤ) ≤ z := Int.natCast_nonneg z
  nlinarith [mul_nonneg (add_nonneg hx hy) (sq_nonneg ((x : ℤ) - y)),
    mul_nonneg (add_nonneg hy hz) (sq_nonneg ((y : ℤ) - z)),
    mul_nonneg (add_nonneg hx hz) (sq_nonneg ((x : ℤ) - z)),
    mul_nonneg (add_nonneg (add_nonneg hx hy) hz)
      (add_nonneg (add_nonneg (sq_nonneg ((x : ℤ) - y)) (sq_nonneg ((y : ℤ) - z)))
        (sq_nonneg ((x : ℤ) - z)))]

/-- Power mean for three terms indexed by a 3-element set. -/
theorem cube_sum_le (hB : #B = 3) (e : Fin 6 → ℕ) :
    (∑ b ∈ B, e b) ^ 3 ≤ 9 * ∑ b ∈ B, e b ^ 3 := by
  obtain ⟨b1, b2, b3, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hB
  rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
    Finset.sum_singleton, Finset.sum_insert (by simp [h12, h13]),
    Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
  have := cube_sum_three (e b1) (e b2) (e b3)
  linarith

omit [Fintype V] in
/-- Monochromatic walks of colour `b` between `U` and `W`, counted from the middle edge:
Lemma 5.4 applied to the graph `H_b` of `b`-coloured `U–W` pairs. -/
theorem mono_b_ge (U W : Finset V) (b : Fin 6) :
    #{t ∈ U ×ˢ W | c t.1 t.2 = b} ^ 3 ≤ #U * #W *
      ∑ uw ∈ U ×ˢ W, #{t ∈ U ×ˢ W | c uw.1 t.2 = b ∧ c t.1 t.2 = b ∧ c t.1 uw.2 = b} := by
  have hS := sidorenko_P4 U W {t ∈ U ×ˢ W | c t.1 t.2 = b} (Finset.filter_subset _ _)
    (fun q => #{w ∈ W | c q w = b}) (fun p => #{u ∈ U | c u p = b})
    (by
      intro a _
      apply card_le_of_fst_eq _ _ a
      · intro t ht
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at ht
        rw [Finset.mem_filter]
        exact ⟨ht.1.1.2, ht.2 ▸ ht.1.2⟩
      · intro t ht
        exact (Finset.mem_filter.mp ht).2)
    (by
      intro a _
      apply card_le_of_snd_eq _ _ a
      · intro t ht
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at ht
        rw [Finset.mem_filter]
        exact ⟨ht.1.1.1, ht.2 ▸ ht.1.2⟩
      · intro t ht
        exact (Finset.mem_filter.mp ht).2)
  refine le_trans hS (Nat.mul_le_mul_left _ (le_of_eq ?_))
  -- double counting
  have hdc : ∑ uw ∈ U ×ˢ W, #{t ∈ U ×ˢ W | c uw.1 t.2 = b ∧ c t.1 t.2 = b ∧ c t.1 uw.2 = b}
      = ∑ t ∈ U ×ˢ W, #{uw ∈ U ×ˢ W | c uw.1 t.2 = b ∧ c t.1 t.2 = b ∧ c t.1 uw.2 = b} := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [hdc, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs with hb
  · have : {uw ∈ U ×ˢ W | c uw.1 t.2 = b ∧ c t.1 t.2 = b ∧ c t.1 uw.2 = b}
        = {u ∈ U | c u t.2 = b} ×ˢ {w ∈ W | c t.1 w = b} := by
      ext uw
      simp only [Finset.mem_filter, Finset.mem_product]
      tauto
    rw [this, Finset.card_product, mul_comm]
  · symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro uw _ hcon
    exact hb hcon.2.1

/-- (5.3b): with `S3 = Σ_{b ∈ B} e_b(U, W)`, `s ≤ S3 + Z_A` and `S3³ ≤ 9 s M`. -/
theorem mono_ge (hB : #B = 3) (U W : Finset V)
    (hU : ∀ u ∈ U, side u = false) (hW : ∀ w ∈ W, side w = true) :
    ∃ S3 : ℕ, #U * #W ≤ S3 + #(ZA c B side) ∧
      S3 ^ 3 ≤ 9 * (#U * #W) * ∑ u ∈ U, ∑ w ∈ W, #(mono c B side u w) := by
  refine ⟨∑ b ∈ B, #{t ∈ U ×ˢ W | c t.1 t.2 = b}, ?_, ?_⟩
  · have h1 : #{t ∈ U ×ˢ W | c t.1 t.2 ∈ B} = ∑ b ∈ B, #{t ∈ U ×ˢ W | c t.1 t.2 = b} := by
      rw [Finset.card_eq_sum_card_fiberwise (s := {t ∈ U ×ˢ W | c t.1 t.2 ∈ B})
        (f := fun t : V × V => c t.1 t.2) (t := B)
        (fun t ht => (Finset.mem_filter.mp ht).2)]
      refine Finset.sum_congr rfl fun b hb => ?_
      congr 1
      ext t
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3 ▸ hb⟩, h3⟩
    have h2 : #{t ∈ U ×ˢ W | ¬ c t.1 t.2 ∈ B} ≤ #(ZA c B side) := by
      refine Finset.card_le_card ?_
      intro t ht
      rw [Finset.mem_filter, Finset.mem_product] at ht
      simp only [ZA, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hU _ ht.1.1, hW _ ht.1.2, ht.2⟩
    have h3 := Finset.card_filter_add_card_filter_not (s := U ×ˢ W) (fun t => c t.1 t.2 ∈ B)
    rw [Finset.card_product] at h3
    omega
  · have hmono : ∀ uw ∈ U ×ˢ W,
        ∑ b ∈ B, #{t ∈ U ×ˢ W | c uw.1 t.2 = b ∧ c t.1 t.2 = b ∧ c t.1 uw.2 = b}
          ≤ #(mono c B side uw.1 uw.2) := by
      intro uw _
      rw [Finset.card_eq_sum_card_fiberwise (s := mono c B side uw.1 uw.2)
        (f := fun t : V × V => c uw.1 t.2) (t := B)
        (fun t ht => (mem_wk.mp (Finset.mem_filter.mp ht).1).2.2.1)]
      refine Finset.sum_le_sum fun b hb => Finset.card_le_card ?_
      intro t ht
      rw [Finset.mem_filter, Finset.mem_product] at ht
      obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := ht
      rw [Finset.mem_filter, mono, Finset.mem_filter, mem_wk]
      exact ⟨⟨⟨hU _ h1, hW _ h2, h3 ▸ hb, h4 ▸ hb, h5 ▸ hb⟩, h3.trans h4.symm, h4.trans h5.symm⟩,
        h3⟩
    calc (∑ b ∈ B, #{t ∈ U ×ˢ W | c t.1 t.2 = b}) ^ 3
        ≤ 9 * ∑ b ∈ B, #{t ∈ U ×ˢ W | c t.1 t.2 = b} ^ 3 := cube_sum_le hB _
      _ ≤ 9 * ∑ b ∈ B, #U * #W * ∑ uw ∈ U ×ˢ W,
            #{t ∈ U ×ˢ W | c uw.1 t.2 = b ∧ c t.1 t.2 = b ∧ c t.1 uw.2 = b} :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum fun b _ => mono_b_ge U W b)
      _ = 9 * (#U * #W) * ∑ uw ∈ U ×ˢ W, ∑ b ∈ B,
            #{t ∈ U ×ˢ W | c uw.1 t.2 = b ∧ c t.1 t.2 = b ∧ c t.1 uw.2 = b} := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          ring
      _ ≤ 9 * (#U * #W) * ∑ uw ∈ U ×ˢ W, #(mono c B side uw.1 uw.2) :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum hmono)
      _ = 9 * (#U * #W) * ∑ u ∈ U, ∑ w ∈ W, #(mono c B side u w) := by
          rw [Finset.sum_product]

/-- The arithmetic of Step 6 over the reals.  With `s = u w`, `Z = zo / 2`:
`s ≥ d²/8`, `Z ≤ 38·10⁻⁵ d² ≤ 304·10⁻⁵ s`, `9 T ≥ (1 − 304·10⁻⁵)³ s² ≥ 0.9909 s²`,
`Ws ≥ 9 d² s − 7 d² Z`, and `0.2202 s² > 7 d² Z + 6 d s` for `d ≥ 1000`. -/
theorem final_arith_real (D u w bU bW za zo T Ws pu qw S3 : ℝ) (hD : 1000 ≤ D)
    (hbU0 : 0 ≤ bU) (hbW0 : 0 ≤ bW) (hza0 : 0 ≤ za) (hqw0 : 0 ≤ qw)
    (hu1 : D ≤ 2 * u) (hu2 : u ≤ D) (hw1 : D ≤ 4 * w) (hw2 : w ≤ D)
    (hb : bU + bW ≤ zo) (hza : 2 * za ≤ zo) (hzo : 100000 * zo ≤ 2 * (6 * D + 1) ^ 2)
    (hpu : 3 * D * u ≤ pu + bU) (hqw : 3 * D * w ≤ qw + bW)
    (hWs : qw * pu ≤ Ws + za * (u * w))
    (hS3 : u * w ≤ S3 + za) (hT : S3 ^ 3 ≤ 9 * (u * w) * T)
    (hfin : Ws + 2 * T ≤ u * w * (9 * (D * D) + 6 * D)) : False := by
  have hD0 : (0 : ℝ) ≤ D := by linarith
  have hu0 : 0 ≤ u := by linarith
  have hw0 : 0 ≤ w := by linarith
  -- `2Z ≤ 76·10⁻⁵ d²`
  have hDD : 1000 * D ≤ D ^ 2 := by linarith [mul_nonneg (sub_nonneg.mpr hD) hD0]
  have hzo2 : zo ≤ 76 / 100000 * D ^ 2 := by linarith
  -- `d²/8 ≤ s ≤ d²`
  have hs1 : D ^ 2 ≤ 8 * (u * w) := by
    linarith [mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr hw1),
      mul_nonneg hD0 (sub_nonneg.mpr hu1), mul_nonneg hD0 (sub_nonneg.mpr hw1)]
  have hs2 : u * w ≤ D ^ 2 := by
    linarith [mul_nonneg (sub_nonneg.mpr hu2) hw0, mul_nonneg hD0 (sub_nonneg.mpr hw2)]
  have hs0 : 0 < u * w := by linarith
  -- the standing hypothesis of Lemma 5.3
  have hpu0 : 0 ≤ 3 * D * u - bU := by linarith [mul_nonneg hD0 (sub_nonneg.mpr hu1)]
  have hqw1 : 0 ≤ 3 * D * w - bW := by linarith [mul_nonneg hD0 (sub_nonneg.mpr hw1)]
  -- Lemma 5.3 (iii)
  have hprod : (3 * D * w - bW) * (3 * D * u - bU) ≤ qw * pu :=
    mul_le_mul (by linarith) (by linarith) hpu0 hqw0
  have hexp : 9 * D ^ 2 * (u * w) - 3 * D ^ 2 * zo ≤ (3 * D * w - bW) * (3 * D * u - bU) := by
    linarith [mul_nonneg (mul_nonneg hD0 hbU0) (sub_nonneg.mpr hw2),
      mul_nonneg (mul_nonneg hD0 hbW0) (sub_nonneg.mpr hu2), mul_nonneg hbU0 hbW0,
      mul_nonneg (sq_nonneg D) (sub_nonneg.mpr hb)]
  have hzas : za * (u * w) ≤ zo / 2 * D ^ 2 := by
    linarith [mul_nonneg hza0 (sub_nonneg.mpr hs2), mul_nonneg (sq_nonneg D) (sub_nonneg.mpr hza)]
  have hWs2 : 9 * D ^ 2 * (u * w) - 7 / 2 * (D ^ 2 * zo) ≤ Ws := by linarith
  -- Lemma 5.3 (iv)
  have hS3lo : 99696 / 100000 * (u * w) ≤ S3 := by linarith
  have hcube : (99696 / 100000 * (u * w)) ^ 3 ≤ S3 ^ 3 :=
    pow_le_pow_left₀ (by positivity) hS3lo 3
  have hT2 : 9909 / 10000 * (u * w) ^ 2 ≤ 9 * T := by
    have h1 : (u * w) * (9909 / 10000 * (u * w) ^ 2) ≤ (u * w) * (9 * T) := by
      have h2 : 9909 / 10000 * (u * w) ^ 3 ≤ (99696 / 100000 * (u * w)) ^ 3 := by
        have h3 : (0 : ℝ) ≤ (u * w) ^ 3 := by positivity
        linarith
      linarith
    exact le_of_mul_le_mul_left h1 hs0
  -- the bracket
  have hA1 : D ^ 2 / 8 * (u * w) ≤ (u * w) ^ 2 := by
    linarith [mul_nonneg hs0.le (sub_nonneg.mpr hs1)]
  have hA2 : D ^ 2 * D ^ 2 ≤ 8 * (u * w) * D ^ 2 := by
    linarith [mul_nonneg (sq_nonneg D) (sub_nonneg.mpr hs1)]
  have hDs : 0 < D * (u * w) := by positivity
  have hA3 : 1000 * (D * (u * w)) ≤ D ^ 2 * (u * w) := by
    linarith [mul_nonneg (sub_nonneg.mpr hD) hDs.le]
  have hA4 : D ^ 2 * zo ≤ 76 / 100000 * (D ^ 2 * D ^ 2) := by
    linarith [mul_nonneg (sq_nonneg D) (sub_nonneg.mpr hzo2)]
  linarith

/-- The arithmetic of Step 6 (the bracket `(1/36)(1−304ζ0)³ − 2128ζ0 − 6/d > 0`). -/
theorem final_arith (d u w bU bW za zo T Ws pu qw S3 : ℕ) (hd : 1000 ≤ d)
    (hu1 : d ≤ 2 * u) (hu2 : u ≤ d) (hw1 : d ≤ 4 * w) (hw2 : w ≤ d)
    (hb : bU + bW ≤ zo) (hza : 2 * za ≤ zo) (hzo : 100000 * zo ≤ 2 * (6 * d + 1) ^ 2)
    (hpu : 3 * d * u ≤ pu + bU) (hqw : 3 * d * w ≤ qw + bW)
    (hWs : qw * pu ≤ Ws + za * (u * w))
    (hS3 : u * w ≤ S3 + za) (hT : S3 ^ 3 ≤ 9 * (u * w) * T)
    (hfin : Ws + 2 * T ≤ u * w * (9 * (d * d) + 6 * d)) : False :=
  final_arith_real d u w bU bW za zo T Ws pu qw S3 (by exact_mod_cast hd)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by exact_mod_cast hu1) (by exact_mod_cast hu2) (by exact_mod_cast hw1)
    (by exact_mod_cast hw2) (by exact_mod_cast hb) (by exact_mod_cast hza)
    (by exact_mod_cast hzo) (by exact_mod_cast hpu) (by exact_mod_cast hqw)
    (by exact_mod_cast hWs) (by exact_mod_cast hS3) (by exact_mod_cast hT)
    (by exact_mod_cast hfin)

/-- **Step 6.**  A rainbow walk `u — p — q — w` with `p ≠ x` and `q ≠ y` exists. -/
theorem exists_good_walk (h : SymBal c d) (hd : 1000 ≤ d) (hB : #B = 3)
    (hAB : ∀ k, k ∈ B ↔ k ∉ A) (U W : Finset V) (hU : ∀ u ∈ U, side u = false)
    (hW : ∀ w ∈ W, side w = true) (hU1 : d ≤ 2 * #U) (hU2 : #U ≤ d) (hW1 : d ≤ 4 * #W)
    (hW2 : #W ≤ d) (htot : 100000 * btot c A side ≤ 2 * (6 * d + 1) ^ 2) {x y : V}
    (hx : side x = true) (hy : side y = false) :
    ∃ u ∈ U, ∃ w ∈ W, ∃ q p : V, side q = false ∧ side p = true ∧
      c u p ∈ B ∧ c q p ∈ B ∧ c q w ∈ B ∧
      c u p ≠ c q p ∧ c q p ≠ c q w ∧ c u p ≠ c q w ∧ p ≠ x ∧ q ≠ y := by
  by_contra hcon
  have hgood : ∀ u ∈ U, ∀ w ∈ W, #(good c B side x y u w) = 0 := by
    intro u hu w hw
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro t ht
    simp only [good, rb, Finset.mem_filter, mem_wk] at ht
    obtain ⟨⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8⟩, h9, h10⟩ := ht
    exact hcon ⟨u, hu, w, hw, t.1, t.2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  obtain ⟨S3, hS3a, hS3b⟩ := mono_ge (c := c) hB U W hU hW
  have hfin : ∑ u ∈ U, ∑ w ∈ W, #(wk c B side u w) + 2 * ∑ u ∈ U, ∑ w ∈ W, #(mono c B side u w)
      ≤ #U * #W * (9 * (d * d) + 6 * d) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    calc ∑ u ∈ U, (∑ w ∈ W, #(wk c B side u w) + 2 * ∑ w ∈ W, #(mono c B side u w))
        ≤ ∑ u ∈ U, #W * (9 * (d * d) + 6 * d) := by
          refine Finset.sum_le_sum fun u hu => ?_
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          calc ∑ w ∈ W, (#(wk c B side u w) + 2 * #(mono c B side u w))
              ≤ ∑ _w ∈ W, (9 * (d * d) + 6 * d) := by
                refine Finset.sum_le_sum fun w hw => ?_
                have := wk_good_ge h hB (hU u hu) (hW w hw) hx hy
                rw [hgood u hu w hw] at this
                omega
            _ = #W * (9 * (d * d) + 6 * d) := by simp
      _ = #U * #W * (9 * (d * d) + 6 * d) := by simp [mul_assoc]
  have hpu : 3 * d * #U ≤ ∑ u ∈ U, #(PU c B side u) + ∑ u ∈ U, bdeg c A side u := by
    rw [← Finset.sum_add_distrib]
    calc 3 * d * #U = ∑ _u ∈ U, 3 * d := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun u hu => PU_ge h hB hAB (hU u hu)
  have hqw : 3 * d * #W ≤ ∑ w ∈ W, #(QW c B side w) + ∑ w ∈ W, bdeg c A side w := by
    rw [← Finset.sum_add_distrib]
    calc 3 * d * #W = ∑ _w ∈ W, 3 * d := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun w hw => QW_ge h hB hAB (hW w hw)
  have hWs : (∑ w ∈ W, #(QW c B side w)) * (∑ u ∈ U, #(PU c B side u))
      ≤ ∑ u ∈ U, ∑ w ∈ W, #(wk c B side u w) + #(ZA c B side) * (#U * #W) := by
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    calc ∑ u ∈ U, ∑ w ∈ W, #(QW c B side w) * #(PU c B side u)
        ≤ ∑ u ∈ U, ∑ w ∈ W, (#(wk c B side u w) + #(ZA c B side)) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ => wk_ge u w
      _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
          ring
  exact final_arith d #U #W _ _ _ _ _ _ _ _ S3 hd hU1 hU2 hW1 hW2
    (bdeg_sum_le U W hU hW) (ZA_le h hAB) htot hpu hqw hWs hS3a hS3b hfin

end Erdos811.L5
