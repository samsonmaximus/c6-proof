/-
Theorem L5, Lemma 5.2 and Steps 1–5 of `prover/proofs/L5_v3.md`: a split that minimises the number
of bad edges, the typical vertex `y`, the bad edge `yx`, and the sets `U`, `W`.

Lemma 5.2 is used in the following form.  Take a split with the minimum number of bad edges
(instead of the source's local search; the minimum is in particular stable under moving one
vertex).  Moving `v` to the other side exchanges the bad and the good edges at `v`, so stability
is `β(v) ≤ 6d − β(v)`, i.e. `β(v) ≤ 3d` (`stable_of_min`).  The source's inequality (5.2),
`e_A(v, S(v)) ≥ (|S(v)| − 1)/2`, is equivalent to this by balance; Step 5 uses it through
`two_mul_eA_ge`.
-/
import Erdos811.L5.Basic

open Finset

namespace Erdos811.L5

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {c : V → V → Fin 6} {d : ℕ} {A : Finset (Fin 6)} {side : V → Bool}

/-! ### Exchanging the two sides -/

omit [Fintype V] [DecidableEq V] in
theorem bad_swap (u v : V) : Bad c A (fun v => !side v) u v ↔ Bad c A side u v := by
  show (c u v ∈ A ↔ (!side u) ≠ (!side v)) ↔ (c u v ∈ A ↔ side u ≠ side v)
  cases side u <;> cases side v <;> simp

theorem bdeg_swap (v : V) : bdeg c A (fun v => !side v) v = bdeg c A side v := by
  unfold bdeg
  exact congrArg _ (Finset.filter_congr fun w _ => by rw [bad_swap])

theorem btot_swap : btot c A (fun v => !side v) = btot c A side :=
  Finset.sum_congr rfl fun v _ => bdeg_swap v

/-! ### Lemma 5.2: moving one vertex -/

/-- Every vertex has `6d` potential neighbours: `β(v) + (number of good edges at v) = 6d`. -/
theorem bdeg_add_good (hn : Fintype.card V = 6 * d + 1) (side : V → Bool) (v : V) :
    bdeg c A side v + #{w | w ≠ v ∧ ¬ Bad c A side v w} = 6 * d := by
  have h1 : #{w : V | w ≠ v} = 6 * d := by
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hn]
    simp
  have h2 := Finset.card_filter_add_card_filter_not (s := ({w : V | w ≠ v} : Finset V))
    (fun w => Bad c A side v w)
  rw [Finset.filter_filter, Finset.filter_filter, h1] at h2
  exact h2

omit [Fintype V] in
/-- Moving `v`: the status of a pair that avoids `v` does not change. -/
theorem bad_update_of_ne (side : V → Bool) {v u w : V} (hu : u ≠ v) (hw : w ≠ v) :
    Bad c A (Function.update side v (!side v)) u w ↔ Bad c A side u w := by
  unfold Bad
  rw [Function.update_of_ne hu, Function.update_of_ne hw]

omit [Fintype V] in
/-- Moving `v`: the status of every pair at `v` changes. -/
theorem bad_update_left (side : V → Bool) {v w : V} (hw : w ≠ v) :
    Bad c A (Function.update side v (!side v)) v w ↔ ¬ Bad c A side v w := by
  unfold Bad
  rw [Function.update_self, Function.update_of_ne hw]
  cases side v <;> cases side w <;> simp

omit [Fintype V] in
theorem bad_update_right (side : V → Bool) {v u : V} (hu : u ≠ v) :
    Bad c A (Function.update side v (!side v)) u v ↔ ¬ Bad c A side u v := by
  unfold Bad
  rw [Function.update_self, Function.update_of_ne hu]
  cases side v <;> cases side u <;> simp

/-- Moving `v`: at `v` the bad and the good edges are exchanged. -/
theorem bdeg_update_self (hn : Fintype.card V = 6 * d + 1) (side : V → Bool) (v : V) :
    bdeg c A (Function.update side v (!side v)) v + bdeg c A side v = 6 * d := by
  rw [← bdeg_add_good (c := c) (A := A) hn side v, add_comm]
  congr 1
  unfold bdeg
  refine congrArg _ (Finset.filter_congr fun w _ => ?_)
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, (bad_update_left side h1).mp h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, (bad_update_left side h1).mpr h2⟩

/-- Moving `v`: at `u ≠ v` only the status of the edge `uv` changes. -/
theorem bdeg_update_of_ne (side : V → Bool) {v u : V} (huv : u ≠ v) :
    bdeg c A (Function.update side v (!side v)) u + 2 * (if Bad c A side u v then 1 else 0)
      = bdeg c A side u + 1 := by
  have e1 : bdeg c A side u = (if v ≠ u ∧ Bad c A side u v then 1 else 0)
      + ∑ w ∈ Finset.univ.erase v, (if w ≠ u ∧ Bad c A side u w then 1 else 0) := by
    unfold bdeg
    rw [Finset.card_filter]
    exact (Finset.add_sum_erase _ (fun w => if w ≠ u ∧ Bad c A side u w then 1 else 0)
      (Finset.mem_univ v)).symm
  have e2 : bdeg c A (Function.update side v (!side v)) u
      = (if v ≠ u ∧ Bad c A (Function.update side v (!side v)) u v then 1 else 0)
        + ∑ w ∈ Finset.univ.erase v,
          (if w ≠ u ∧ Bad c A (Function.update side v (!side v)) u w then 1 else 0) := by
    unfold bdeg
    rw [Finset.card_filter]
    exact (Finset.add_sum_erase _
      (fun w => if w ≠ u ∧ Bad c A (Function.update side v (!side v)) u w then 1 else 0)
      (Finset.mem_univ v)).symm
  have e3 : ∑ w ∈ Finset.univ.erase v,
        (if w ≠ u ∧ Bad c A (Function.update side v (!side v)) u w then 1 else 0)
      = ∑ w ∈ Finset.univ.erase v, (if w ≠ u ∧ Bad c A side u w then 1 else 0) := by
    refine Finset.sum_congr rfl fun w hw => ?_
    simp only [bad_update_of_ne side huv (Finset.ne_of_mem_erase hw)]
  rw [e1, e2, e3]
  simp only [bad_update_right side huv]
  by_cases hb : Bad c A side u v
  · simp only [hb, huv.symm, ne_eq, not_false_eq_true, and_self, ite_true, not_true_eq_false,
      and_false, ite_false]
    omega
  · simp only [hb, huv.symm, ne_eq, not_false_eq_true, and_self, ite_true, and_false, ite_false]
    omega

/-- Moving `v` to the other side changes the number of bad ordered pairs by `12d − 4β(v)`. -/
theorem btot_toggle (h : SymBal c d) (hn : Fintype.card V = 6 * d + 1) (side : V → Bool) (v : V) :
    btot c A (Function.update side v (!side v)) + 4 * bdeg c A side v
      = btot c A side + 12 * d := by
  have hv := bdeg_update_self (c := c) (A := A) hn side v
  have hsum := Finset.sum_congr (s₁ := Finset.univ.erase v) rfl
    (fun u hu => bdeg_update_of_ne (c := c) (A := A) side (Finset.ne_of_mem_erase hu))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hn, smul_eq_mul] at hsum
  have hbv : ∑ u ∈ Finset.univ.erase v, (if Bad c A side u v then 1 else 0)
      = bdeg c A side v := by
    rw [← Finset.card_filter]
    unfold bdeg
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    rw [Bad.symm' h]
  rw [hbv] at hsum
  have h1 : btot c A (Function.update side v (!side v))
      = bdeg c A (Function.update side v (!side v)) v
        + ∑ u ∈ Finset.univ.erase v, bdeg c A (Function.update side v (!side v)) u :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ v)).symm
  have h2 : btot c A side = bdeg c A side v + ∑ u ∈ Finset.univ.erase v, bdeg c A side u :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ v)).symm
  simp only [Nat.add_sub_cancel, mul_one] at hsum
  omega

/-- **Lemma 5.2.**  A split with the minimum number of bad edges has `β(v) ≤ 3d` everywhere. -/
theorem stable_of_min (h : SymBal c d) (hn : Fintype.card V = 6 * d + 1) (side : V → Bool)
    (hmin : ∀ side' : V → Bool, btot c A side ≤ btot c A side') (v : V) :
    bdeg c A side v ≤ 3 * d := by
  have h1 := btot_toggle (A := A) h hn side v
  have h2 := hmin (Function.update side v (!side v))
  omega

/-- **Step 1.**  From any split: a split with no more bad edges, `β(v) ≤ 3d` for all `v`, and
`|X| ≥ 3d + 1`. -/
theorem exists_stable (h : SymBal c d) (hn : Fintype.card V = 6 * d + 1) (A : Finset (Fin 6))
    (side₀ : V → Bool) :
    ∃ side : V → Bool, btot c A side ≤ btot c A side₀ ∧ (∀ v, bdeg c A side v ≤ 3 * d) ∧
      3 * d + 1 ≤ #{v | side v = true} := by
  obtain ⟨side, -, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (V → Bool))
    (btot c A) ⟨side₀, Finset.mem_univ _⟩
  have hmin' : ∀ side' : V → Bool, btot c A side ≤ btot c A side' :=
    fun side' => hmin side' (Finset.mem_univ _)
  have hstab := stable_of_min h hn side hmin'
  by_cases hX : 3 * d + 1 ≤ #{v | side v = true}
  · exact ⟨side, hmin' side₀, hstab, hX⟩
  · refine ⟨fun v => !side v, ?_, ?_, ?_⟩
    · rw [btot_swap]; exact hmin' side₀
    · intro v; rw [bdeg_swap]; exact hstab v
    · have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
        (fun v => side v = true)
      rw [Finset.card_univ, hn] at h1
      have h2 : #{v | (!side v) = true} = #{v | ¬ side v = true} :=
        congrArg _ (Finset.filter_congr fun v _ => by simp)
      rw [h2]
      omega

/-! ### Steps 2–5 -/

/-- Step 2: a vertex of `X` has at least `|X| − 1 − 3d` bad edges. -/
theorem bdeg_X_ge (h : SymBal c d) (hA : #A = 3) {x : V} (hx : side x = true) :
    #{v | side v = true} ≤ bdeg c A side x + 3 * d + 1 := by
  have hP : #{v : V | v ≠ x ∧ c x v ∈ A} = 3 * d := by rw [h.degS, hA]
  have hsub : (Finset.univ.filter fun v => side v = true) ⊆
      insert x ((Finset.univ.filter fun v => v ≠ x ∧ Bad c A side x v)
        ∪ (Finset.univ.filter fun v => v ≠ x ∧ c x v ∈ A)) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hvx : v = x
    · exact Or.inl hvx
    · by_cases hc : c x v ∈ A
      · exact Or.inr (Or.inr ⟨hvx, hc⟩)
      · refine Or.inr (Or.inl ⟨hvx, ?_⟩)
        unfold Bad
        rw [hx, hv]
        simpa using hc
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_insert_le x
    ((Finset.univ.filter fun v => v ≠ x ∧ Bad c A side x v)
      ∪ (Finset.univ.filter fun v => v ≠ x ∧ c x v ∈ A))
  have h3 := Finset.card_union_le (Finset.univ.filter fun v => v ≠ x ∧ Bad c A side x v)
    (Finset.univ.filter fun v => v ≠ x ∧ c x v ∈ A)
  unfold bdeg
  omega

/-- **Steps 2 and 3.**  There is `y ∈ Y` with `β(y) ≤ d/2`. -/
theorem exists_typical_Y (h : SymBal c d) (hn : Fintype.card V = 6 * d + 1) (hd : 1000 ≤ d)
    (hA : #A = 3) (htot : 100000 * btot c A side ≤ 2 * (6 * d + 1) ^ 2)
    (hX : 3 * d + 1 ≤ #{v | side v = true}) :
    ∃ y, side y = false ∧ 2 * bdeg c A side y ≤ d := by
  by_contra hcon
  push Not at hcon
  have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
    (fun v => side v = true)
  rw [Finset.card_univ, hn] at hcard
  have hsplit : btot c A side = ∑ v with side v = true, bdeg c A side v
      + ∑ v with ¬ side v = true, bdeg c A side v :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
  set nX := #{v | side v = true} with hnX
  set nY := #{v | ¬ side v = true} with hnY
  -- Step 2
  have hSX : nX * (nX - 3 * d - 1) ≤ ∑ v with side v = true, bdeg c A side v := by
    calc nX * (nX - 3 * d - 1) = ∑ _v with side _v = true, (nX - 3 * d - 1) := by
          simp [hnX]
      _ ≤ _ := by
          refine Finset.sum_le_sum fun v hv => ?_
          have := bdeg_X_ge h hA (Finset.mem_filter.mp hv).2
          omega
  -- Step 3
  have hSY : nY * (d + 1) ≤ 2 * ∑ v with ¬ side v = true, bdeg c A side v := by
    rw [Finset.mul_sum]
    calc nY * (d + 1) = ∑ _v with ¬ side _v = true, (d + 1) := by simp [hnY]
      _ ≤ _ := by
          refine Finset.sum_le_sum fun v hv => ?_
          have := hcon v (by simpa using (Finset.mem_filter.mp hv).2)
          omega
  have e1 : 2 * (6 * d + 1) ^ 2 = 72 * (d * d) + 24 * d + 2 := by ring
  have hdd : 1000 * d ≤ d * d := Nat.mul_le_mul_right d hd
  rw [e1] at htot
  rcases Nat.lt_or_ge (2 * d) nY with hY | hY
  · have h1 : (2 * d + 1) * (d + 1) ≤ nY * (d + 1) := Nat.mul_le_mul_right _ hY
    have e2 : (2 * d + 1) * (d + 1) = 2 * (d * d) + 3 * d + 1 := by ring
    omega
  · have h1 : (4 * d + 1) * d ≤ nX * (nX - 3 * d - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have e2 : (4 * d + 1) * d = 4 * (d * d) + d := by ring
    omega

/-- **Step 4.**  Every `y ∈ Y` has an `A`-coloured edge into `X`. -/
theorem exists_A_edge (h : SymBal c d) (hn : Fintype.card V = 6 * d + 1) (hA : #A = 3)
    (hX : 3 * d + 1 ≤ #{v | side v = true}) {y : V} (hy : side y = false) :
    ∃ x, side x = true ∧ c y x ∈ A := by
  by_contra hcon
  push Not at hcon
  have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
    (fun v => side v = true)
  rw [Finset.card_univ, hn] at hcard
  have hP : #{v : V | v ≠ y ∧ c y v ∈ A} = 3 * d := by rw [h.degS, hA]
  have hsub : ({v | v ≠ y ∧ c y v ∈ A} : Finset V) ⊆ ({v | ¬ side v = true} : Finset V).erase y := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hv.1, fun hs => hcon v hs hv.2⟩
  have h1 := Finset.card_le_card hsub
  have hy' : y ∈ ({v | ¬ side v = true} : Finset V) := by simp [hy]
  rw [Finset.card_erase_of_mem hy', hP] at h1
  have h2 : 0 < #{v | ¬ side v = true} := Finset.card_pos.mpr ⟨y, hy'⟩
  omega

/-- (5.2) in the form used in Step 5: `2 e_A(x, X) ≥ 3d` for `x ∈ X`, when `|X| ≥ 3d + 1`. -/
theorem two_mul_eA_ge (h : SymBal c d) (hA : #A = 3) (hX : 3 * d + 1 ≤ #{v | side v = true})
    {x : V} (hx : side x = true) (hstab : bdeg c A side x ≤ 3 * d) :
    3 * d ≤ 2 * #{v | v ≠ x ∧ side v = true ∧ c x v ∈ A} := by
  have hP : #{v : V | v ≠ x ∧ c x v ∈ A} = 3 * d := by rw [h.degS, hA]
  have hb := Finset.card_filter_add_card_filter_not
    (s := ({w | w ≠ x ∧ Bad c A side x w} : Finset V)) (fun v => side v = true)
  have h1 : #{v : V | v ≠ x ∧ c x v ∈ A} ≤ #{v | v ≠ x ∧ side v = true ∧ c x v ∈ A}
      + #{v ∈ ({w | w ≠ x ∧ Bad c A side x w} : Finset V) | ¬ side v = true} := by
    refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hs : side v = true
    · exact Or.inl ⟨hv.1, hs, hv.2⟩
    · refine Or.inr ⟨⟨hv.1, ?_⟩, hs⟩
      have hs' : side v = false := by simpa using hs
      unfold Bad
      rw [hx, hs']
      simpa using hv.2
  have hx' : x ∈ ({v | side v = true} : Finset V) := by simp [hx]
  have h2 : #(({v | side v = true} : Finset V).erase x)
      ≤ #{v | v ≠ x ∧ side v = true ∧ c x v ∈ A}
        + #{v ∈ ({w | w ≠ x ∧ Bad c A side x w} : Finset V) | side v = true} := by
    refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro v hv
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hc : c x v ∈ A
    · exact Or.inl ⟨hv.1, hv.2, hc⟩
    · refine Or.inr ⟨⟨hv.1, ?_⟩, hv.2⟩
      unfold Bad
      rw [hx, hv.2]
      simpa using hc
  rw [Finset.card_erase_of_mem hx'] at h2
  unfold bdeg at hstab
  omega

/-- **Step 5**, the set `W`: for `x ∈ X` and `c₀ ∈ A`, the two other colours `a, a'` of `A` can be
named so that `|N_{a'}(x) ∩ X| ≥ d/4`. -/
theorem exists_W (h : SymBal c d) (hA : #A = 3) (hX : 3 * d + 1 ≤ #{v | side v = true})
    {x : V} (hx : side x = true) (hstab : bdeg c A side x ≤ 3 * d) {c₀ : Fin 6} (hc₀ : c₀ ∈ A) :
    ∃ a a' : Fin 6, a ∈ A ∧ a' ∈ A ∧ a ≠ a' ∧ a ≠ c₀ ∧ a' ≠ c₀ ∧
      d ≤ 4 * #{v | v ≠ x ∧ side v = true ∧ c x v = a'} := by
  have h1 := two_mul_eA_ge h hA hX hx hstab
  have hfib : #{v | v ≠ x ∧ side v = true ∧ c x v ∈ A}
      = ∑ k ∈ A, #{v | v ≠ x ∧ side v = true ∧ c x v = k} := by
    rw [Finset.card_eq_sum_card_fiberwise (s := {v | v ≠ x ∧ side v = true ∧ c x v ∈ A})
      (f := fun v => c x v) (t := A) (fun v hv => (Finset.mem_filter.mp hv).2.2.2)]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.filter_filter]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, h2, -⟩, h3⟩; exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2, h3 ▸ hk⟩, h3⟩
  have hc : #{v | v ≠ x ∧ side v = true ∧ c x v = c₀} ≤ d := by
    rw [← h.deg x c₀]
    refine Finset.card_le_card ?_
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact ⟨hv.1, hv.2.2⟩
  have h2 : #(A.erase c₀) = 2 := by rw [Finset.card_erase_of_mem hc₀, hA]
  obtain ⟨a1, a2, h12, hA'⟩ := Finset.card_eq_two.mp h2
  have ha1 : a1 ∈ A.erase c₀ := by rw [hA']; simp
  have ha2 : a2 ∈ A.erase c₀ := by rw [hA']; simp
  rw [Finset.mem_erase] at ha1 ha2
  rw [← Finset.add_sum_erase A _ hc₀, hA', Finset.sum_pair h12] at hfib
  by_cases hle : #{v | v ≠ x ∧ side v = true ∧ c x v = a1}
      ≤ #{v | v ≠ x ∧ side v = true ∧ c x v = a2}
  · exact ⟨a1, a2, ha1.2, ha2.2, h12, ha1.1, ha2.1, by omega⟩
  · exact ⟨a2, a1, ha2.2, ha1.2, h12.symm, ha2.1, ha1.1, by omega⟩

/-- **Step 5**, the set `U`: `|N_a(y) ∩ Y| ≥ d − β(y)` for `y ∈ Y`, `a ∈ A`. -/
theorem U_card_ge (h : SymBal c d) {y : V} (hy : side y = false) {a : Fin 6} (ha : a ∈ A) :
    d ≤ #{v | v ≠ y ∧ side v = false ∧ c y v = a} + bdeg c A side y := by
  rw [← h.deg y a]
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro v hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hs : side v = false
  · exact Or.inl ⟨hv.1, hs, hv.2⟩
  · refine Or.inr ⟨hv.1, ?_⟩
    have hs' : side v = true := by simpa using hs
    unfold Bad
    rw [hy, hs', hv.2]
    simpa using ha

end Erdos811.L5
