/-
TOP_v2 B.1, **Lemma B.1** (degenerate closed walks): for every 6-colouring `χ` of `K_N` and every
bijection `a`, `t_a(χ) ≤ 3/N + r(χ)/N⁶`.

Not used by `Erdos811/Top/Main.lean`; it is an input of the proof of Theorem LIM ((B3) of the
limit).  The proof follows the source:
(1) a counted tuple has `i_t ≠ i_{t+2}` (`walks_ne_add_two`);
(2) hence it is injective or has `i_s = i_{s+3}` for some `s ∈ {0,1,2}` (`antipodal_of_not_injective`);
(3) at most `N⁵` tuples have `i_s = i_{s+3}` (`card_antipodal_le`);
(4) for a fixed `a`, an injective counted tuple is determined by its cycle
    (`cycleEdges_injective_of_cycleColour`), so there are at most `r(χ)` of them.
No balance is used, and `a` only needs to be injective.
-/
import Erdos811.Top.Defs

open Finset

namespace Erdos811

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- The colour of an edge depends on the edge only. -/
theorem get_eq_of_sym2_eq (χ : Colouring V) {x y x' y' : V} (h : x ≠ y) (h' : x' ≠ y')
    (e : s(x, y) = s(x', y')) : χ.get x y h = χ.get x' y' h' := by
  rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact EdgeLabeling.get_comm _ _ _

/-! ### Step (4): a rainbow tuple with a given colour pattern is determined by its cycle -/

omit [Fintype V] in
/-- TOP_v2 B.1 (4): "for a fixed bijection `a` the tuple is determined by this cycle: `i_t` is the
common vertex of the edge of colour `a_{t−1}` and the edge of colour `a_t`". -/
theorem cycleEdges_injective_of_cycleColour {χ : Colouring V} {f g : Fin 6 ↪ V}
    (hf : Function.Injective (cycleColour χ f)) (hfg : cycleColour χ f = cycleColour χ g)
    (he : cycleEdges f = cycleEdges g) : f = g := by
  have hedge : ∀ t, s(f t, f (t + 1)) = s(g t, g (t + 1)) := by
    intro t
    have hmem : s(f t, f (t + 1)) ∈ cycleEdges g := by
      rw [← he]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ t)
    obtain ⟨u, -, hu⟩ := Finset.mem_image.mp hmem
    have hcol : cycleColour χ g u = cycleColour χ f t := get_eq_of_sym2_eq χ _ _ hu
    have hut : u = t := hf ((congrFun hfg u).trans hcol)
    subst hut
    exact hu.symm
  ext t
  have h1 := hedge t
  have h2 := hedge (t - 1)
  rw [sub_add_cancel] at h2
  rw [Sym2.eq_iff] at h1 h2
  rcases h1 with ⟨h, -⟩ | ⟨h1a, -⟩
  · exact h
  · rcases h2 with ⟨-, h⟩ | ⟨-, h2b⟩
    · exact h
    · have h3 : g (t + 1) = g (t - 1) := h1a.symm.trans h2b
      have h4 : t + 1 = t - 1 := g.injective h3
      exact absurd h4 ((by decide : ∀ t : Fin 6, t + 1 ≠ t - 1) t)

/-! ### Steps (1) and (2) -/

omit [Fintype V] [DecidableEq V] in
/-- TOP_v2 B.1 (1): `i_t ≠ i_{t+2}`: "otherwise the steps `(i_t, i_{t+1})` and
`(i_{t+1}, i_{t+2}) = (i_{t+1}, i_t)` are the same edge, so `a_t = a_{t+1}`". -/
theorem walk_ne_add_two {χ : Colouring V} {a : Fin 6 → Fin 6} (ha : Function.Injective a)
    {i : Fin 6 → V} (hi : ∀ t, ∃ h : i t ≠ i (t + 1), χ.get (i t) (i (t + 1)) h = a t)
    (t : Fin 6) : i t ≠ i (t + 2) := by
  intro h
  obtain ⟨h1, hc1⟩ := hi t
  obtain ⟨h2, hc2⟩ := hi (t + 1)
  have e : t + 1 + 1 = t + 2 := (by decide : ∀ t : Fin 6, t + 1 + 1 = t + 2) t
  have hs : s(i (t + 1), i (t + 1 + 1)) = s(i t, i (t + 1)) := by
    rw [e, ← h]
    exact Sym2.eq_swap
  have hcol := get_eq_of_sym2_eq χ h2 h1 hs
  rw [hc1, hc2] at hcol
  exact fin6_ne_succ t (ha hcol).symm

omit [Fintype V] [DecidableEq V] in
/-- TOP_v2 B.1 (2): "two positions that carry the same vertex are at cyclic distance 3: the tuple
has `i_s = i_{s+3}` for some `s ∈ {0,1,2}`, or its six vertices are pairwise distinct". -/
theorem antipodal_of_not_injective {i : Fin 6 → V} (h1 : ∀ t, i t ≠ i (t + 1))
    (h2 : ∀ t, i t ≠ i (t + 2)) (hni : ¬ Function.Injective i) :
    i 0 = i 3 ∨ i 1 = i 4 ∨ i 2 = i 5 := by
  have hk : ∀ k t : Fin 6, k ≠ 0 → i t = i (t + k) → i 0 = i 3 ∨ i 1 = i 4 ∨ i 2 = i 5 := by
    intro k t hk h
    fin_cases k
    · exact absurd rfl hk
    · exact absurd h (h1 t)
    · exact absurd h (h2 t)
    · fin_cases t
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr h.symm)
    · have e : t + 4 + 2 = t := (by decide : ∀ t : Fin 6, t + 4 + 2 = t) t
      have h3 := h2 (t + 4)
      rw [e] at h3
      exact absurd h.symm h3
    · have e : t + 5 + 1 = t := (by decide : ∀ t : Fin 6, t + 5 + 1 = t) t
      have h3 := h1 (t + 5)
      rw [e] at h3
      exact absurd h.symm h3
  simp only [Function.Injective, not_forall] at hni
  obtain ⟨t, t', heq, hne⟩ := hni
  exact hk (t' - t) t (sub_ne_zero.mpr (Ne.symm hne)) (by rw [add_sub_cancel]; exact heq)

/-! ### Step (3) -/

/-- The tuples `(i_t)_{t∈Z_6} ∈ V^6` with `i_s = i_{s+3}`. -/
def antipodal (V : Type*) [Fintype V] [DecidableEq V] (s : Fin 6) : Finset (Fin 6 → V) :=
  Finset.univ.filter fun i => i s = i (s + 3)

/-- TOP_v2 B.1 (3): "there are at most `N⁵` tuples with `i_s = i_{s+3}`". -/
theorem card_antipodal_le (s : Fin 6) : #(antipodal V s) ≤ Fintype.card V ^ 5 := by
  have hs : s + 3 ≠ s := by revert s; decide
  have h1 : #(antipodal V s) ≤ #(Finset.univ : Finset ({t : Fin 6 // t ≠ s} → V)) := by
    unfold antipodal
    refine Finset.card_le_card_of_injOn (fun i t => i t.1) (fun _ _ => Finset.mem_univ _) ?_
    intro i hi j hj hij
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
    funext t
    by_cases ht : t = s
    · subst ht
      rw [hi, hj]
      exact congrFun hij ⟨t + 3, hs⟩
    · exact congrFun hij ⟨t, ht⟩
  refine h1.trans_eq ?_
  rw [Finset.card_univ, Fintype.card_fun]
  congr 1
  simp [Fintype.card_subtype_compl]

/-! ### Lemma B.1 -/

/-- **Lemma B.1** (TOP_v2 B.1), as a count: the number of closed 6-walks with an injective colour
pattern `a` is at most `3 N⁵ + r(χ)`. -/
theorem card_walks_le (χ : Colouring V) {a : Fin 6 → Fin 6} (ha : Function.Injective a) :
    #(walks χ a) ≤ 3 * Fintype.card V ^ 5 + rainbowCount χ := by
  classical
  -- the injective counted tuples
  have hJ : #((walks χ a).filter Function.Injective) ≤ rainbowCount χ := by
    have h1 : #((walks χ a).filter Function.Injective) ≤
        #(Finset.univ.filter fun f : Fin 6 ↪ V => cycleColour χ f = a) := by
      refine Finset.card_le_card_of_surjOn (fun f : Fin 6 ↪ V => (f : Fin 6 → V)) ?_
      intro i hi
      obtain ⟨hw, hinj⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hi)
      refine ⟨⟨i, hinj⟩, ?_, rfl⟩
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      funext t
      obtain ⟨h, hc⟩ := (mem_walks χ a i).mp hw t
      exact hc
    have h2 : #((Finset.univ.filter fun f : Fin 6 ↪ V => cycleColour χ f = a).image cycleEdges) =
        #(Finset.univ.filter fun f : Fin 6 ↪ V => cycleColour χ f = a) := by
      refine Finset.card_image_of_injOn ?_
      intro f hf g hg he
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf hg
      exact cycleEdges_injective_of_cycleColour (by rw [hf]; exact ha) (hf.trans hg.symm) he
    have h3 : (Finset.univ.filter fun f : Fin 6 ↪ V => cycleColour χ f = a).image cycleEdges ⊆
        (rainbowEmb χ).image cycleEdges := by
      refine Finset.image_subset_image fun f hf => ?_
      rw [mem_rainbowEmb, (Finset.mem_filter.mp hf).2]
      exact ha
    exact h1.trans (h2.symm.trans_le (Finset.card_le_card h3))
  -- every counted tuple is injective or antipodal
  have hsub : walks χ a ⊆
      ((antipodal V 0 ∪ antipodal V 1) ∪ antipodal V 2) ∪
        (walks χ a).filter Function.Injective := by
    intro i hi
    by_cases hinj : Function.Injective i
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, hinj⟩)
    · have hw := (mem_walks χ a i).mp hi
      refine Finset.mem_union_left _ ?_
      simp only [antipodal, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases antipodal_of_not_injective (fun t => (hw t).1) (walk_ne_add_two ha hw) hinj with
        h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  have h0 := Finset.card_le_card hsub
  have h1 := Finset.card_union_le ((antipodal V 0 ∪ antipodal V 1) ∪ antipodal V 2)
    ((walks χ a).filter Function.Injective)
  have h2 := Finset.card_union_le (antipodal V 0 ∪ antipodal V 1) (antipodal V 2)
  have h3 := Finset.card_union_le (antipodal V 0) (antipodal V 1)
  have d0 := card_antipodal_le (V := V) 0
  have d1 := card_antipodal_le (V := V) 1
  have d2 := card_antipodal_le (V := V) 2
  generalize Fintype.card V ^ 5 = M at *
  omega

/-- **Lemma B.1** (TOP_v2 B.1): for every 6-colouring `χ` of `K_N` and every bijection `a`
(here: every injective `a : Fin 6 → Fin 6`): `t_a(χ) ≤ 3/N + r(χ)/N⁶`. -/
theorem tdens_le (χ : Colouring V) {a : Fin 6 → Fin 6} (ha : Function.Injective a) :
    tdens χ a ≤ 3 / (Fintype.card V : ℝ) + (rainbowCount χ : ℝ) / (Fintype.card V : ℝ) ^ 6 := by
  have h : (#(walks χ a) : ℝ) ≤ 3 * (Fintype.card V : ℝ) ^ 5 + (rainbowCount χ : ℝ) := by
    exact_mod_cast card_walks_le χ ha
  unfold tdens
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · simp [h0]
  · have hN : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hpos
    have e : 3 / (Fintype.card V : ℝ) = 3 * (Fintype.card V : ℝ) ^ 5 / (Fintype.card V : ℝ) ^ 6 := by
      field_simp
    rw [e, ← add_div]
    exact div_le_div_of_nonneg_right h (by positivity)

end Erdos811
