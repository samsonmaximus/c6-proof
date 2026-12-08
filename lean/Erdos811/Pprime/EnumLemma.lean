/-
Lemma 8.1 (paper `rainbow_c6.tex`, `lem:enum`), in the form used by the proof of P′: from the run
`enumCheck_ok` of the enumeration to a statement about every support.

`enum_classify`: a set of cells that lies in one of the 20 masks and satisfies (M) and (H) (as the support
of the table of two balanced words does, `validB_suppB`)
* with one or two common splits is mapped by some `(π, e) ∈ Γ` onto the cells of one of the 171
  representatives of `reps`, whose flag `two` says whether it has two;
* with three or more has one of the shapes of `shapeB`.
-/
import Mathlib
import Erdos811.Pprime.Basic
import Erdos811.Pprime.EnumCheck

namespace Erdos811.Pp

/-- The row `r` as a 6-bit number. -/
def rowCode (r : Fin 6 → Bool) : Nat :=
  (if r 0 then 1 else 0) + (if r 1 then 2 else 0) + (if r 2 then 4 else 0) + (if r 3 then 8 else 0) +
    (if r 4 then 16 else 0) + (if r 5 then 32 else 0)

theorem rowCode_testBit : ∀ r : Fin 6 → Bool, ∀ b : Fin 6, (rowCode r).testBit b.val = r b := by
  decide

theorem rowCode_lt : ∀ r : Fin 6 → Bool, rowCode r < 64 := by decide

theorem mem_piList {α : Type} : ∀ (n : Nat) (opts : Fin n → List α) (f : Fin n → α),
    (∀ i, f i ∈ opts i) → f ∈ piList n opts
  | 0, _, f, _ => by
    simp only [piList, List.mem_singleton]
    funext i
    exact absurd i.isLt (Nat.not_lt_zero _)
  | n + 1, opts, f, h => by
    simp only [piList, List.mem_flatMap, List.mem_map]
    refine ⟨f 0, h 0, fun i => f i.succ, mem_piList n _ _ fun i => h i.succ, ?_⟩
    funext i
    unfold consF
    by_cases hi : i.val = 0
    · simp only [hi, dite_true]
      exact congrArg f (Fin.ext hi.symm)
    · simp only [hi, dite_false]
      exact congrArg f (Fin.ext (by simp; omega))

theorem suppOfRows_rowCode (S : Supp) : suppOfRows (fun a => rowCode (S a)) = S := by
  funext a b
  exact rowCode_testBit (S a) b

theorem rowCode_mem_rowOpts {S : Supp} {m : Nat} (hm : inMaskAll m S = true) (a : Fin 6) :
    rowCode (S a) ∈ rowOpts m a := by
  simp only [rowOpts, List.mem_filter, List.mem_range, rowCode_lt, true_and, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
  intro b _
  rw [rowCode_testBit]
  simp only [inMaskAll, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true] at hm
  exact hm (a, b) (mem_allCells _)

theorem injective_of_injB {π : Fin 6 → Fin 6} (h : injB π = true) : Function.Injective π := by
  intro a b hab
  simp only [injB, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h a (mem_allCols a) b (mem_allCols b) with h | h
  · exact absurd hab h
  · exact h

theorem eq_of_suppEq {S T : Supp} (h : suppEq S T = true) : S = T := by
  funext a b
  simp only [suppEq, List.all_eq_true, beq_iff_eq] at h
  exact h (a, b) (mem_allCells _)

/-- What `classifyOK` says. -/
theorem classify_of_ok {tab : Std.HashMap Nat (Nat × List Nat × Bool)} {S : Supp}
    (h : classifyOK tab S = true) :
    (csB S = 1 ∨ csB S = 2 → ∃ cd ∈ reps, ∃ π : Fin 6 → Fin 6, Function.Injective π ∧
      ∃ e : Bool, img π e S = repSupp cd ∧ cd.two = decide (csB S = 2)) ∧
    (3 ≤ csB S → shapeB S = true) := by
  unfold classifyOK at h
  dsimp only at h
  by_cases h12 : csB S = 1 ∨ csB S = 2
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h12)] at h
    refine ⟨fun _ => ?_, fun h3 => by omega⟩
    split at h
    · rename_i i l e _
      split at h
      · rename_i cd hcd
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact ⟨cd, List.mem_of_getElem? hcd, permOf l, injective_of_injB h.1.1, e,
          eq_of_suppEq h.1.2, h.2⟩
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h12)] at h
    refine ⟨fun h' => absurd h' h12, fun h3 => ?_⟩
    rwa [ite_eq_left_of_eq_true _ _ (eq_true h3)] at h

/-- **Lemma 8.1**, in the form used (paper `lem:enum`). -/
theorem enum_classify (S : Supp) (hm : ∃ m < 20, inMaskAll m S = true) (hv : validB S = true) :
    (csB S = 1 ∨ csB S = 2 → ∃ cd ∈ reps, ∃ π : Fin 6 → Fin 6, Function.Injective π ∧
      ∃ e : Bool, img π e S = repSupp cd ∧ cd.two = decide (csB S = 2)) ∧
    (3 ≤ csB S → shapeB S = true) := by
  obtain ⟨m, hm20, hmS⟩ := hm
  have h := enumCheck_ok
  simp only [enumCheck, List.all_eq_true, List.mem_range] at h
  have h1 := h m hm20 (fun a => rowCode (S a))
    (mem_piList 6 _ _ fun a => rowCode_mem_rowOpts hmS a)
  rw [suppOfRows_rowCode, hv] at h1
  simp only [Bool.not_true, Bool.false_or] at h1
  exact classify_of_ok h1

end Erdos811.Pp
