/-
Theorem L5 (`prover/proofs/L5_v3.md`): the abstract setting.

The whole proof is carried out for a *total* symmetric colour function `c : V → V → Fin 6`
(values on the diagonal are never used: every count carries `w ≠ v` or a side condition that
forces it).  `Erdos811/L5/Main.lean` passes from a `Colouring` to such a function.

A vertex split is a function `side : V → Bool`; `X = {side = true}`, `Y = {side = false}`.
The colour split is `A` (colours that belong inside the sides) and its complement `B`.
-/
import Mathlib

open Finset

namespace Erdos811.L5

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `c` is symmetric, and every vertex has exactly `d` neighbours in each colour. -/
structure SymBal (c : V → V → Fin 6) (d : ℕ) : Prop where
  symm : ∀ u v, c u v = c v u
  deg : ∀ (v : V) (k : Fin 6), #{w | w ≠ v ∧ c v w = k} = d

/-- The ordered pair `(u, v)` is *bad* for the split `(side; A)`: an `A`-colour across, or a
non-`A`-colour inside a side.  (Only used for `u ≠ v`.) -/
def Bad (c : V → V → Fin 6) (A : Finset (Fin 6)) (side : V → Bool) (u v : V) : Prop :=
  c u v ∈ A ↔ side u ≠ side v

instance (c : V → V → Fin 6) (A : Finset (Fin 6)) (side : V → Bool) (u v : V) :
    Decidable (Bad c A side u v) := by
  unfold Bad; infer_instance

/-- `β(v)`: the number of bad edges at `v`. -/
def bdeg (c : V → V → Fin 6) (A : Finset (Fin 6)) (side : V → Bool) (v : V) : ℕ :=
  #{w | w ≠ v ∧ Bad c A side v w}

/-- `Σ_v β(v)`, which is twice the number of bad edges. -/
def btot (c : V → V → Fin 6) (A : Finset (Fin 6)) (side : V → Bool) : ℕ :=
  ∑ v, bdeg c A side v

variable {c : V → V → Fin 6} {d : ℕ}

theorem SymBal.deg' (h : SymBal c d) (v : V) (k : Fin 6) : #{w | w ≠ v ∧ c w v = k} = d :=
  (congrArg _ (Finset.filter_congr fun w _ => by rw [h.symm w v])).trans (h.deg v k)

/-- A vertex has exactly `|S| · d` neighbours with colour in `S`. -/
theorem SymBal.degS (h : SymBal c d) (v : V) (S : Finset (Fin 6)) :
    #{w | w ≠ v ∧ c v w ∈ S} = #S * d := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun w => c v w) (t := S)
    (fun w hw => (Finset.mem_filter.mp hw).2.2)]
  rw [Finset.sum_congr rfl (g := fun _ => d)]
  · simp
  · intro k hk
    rw [Finset.filter_filter, ← h.deg v k]
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3 ▸ hk⟩, h3⟩

theorem SymBal.degS' (h : SymBal c d) (v : V) (S : Finset (Fin 6)) :
    #{w | w ≠ v ∧ c w v ∈ S} = #S * d :=
  (congrArg _ (Finset.filter_congr fun w _ => by rw [h.symm w v])).trans (h.degS v S)

theorem Bad.symm' (h : SymBal c d) {A : Finset (Fin 6)} {side : V → Bool} {u v : V} :
    Bad c A side u v ↔ Bad c A side v u := by
  unfold Bad
  rw [h.symm u v, ne_comm]

omit [Fintype V] [DecidableEq V] in
theorem ne_of_side {side : V → Bool} {a b : V} (ha : side a = false) (hb : side b = true) :
    a ≠ b := by
  rintro rfl
  rw [ha] at hb
  exact Bool.false_ne_true hb

/-! ### Counting helpers -/

/-- A set of pairs whose second coordinates lie in `P` and whose fibres over each `b ∈ P` lie in a
set of at most `k` elements has at most `|P| · k` elements. -/
theorem card_le_of_snd {α β : Type*} [DecidableEq α] [DecidableEq β] (S : Finset (α × β))
    (P : Finset β) (k : ℕ) (hP : ∀ t ∈ S, t.2 ∈ P)
    (hk : ∀ b ∈ P, ∃ Q : Finset α, #Q ≤ k ∧ ∀ t ∈ S, t.2 = b → t.1 ∈ Q) : #S ≤ #P * k := by
  rw [Finset.card_eq_sum_card_fiberwise hP]
  have : ∀ b ∈ P, #{t ∈ S | t.2 = b} ≤ k := by
    intro b hb
    obtain ⟨Q, hQ, hmem⟩ := hk b hb
    refine le_trans (Finset.card_le_card_of_injOn Prod.fst ?_ ?_) hQ
    · intro t ht
      rw [Finset.mem_coe, Finset.mem_filter] at ht
      exact hmem t ht.1 ht.2
    · intro t ht t' ht' hEq
      rw [Finset.mem_coe, Finset.mem_filter] at ht ht'
      exact Prod.ext hEq (ht.2.trans ht'.2.symm)
  calc ∑ b ∈ P, #{t ∈ S | t.2 = b} ≤ ∑ _b ∈ P, k := Finset.sum_le_sum this
    _ = #P * k := by simp

/-- The same with the roles of the coordinates exchanged. -/
theorem card_le_of_fst {α β : Type*} [DecidableEq α] [DecidableEq β] (S : Finset (α × β))
    (P : Finset α) (k : ℕ) (hP : ∀ t ∈ S, t.1 ∈ P)
    (hk : ∀ a ∈ P, ∃ Q : Finset β, #Q ≤ k ∧ ∀ t ∈ S, t.1 = a → t.2 ∈ Q) : #S ≤ #P * k := by
  rw [Finset.card_eq_sum_card_fiberwise hP]
  have : ∀ a ∈ P, #{t ∈ S | t.1 = a} ≤ k := by
    intro a ha
    obtain ⟨Q, hQ, hmem⟩ := hk a ha
    refine le_trans (Finset.card_le_card_of_injOn Prod.snd ?_ ?_) hQ
    · intro t ht
      rw [Finset.mem_coe, Finset.mem_filter] at ht
      exact hmem t ht.1 ht.2
    · intro t ht t' ht' hEq
      rw [Finset.mem_coe, Finset.mem_filter] at ht ht'
      exact Prod.ext (ht.2.trans ht'.2.symm) hEq
  calc ∑ a ∈ P, #{t ∈ S | t.1 = a} ≤ ∑ _a ∈ P, k := Finset.sum_le_sum this
    _ = #P * k := by simp

/-- A set of pairs that injects into `Q` by its first coordinate, the second being constant. -/
theorem card_le_of_snd_eq {α β : Type*} [DecidableEq α] [DecidableEq β] (S : Finset (α × β))
    (Q : Finset α) (b : β) (h1 : ∀ t ∈ S, t.1 ∈ Q) (h2 : ∀ t ∈ S, t.2 = b) : #S ≤ #Q := by
  refine Finset.card_le_card_of_injOn Prod.fst (fun t ht => h1 t ht) ?_
  intro t ht t' ht' hEq
  exact Prod.ext hEq ((h2 t ht).trans (h2 t' ht').symm)

theorem card_le_of_fst_eq {α β : Type*} [DecidableEq α] [DecidableEq β] (S : Finset (α × β))
    (Q : Finset β) (a : α) (h1 : ∀ t ∈ S, t.2 ∈ Q) (h2 : ∀ t ∈ S, t.1 = a) : #S ≤ #Q := by
  refine Finset.card_le_card_of_injOn Prod.snd (fun t ht => h1 t ht) ?_
  intro t ht t' ht' hEq
  exact Prod.ext ((h2 t ht).trans (h2 t' ht').symm) hEq

end Erdos811.L5
