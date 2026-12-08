/-
A concrete member of the families (lane L-LEANFAM): `K₄` plus ten pendant edges is in `𝒜`, by the 2-core
reduction and the union bound (`e(G) = 16 > 15 = C(6, 2)`), although `K₄ ∉ 𝒜` (CW; not formalised here).
So `𝒜` is not closed under taking subgraphs.
-/
import Erdos811.General.UnionBound

open Finset SimpleGraph

namespace Erdos811Gen

/-- `K₄` on `{0, 1, 2, 3}`, the vertices `4, …, 13` isolated. -/
def k4Iso : SimpleGraph (Fin 14) := fromRel fun i j => i.val < 4 ∧ j.val < 4

/-- `K₄` on `{0, 1, 2, 3}` plus the ten pendant edges `0 j`, `4 ≤ j ≤ 13`. -/
def k4Pendants : SimpleGraph (Fin 14) := fromRel fun i j => (i.val < 4 ∧ j.val < 4) ∨ (i.val = 0 ∧ 4 ≤ j.val)

instance : DecidableRel k4Iso.Adj :=
  inferInstanceAs (DecidableRel (fromRel fun i j : Fin 14 => i.val < 4 ∧ j.val < 4).Adj)

instance : DecidableRel k4Pendants.Adj :=
  inferInstanceAs
    (DecidableRel (fromRel fun i j : Fin 14 => (i.val < 4 ∧ j.val < 4) ∨ (i.val = 0 ∧ 4 ≤ j.val)).Adj)

/-- `K₄` plus the pendant edges `0 j`, `4 ≤ j < k`. -/
def k4PendantsUpTo (k : ℕ) : SimpleGraph (Fin 14) :=
  fromRel fun i j => (i.val < 4 ∧ j.val < 4) ∨ (i.val = 0 ∧ 4 ≤ j.val ∧ j.val < k)

theorem k4PendantsUpTo_adj {k : ℕ} {i j : Fin 14} :
    (k4PendantsUpTo k).Adj i j ↔ i.val ≠ j.val ∧ ((i.val < 4 ∧ j.val < 4) ∨
      (i.val = 0 ∧ 4 ≤ j.val ∧ j.val < k) ∨ (j.val = 0 ∧ 4 ≤ i.val ∧ i.val < k)) := by
  simp only [k4PendantsUpTo, fromRel_adj, ne_eq, Fin.ext_iff]
  constructor
  · rintro ⟨h, h'⟩; exact ⟨h, by omega⟩
  · rintro ⟨h, h'⟩; exact ⟨h, by omega⟩

theorem peelsTo_k4PendantsUpTo : ∀ j ≤ 10, PeelsTo k4Iso (k4PendantsUpTo (4 + j)) := by
  intro j
  induction j with
  | zero =>
    intro _
    have : k4PendantsUpTo 4 = k4Iso := by
      ext a b
      rw [k4PendantsUpTo_adj]
      simp only [k4Iso, fromRel_adj, ne_eq, Fin.ext_iff]
      omega
    rw [this]
    exact PeelsTo.refl
  | succ j ih =>
    intro hj
    refine PeelsTo.step ⟨4 + j, by omega⟩ ?_ ?_
    · intro w w' h h'
      rw [k4PendantsUpTo_adj] at h h'
      simp only at h h'
      exact Fin.ext (by omega)
    · have : (k4PendantsUpTo (4 + (j + 1))).deleteIncidenceSet ⟨4 + j, by omega⟩ =
          k4PendantsUpTo (4 + j) := by
        ext a b
        rw [deleteIncidenceSet_adj, k4PendantsUpTo_adj, k4PendantsUpTo_adj]
        simp only [ne_eq, Fin.ext_iff]
        omega
      rw [this]
      exact ih (by omega)

theorem peelsTo_k4Pendants : PeelsTo k4Iso k4Pendants := by
  have : k4Pendants = k4PendantsUpTo 14 := by
    ext a b
    rw [k4PendantsUpTo_adj]
    simp only [k4Pendants, fromRel_adj, ne_eq, Fin.ext_iff]
    omega
  rw [this]
  exact peelsTo_k4PendantsUpTo 10 le_rfl

theorem card_edgeFinset_k4Iso : #k4Iso.edgeFinset = 6 := by decide

theorem card_edgeFinset_k4Pendants : #k4Pendants.edgeFinset = 16 := by decide

/-- **`K₄` plus ten pendant edges is in `𝒜`** (`e = 16 > C(6, 2) = 15`). -/
theorem inAnswerSet_k4Pendants : InAnswerSet k4Pendants :=
  inAnswerSet_of_peelsTo_of_choose_two_lt peelsTo_k4Pendants
    (by rw [card_edgeFinset_k4Iso, card_edgeFinset_k4Pendants]; decide)

end Erdos811Gen
