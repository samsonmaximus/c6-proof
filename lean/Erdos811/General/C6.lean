/-
The C₆ case of the general answer-set predicate.

`InAnswerSet (cycleGraph 6)` is equivalent to the target statement `Erdos811.erdos811_C6` of
`Erdos811/Statement.lean` (here the definitions are imported, not copied), and therefore holds by
`Erdos811.erdos811_C6_proved`.
-/
import Erdos811.Statement
import Erdos811.General.Basic
import Erdos811.Remaining.Final

open Finset SimpleGraph

namespace Erdos811Gen

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem card_edgeFinset_cycleGraph_six : #(cycleGraph 6).edgeFinset = 6 := by decide

theorem cycleGraph_six_adj_succ : ∀ i : Fin 6, (cycleGraph 6).Adj i (i + 1) := by decide

theorem cycleGraph_six_adj_cases :
    ∀ u v : Fin 6, (cycleGraph 6).Adj u v → ∃ i : Fin 6, (u = i ∧ v = i + 1) ∨ (u = i + 1 ∧ v = i) := by
  decide

theorem sym2_succ_inj : ∀ i j : Fin 6, s(i, i + 1) = s(j, j + 1) → i = j := by decide

/-- A rainbow copy of `cycleGraph 6` is the same as a rainbow 6-cycle in the sense of `Statement.lean`. -/
theorem hasRainbow_cycleGraph_six_iff (χ : TopEdgeLabeling V (Fin 6)) :
    HasRainbow (cycleGraph 6) χ ↔ Erdos811.HasRainbowC6 χ := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f, fun i j h => ?_⟩
    exact sym2_succ_inj i j (hf (cycleGraph_six_adj_succ i) (cycleGraph_six_adj_succ j) h)
  · rintro ⟨f, hf⟩
    refine ⟨f, ?_⟩
    have key : ∀ (u v : Fin 6) (h : (cycleGraph 6).Adj u v), ∃ i : Fin 6,
        s(u, v) = s(i, i + 1) ∧ χ.get (f u) (f v) (f.injective.ne h.ne) = Erdos811.cycleColour χ f i := by
      intro u v h
      obtain ⟨i, hi⟩ := cycleGraph_six_adj_cases u v h
      rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨u, rfl, rfl⟩
      · refine ⟨v, Sym2.eq_swap, ?_⟩
        exact EdgeLabeling.get_comm _ _ _
    intro u v u' v' h h' hc
    obtain ⟨i, hi, hci⟩ := key u v h
    obtain ⟨j, hj, hcj⟩ := key u' v' h'
    rw [hci, hcj] at hc
    rw [hi, hj, hf hc]

/-- `C₆ ∈ 𝒜` (general predicate) is exactly the target statement of `Statement.lean`. -/
theorem inAnswerSet_cycleGraph_six_iff :
    InAnswerSet (cycleGraph 6) ↔
      ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ χ : Erdos811.Colouring (Fin (6 * d + 1)),
        Erdos811.Balanced d χ → Erdos811.HasRainbowC6 χ := by
  rw [InAnswerSet, card_edgeFinset_cycleGraph_six, InAnswerSetWith]
  refine exists_congr fun d₀ => forall_congr' fun d => forall_congr' fun _ => forall_congr' fun χ => ?_
  rw [hasRainbow_cycleGraph_six_iff]
  exact Iff.rfl

/-- **C₆ is in the answer set of Erdős Problem 811** (general formulation). -/
theorem inAnswerSet_cycleGraph_six : InAnswerSet (cycleGraph 6) :=
  inAnswerSet_cycleGraph_six_iff.mpr Erdos811.erdos811_C6_proved

end Erdos811Gen
