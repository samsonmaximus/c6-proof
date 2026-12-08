/-
Forests are in the answer set (lane L-LEANFAM; FRAMEWORK Thm 2.5, consequence "forests").

* `exists_leaf_of_isAcyclic`: a finite acyclic graph with an edge has a vertex with exactly one neighbour
  (an end of a longest path; the argument of Mathlib's `IsTree.exists_ne_and_degree_eq_one`).
* `peelsTo_bot_of_isAcyclic`: every finite forest peels to the empty graph.
* `inAnswerSetWith_bot`: with `m ≥ 1` colours and `d ≥ v`, `K_{m d + 1}` contains (a rainbow copy of) the
  edgeless graph on `α`.
* `inAnswerSet_of_isAcyclic`: **every forest with at least one edge is in `𝒜`** (greedy embedding).
-/
import Erdos811.General.Pendant

open Finset SimpleGraph

namespace Erdos811Gen

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A finite acyclic graph with at least one edge has a leaf: a vertex with a neighbour, and with at most
one neighbour. -/
theorem exists_leaf_of_isAcyclic {G : SimpleGraph α} (hG : G.IsAcyclic) (hne : G ≠ ⊥) :
    ∃ v, (∃ w, G.Adj v w) ∧ ∀ w w', G.Adj v w → G.Adj v w' → w = w' := by
  obtain ⟨a, b, hab⟩ : ∃ a b, G.Adj a b := by
    by_contra h
    push Not at h
    exact hne (by ext a b; simpa using h a b)
  have : Nonempty α := ⟨a⟩
  obtain ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  have h1 : 1 ≤ p.length := by
    have := hmax a b (Walk.cons hab Walk.nil) (Walk.IsPath.mk' (by simp [hab.ne]))
    simpa using this
  have hnil : ¬p.Nil := by
    rw [← Walk.length_eq_zero_iff]; omega
  have key : ∀ w, G.Adj u w → w = p.snd := by
    intro w hadj
    apply hG.eq_snd_of_adj_start hp hadj
    by_contra hw
    have hp' : (p.cons hadj.symm).IsPath := hp.cons hw
    have := hmax _ _ _ hp'
    simp at this
  exact ⟨u, ⟨_, p.adj_snd hnil⟩, fun w w' h h' => (key w h).trans (key w' h').symm⟩

/-- Every finite forest peels to the empty graph. -/
theorem peelsTo_bot_of_isAcyclic {G : SimpleGraph α} (hG : G.IsAcyclic) : PeelsTo ⊥ G := by
  induction hc : Nat.card G.edgeSet using Nat.strong_induction_on generalizing G with
  | _ k ih =>
    by_cases hb : G = ⊥
    · subst hb; exact PeelsTo.refl
    obtain ⟨v, ⟨w, hw⟩, hv⟩ := exists_leaf_of_isAcyclic hG hb
    refine PeelsTo.step v hv (ih _ ?_ (hG.anti (deleteIncidenceSet_le G v)) rfl)
    rw [← hc]
    classical
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, ← edgeFinset_card,
      card_edgeFinset_deleteIncidenceSet]
    have hpos : 0 < G.degree v := G.degree_pos_iff_exists_adj v |>.mpr ⟨w, hw⟩
    have hle : G.degree v ≤ #G.edgeFinset := by
      rw [← card_incidenceFinset_eq_degree]
      exact card_le_card (G.incidenceFinset_subset v)
    omega

omit [DecidableEq α] in
/-- With `m ≥ 1` colours and `d ≥ v`, every colouring of `K_{m d + 1}` contains the edgeless graph on `α`. -/
theorem inAnswerSetWith_bot {m : ℕ} (hm : 1 ≤ m) : InAnswerSetWith (⊥ : SimpleGraph α) m := by
  refine ⟨Fintype.card α, fun d hd χ _ => ?_⟩
  have : Fintype.card α ≤ Fintype.card (Fin (m * d + 1)) := by
    rw [Fintype.card_fin]
    have : d ≤ m * d := Nat.le_mul_of_pos_left d hm
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le this
  exact ⟨f, fun u v _ _ h _ _ => absurd h (by simp)⟩

/-- **Forests are in the answer set.** Every finite acyclic graph `G` with at least one edge satisfies
`InAnswerSet G`: for `d ≥ v(G)`, every balanced `e(G)`-colouring of `K_{e(G) d + 1}` contains a rainbow
copy of `G` (embed the edges greedily, each from an already embedded end, in a colour not yet used). -/
theorem inAnswerSet_of_isAcyclic {G : SimpleGraph α} [DecidableRel G.Adj] (hG : G.IsAcyclic)
    (hne : G ≠ ⊥) : InAnswerSet G := by
  apply inAnswerSet_of_peelsTo (peelsTo_bot_of_isAcyclic hG)
  apply inAnswerSetWith_bot
  obtain ⟨v, ⟨w, hw⟩, -⟩ := exists_leaf_of_isAcyclic hG hne
  exact card_pos.mpr ⟨s(v, w), G.mem_edgeFinset.mpr hw⟩

end Erdos811Gen
