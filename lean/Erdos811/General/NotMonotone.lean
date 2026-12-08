/-
The answer set of Erdős Problem 811 is not closed under taking subgraphs.

`K₄` embeds in `k4Pendants` (`K₄` plus ten pendant edges at one vertex, `Examples.lean`);
`k4Pendants ∈ 𝒜` by the union bound (`inAnswerSet_k4Pendants`), while `K₄ ∉ 𝒜` by the
Clemen–Wagner construction (`not_inAnswerSet_K4`). Both facts are known in the literature
in substance; this file only puts them together.
-/
import Erdos811.General.Examples
import Erdos811.General.K4

open Finset SimpleGraph

namespace Erdos811Gen

/-- `K₄` as a subgraph of `k4Pendants`: the vertices `0, 1, 2, 3`. -/
def k4Embedding : (⊤ : SimpleGraph (Fin 4)) ↪g k4Pendants where
  toFun i := Fin.castLE (by norm_num) i
  inj' := Fin.castLE_injective (by norm_num : 4 ≤ 14)
  map_rel_iff' := by
    intro a b
    simp only [Function.Embedding.coeFn_mk, top_adj, k4Pendants, fromRel_adj, ne_eq, Fin.ext_iff,
      Fin.val_castLE]
    have := a.isLt
    have := b.isLt
    constructor <;> intro h <;> omega

/-- **The answer set is not closed under subgraphs**: `K₄` is a subgraph of `k4Pendants`,
`k4Pendants ∈ 𝒜`, and `K₄ ∉ 𝒜`. -/
theorem answerSet_not_subgraph_closed :
    Nonempty ((⊤ : SimpleGraph (Fin 4)) ↪g k4Pendants) ∧ InAnswerSet k4Pendants ∧
      ¬ InAnswerSet (⊤ : SimpleGraph (Fin 4)) :=
  ⟨⟨k4Embedding⟩, inAnswerSet_k4Pendants, not_inAnswerSet_K4⟩

end Erdos811Gen
