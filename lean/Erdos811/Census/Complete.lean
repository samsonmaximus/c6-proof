/-
Completeness of the class (b) case analysis (lane L-LEAN-Q2).

Every class-(b) support has a Γ-image that lies in a certified cube, or is one of the 82 supports
closed individually for finite families, or one of the 352 closed for sample families only.

Proof: take the member `T = g₀ • S` of least key of the orbit (`exists_lexLeader`); `T` is of
class (b) (`classB_gimg`) and `key T ≤ key (g • T)` for all `g`.  By `genClauses_unsat` some clause
of Φ_b is false under the intended assignment `asg T`.  It is not a scope or LEX clause (`Sound`),
so it is a cube clause, and `T` matches that image (`cubeCl_matches`), or a single clause, and `T` is
that single (`eq_of_singleClause`).
-/
import Erdos811.Census.GenUnsat
import Erdos811.Census.Sound
import Erdos811.Census.ClassBInv

namespace Erdos811.Census

theorem classB_complete (S : Finset Cell) (hS : ClassB S) :
    ∃ g : Gam, (∃ c ∈ certifiedCubes, Matches (gimg g S) c) ∨
      gimg g S ∈ singlesFinite ∨ gimg g S ∈ singlesSample := by
  obtain ⟨g0, hg0⟩ := exists_lexLeader S
  have hT : ClassB (gimg g0 S) := classB_gimg hS g0
  have hmin : ∀ g, key (gimg g0 S) ≤ key (gimg g (gimg g0 S)) := lexLeader_min hg0
  obtain ⟨c, hc, hall⟩ := genClauses_unsat (asg (gimg g0 S))
  have hf : Falsified (asg (gimg g0 S)) c := hall
  simp only [genClauses, List.mem_append] at hc
  rcases hc with ((((((hc | hc) | hc) | hc) | hc) | hc) | hc) | hc
  · exact (diagCl_sat hT hc hf).elim
  · exact (permCl_sat hc hf).elim
  · exact (totCl_sat hT hc hf).elim
  · exact (nscCl_sat hT hc hf).elim
  · exact (lexCl_sat hmin hc hf).elim
  · obtain ⟨g, cr, hcr, hm⟩ := cubeCl_matches hc hf
    exact ⟨gmul g g0, Or.inl ⟨cr, hcr, by rw [gimg_gmul]; exact hm⟩⟩
  · obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hc
    exact ⟨g0, Or.inr (Or.inl (List.mem_map.2 ⟨R, hR, (eq_of_singleClause hf).symm⟩))⟩
  · obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hc
    exact ⟨g0, Or.inr (Or.inr (List.mem_map.2 ⟨R, hR, (eq_of_singleClause hf).symm⟩))⟩

end Erdos811.Census
