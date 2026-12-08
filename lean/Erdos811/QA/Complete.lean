/-
Completeness of the class (a) case analysis (lane L-LEAN-QA): the statements of `Assembly.lean` with the 335
certificates of `Certs.lean`.
-/
import Erdos811.QA.Assembly
import Erdos811.QA.Certs

namespace Erdos811.QA

open Erdos811.Census (Cell Gam gimg maskSet ClassA Matches)

/-- **Forcing part.**  Every forcing support of class (a) has a Γ-image that lies in one of the 355 cubes of
class (a) or is one of the 179 listed supports. -/
theorem classA_forcing_complete (S : Finset Cell) (hS : ClassA S) (hF : Forcing S) :
    ∃ g : Gam, (∃ c ∈ cubesA, Matches (gimg g S) c.cube) ∨ gimg g S ∈ listedA :=
  forcing_complete_of fb_unsat S hS hF

/-- **Non-forcing part.**  Every non-forcing support of class (a) has a Γ-image that is the standard image of
one of the 737,103 batch records, or one of the 3 named supports of L-QD or the 51 of L-QR. -/
theorem classA_nonforcing_complete (S : Finset Cell) (hS : ClassA S) (hF : ¬ Forcing S) :
    ∃ g : Gam, (∃ r ∈ nfRecords, gimg g S = r.2) ∨ gimg g S ∈ namedQD ∨ gimg g S ∈ namedQR :=
  nonforcing_complete_of pieces_unsat S hS hF

/-- **Class (a) is complete**: the two parts together. -/
theorem classA_complete (S : Finset Cell) (hS : ClassA S) :
    (Forcing S ∧ ∃ g : Gam, (∃ c ∈ cubesA, Matches (gimg g S) c.cube) ∨ gimg g S ∈ listedA) ∨
    (¬ Forcing S ∧ ∃ g : Gam, (∃ r ∈ nfRecords, gimg g S = r.2) ∨ gimg g S ∈ namedQD ∨
      gimg g S ∈ namedQR) := by
  by_cases hF : Forcing S
  · exact Or.inl ⟨hF, classA_forcing_complete S hS hF⟩
  · exact Or.inr ⟨hF, classA_nonforcing_complete S hS hF⟩

end Erdos811.QA
