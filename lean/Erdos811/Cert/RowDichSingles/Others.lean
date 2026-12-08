/-
Lane L-LEAN-RD.  The five "other" single supports of `singlesFinite` (paper §7, "The
remaining 5"), each with `Excluded (suppTables (maskSet m))` for its canonical mask `m` (the file's
support is the canonical one in each case, so no `Excluded.gimg` is needed):

* class 0, the star with three leaves and centre: `Cert.star12_check` (one instance with the
  leaf-order hypotheses `D(0,3) ≥ D(0,1), D(0,2)` and the same for the column), the order removed
  by `excluded_thrRegion_of_core` (on this support the leaf hypotheses are `D(1,1), D(2,2) ≥ D(3,3)`);
* class 2839, the star with five leaves and centre: one instance with leaf-order hypotheses
  (`check_f2839`);
* class 10: one instance with four nodes, no hypothesis (`check_f10`);
* class 61, the star with four leaves and centre: one row-dichotomy pair with leaf-order hypotheses
  (`check_f61`);
* class 47637, the matching pattern: `Cert.no_record_matching` (`Cert.t3_check`).
-/
import Erdos811.RowDich.Sound
import Erdos811.Cert.Star
import Erdos811.Cert.Matching
import Erdos811.Cert.RowDichSingles.OthersCheck
import Erdos811.Cert.RowDichSingles.OthersS5c

open MeasureTheory Erdos811.Engine Erdos811.Census Erdos811.RowDich

namespace Erdos811.Cert.RowDichSingles

/-- Class 0, the star with three leaves `1, 2, 3` and centre. -/
theorem other_f0 : Excluded (suppTables (maskSet 34630553807)) := by
  rw [← thrRegion_nil]
  refine excluded_thrRegion_of_core (P := [(1, 3), (2, 3)]) (w := [0, 1, 1, 0, 0, 0])
    (H := Cert.star12Hyps) (by decide) (by decide) ?_
  intro Ω _ μ _ J u v ⟨_, hbal, hrf, hcov, hrec⟩ hS hH
  rw [show cellsOfMask 34630553807 = Cert.star12Support by decide] at hS
  exact no_record_of_checkCertH Cert.star12_check μ J hbal hrf (hcov.mono (by norm_num)) u v
    hrec hS hH

/-- Class 10. -/
theorem other_f10 : Excluded (suppTables (maskSet 34630558155)) :=
  excluded_supp_of_checkSingleRegion check_f10 (by norm_num)

/-- Class 2839, the star with five leaves `1, …, 5` and centre. -/
theorem other_f2839 : Excluded (suppTables (maskSet 35721072895)) :=
  excluded_supp_of_checkSingleRegion check_f2839 (by norm_num)

/-- Class 61, the star with four leaves `1, …, 4` and centre. -/
theorem other_f61 : Excluded (suppTables (maskSet 34647331039)) :=
  excluded_supp_of_checkDichRegion check_f61 (by norm_num) (by norm_num)

/-- Class 47637, the matching pattern. -/
theorem other_f47637 : Excluded (suppTables (maskSet 35738666145)) := by
  intro Ω _ μ _ J u v ⟨_, hbal, hrf, hcov, hrec⟩ hS
  refine Cert.no_record_matching μ J hbal hrf hcov u v hrec fun a b => ?_
  rw [← mem_supp (s := (a, b)), show supp μ u v = maskSet 35738666145 from hS, mem_maskSet]
  revert a b
  decide

/-- The masks of the 5 others. -/
def otherFiniteMasks : List Nat := [34630553807, 34630558155, 35721072895, 34647331039, 35738666145]

theorem other_excluded : ∀ m ∈ otherFiniteMasks, Excluded (suppTables (maskSet m)) :=
  List.forall_mem_cons.2 ⟨other_f0, List.forall_mem_cons.2 ⟨other_f10,
    List.forall_mem_cons.2 ⟨other_f2839, List.forall_mem_cons.2 ⟨other_f61,
      List.forall_mem_cons.2 ⟨other_f47637, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩

end Erdos811.Cert.RowDichSingles
