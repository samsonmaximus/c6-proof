/-
The counts of the data lists (lane L-LEAN-QA), and the facts about the record data that the proof uses
(every `h < 1440`, every tag `≤ 6`; 333 leaves).  One closed computation (`dataOk_eq`, `native_decide`) on the
Mathlib-free lists; the statements about `cubesA`, `listedA`, `nfRecords`, `namedQD`, `namedQR` follow by
rewriting (`List.length_map`, `List.map_map`), so no `Finset` is evaluated.
-/
import Erdos811.QA.Defs

namespace Erdos811.QA

open Erdos811.Census (Cell maskSet)

def recTags : List Nat := (allRecs recData).map (·.tag)

def dataOk : Bool :=
  ((allRecs recData).all fun r => r.h < 1440 && r.tag ≤ 6) &&
  (cubesOf tree).length == 333 &&
  (allRecs recData).length == 737157 &&
  ((allRecs recData).filter fun r => r.tag < 5).length == 737103 &&
  ((allRecs recData).filter fun r => r.tag == 5).length == 3 &&
  ((allRecs recData).filter fun r => r.tag == 6).length == 51 &&
  (((allRecs recData).filter fun r => r.tag < 5).map fun r => tabOf r.tag).count .S1diag == 666006 &&
  (((allRecs recData).filter fun r => r.tag < 5).map fun r => tabOf r.tag).count .S1off == 69909 &&
  (((allRecs recData).filter fun r => r.tag < 5).map fun r => tabOf r.tag).count .M1 == 66 &&
  (((allRecs recData).filter fun r => r.tag < 5).map fun r => tabOf r.tag).count .M2diag == 1116 &&
  (((allRecs recData).filter fun r => r.tag < 5).map fun r => tabOf r.tag).count .M2off == 6 &&
  cubesN.length == 355 && listedN.length == 179 &&
  (cubesN.filter fun c => c.off && c.level == 1).length == 85 &&
  (cubesN.filter fun c => !c.off && c.level == 1).length == 235 &&
  (cubesN.filter fun c => !c.off && c.level == 2).length == 35

theorem dataOk_eq : dataOk = true := by native_decide

theorem recs_ok {r : RecN} (hr : r ∈ allRecs recData) : r.h < 1440 ∧ r.tag ≤ 6 := by
  have h := dataOk_eq
  simp only [dataOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 r hr

theorem tree_len : (cubesOf tree).length = 333 := by
  have h := dataOk_eq
  simp only [dataOk, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2

/-- The counts of the statement's lists, and the counts by tag. -/
theorem data_counts :
    cubesA.length = 355 ∧ listedA.length = 179 ∧ nfRecords.length = 737103 ∧
    namedQD.length = 3 ∧ namedQR.length = 51 ∧
    (nfRecords.map (·.1)).count .S1diag = 666006 ∧ (nfRecords.map (·.1)).count .S1off = 69909 ∧
    (nfRecords.map (·.1)).count .M1 = 66 ∧ (nfRecords.map (·.1)).count .M2diag = 1116 ∧
    (nfRecords.map (·.1)).count .M2off = 6 ∧
    (cubesA.filter fun c => c.off && c.level == 1).length = 85 ∧
    (cubesA.filter fun c => !c.off && c.level == 1).length = 235 ∧
    (cubesA.filter fun c => !c.off && c.level == 2).length = 35 := by
  have h := dataOk_eq
  simp only [dataOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, h3⟩, h5⟩, h6⟩, t0⟩, t1⟩, t2⟩, t3⟩, t4⟩, hc⟩, hl⟩, c1⟩, c2⟩, c3⟩ := h
  simp only [cubesA, listedA, nfRecords, namedQD, namedQR, List.length_map, List.map_map, List.filter_map]
  refine ⟨hc, hl, h3, h5, h6, t0, t1, t2, t3, t4, c1, c2, c3⟩

end Erdos811.QA
