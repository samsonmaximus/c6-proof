/-
The Mathlib-free generators of `Erdos811/QA/Core.lean` against the definitions with meaning
(lane L-LEAN-QA).  Two closed computations (`native_decide`):

* `gen_eq`: the scope and LEX clauses of `Core` are exactly the clause lists `permCl`, `totCl`, `nscCl`,
  `lexCl` of `Erdos811/Census/Gen.lean`, whose soundness `Erdos811/Census/Sound.lean` proves;
* `tables_ok`: the cell maps `cm k` are the actions of `gamIt k` (`k < 1440`), the tables `permAtN j` are the
  permutations `permAt j` (`j < 720`), a table with `isForcingT` has cycle type `(3,3)` or `(6)`, and the two
  base tables are `base33`, `base6`, of cycle types `(3,3)` and `(6)`.
-/
import Erdos811.QA.Defs
import Erdos811.Census.Gen

namespace Erdos811.QA

/-- The forcing cycle types. -/
def ForcingType (σ : Equiv.Perm (Fin 6)) : Prop := σ.cycleType = {3, 3} ∨ σ.cycleType = {6}

instance (σ : Equiv.Perm (Fin 6)) : Decidable (ForcingType σ) := by unfold ForcingType; infer_instance

/-- The scope and LEX clauses of `Core` are those of `Census.Gen` (one closed computation). -/
theorem gen_eq : permClN = Census.permCl ∧ totClN = Census.totCl ∧ nscClN = Census.nscCl ∧
    lexClN = Census.lexCl := by native_decide

/-- The tables of `Core` against the permutations and group elements of Mathlib. -/
def tablesOk : Bool :=
  Census.nP == 720 &&
  ((List.range 1440).all fun k => (List.range 36).all fun c =>
    cm k c == Census.idx (Census.act (gamIt k) (Census.cellOf c))) &&
  ((List.range 720).all fun j =>
    ((List.range 6).all fun r => ap (permAtN j) r == (Census.permAt j (fin6 r)).val) &&
    (!isForcingT (permAtN j) || decide (ForcingType (Census.permAt j)))) &&
  ((List.range 2).all fun b => (List.range 6).all fun r => ap (baseT b) r == (baseP b (fin6 r)).val) &&
  decide (base33.cycleType = {3, 3}) && decide (base6.cycleType = {6})

theorem tablesOk_eq : tablesOk = true := by native_decide

theorem nP_eq : Census.nP = 720 := by
  have h := tablesOk_eq; simp only [tablesOk, Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1

theorem cm_eq {k c : Nat} (hk : k < 1440) (hc : c < 36) :
    cm k c = Census.idx (Census.act (gamIt k) (Census.cellOf c)) := by
  have h := tablesOk_eq
  simp only [tablesOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h.1.1.1.1.2 k hk c hc

theorem permAtN_eq {j r : Nat} (hj : j < 720) (hr : r < 6) :
    ap (permAtN j) r = (Census.permAt j (fin6 r)).val := by
  have h := tablesOk_eq
  simp only [tablesOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact (h.1.1.1.2 j hj).1 r hr

theorem forcingType_of_isForcingT {j : Nat} (hj : j < 720) (h : isForcingT (permAtN j) = true) :
    ForcingType (Census.permAt j) := by
  have h' := tablesOk_eq
  simp only [tablesOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h'
  have := (h'.1.1.1.2 j hj).2
  simpa [h] using this

theorem baseT_eq {b r : Nat} (hb : b < 2) (hr : r < 6) : ap (baseT b) r = (baseP b (fin6 r)).val := by
  have h := tablesOk_eq
  simp only [tablesOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h.1.1.2 b hb r hr

theorem base33_type : base33.cycleType = {3, 3} := by
  have h := tablesOk_eq
  simp only [tablesOk, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.2

theorem base6_type : base6.cycleType = {6} := by
  have h := tablesOk_eq
  simp only [tablesOk, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2

end Erdos811.QA
