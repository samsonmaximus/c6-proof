/-
Unsatisfiability of a concrete CNF from an LRAT proof, with the LRAT checker of Lean core
(`Std.Tactic.BVDecide.LRAT.check`, the checker behind `bv_decide`), whose soundness theorem
`Std.Tactic.BVDecide.LRAT.check_sound` is proved in core.

The statement exported to the rest of the project is `DimacsUnsat cls`, which mentions only
`List (List Int)` and `Nat → Bool`, not the data structures of the checker.
-/
import Std.Tactic.BVDecide

open Std.Sat Std.Tactic.BVDecide

namespace Erdos811

/-- A DIMACS literal `i ≠ 0` is true under `a` if the variable `|i|` has the value `[i > 0]`.
Variable `v ≥ 1` of the file is `a (v - 1)`. -/
def litTrue (a : Nat → Bool) (i : Int) : Bool := a (i.natAbs - 1) == decide (0 < i)

/-- A clause list (as in a DIMACS file) is unsatisfiable: every assignment makes all literals of
some clause false. -/
def DimacsUnsat (cls : List (List Int)) : Prop :=
  ∀ a : Nat → Bool, ∃ c ∈ cls, ∀ i ∈ c, litTrue a i = false

/-- The `Std.Sat.CNF` of a DIMACS clause list. -/
def cnfOfDimacs (cls : List (List Int)) : CNF Nat :=
  { clauses := (cls.map fun c =>
      CNF.Clause.ofLiterals (c.map fun i => (i.natAbs - 1, decide (0 < i)))).toArray }

theorem dimacsUnsat_of_unsat (cls : List (List Int)) (h : (cnfOfDimacs cls).Unsat) :
    DimacsUnsat cls := by
  intro a
  apply Classical.byContradiction
  intro hex
  have h1 := h a
  have h2 : (cnfOfDimacs cls).eval a = true := by
    simp only [CNF.eval, cnfOfDimacs, List.all_toArray, List.all_map, List.all_eq_true]
    intro c hc
    simp only [Function.comp, CNF.Clause.eval, CNF.Clause.literals_ofLiterals, List.any_map,
      List.any_eq_true]
    apply Classical.byContradiction
    intro hno
    apply hex
    refine ⟨c, hc, fun i hi => ?_⟩
    cases hl : litTrue a i with
    | false => rfl
    | true => exact absurd ⟨i, hi, hl⟩ hno
  rw [h2] at h1
  cases h1

/-- If the core LRAT checker accepts `cert` for the clause list `cls`, then `cls` is
unsatisfiable. -/
theorem dimacsUnsat_of_verifyCert (cls : List (List Int)) (cert : String)
    (h : Reflect.verifyCert (cnfOfDimacs cls) cert = true) : DimacsUnsat cls :=
  dimacsUnsat_of_unsat cls (Reflect.verifyCert_correct _ _ h)

end Erdos811

namespace Erdos811

/-! ### Reading a DIMACS file

For large clause sets a Lean list literal is impractical; the clause list is then obtained from
the text of the DIMACS file by `parseDimacs`, which is part of the statement. -/

/-- The clause list of the text of a DIMACS CNF file: lines starting with `c` or `p` and empty
lines are skipped, every other line is a clause, its integers up to the first `0`. Tokens that are
not integers are ignored. -/
def parseDimacs (s : String) : List (List Int) :=
  (s.splitOn "\n").filterMap fun line =>
    let toks := (line.splitOn " ").filter (· ≠ "")
    match toks with
    | [] => none
    | t :: _ =>
      if t = "c" ∨ t = "p" then none
      else some ((toks.filterMap String.toInt?).takeWhile (· ≠ 0))

end Erdos811
