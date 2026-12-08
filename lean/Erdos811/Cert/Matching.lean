/-
Milestone M1: the matching support `2+2+2` (class 47637 of class (b)) is not the support of the
table of a pair of record of any rainbow-free 6-covering family of balanced words.

Certificate: `prover/lanes/LQD/certs/t3_c21_00_11.json` (lane L-QD; 12 cells, 31 nodes, 12 words,
1,078 cuts and 7 maps).  The LRAT proof is not stored in the repository: `lean/scripts/make_lrat.sh`
regenerates it for the clause set that Lean emits (see `lean/README.md`).

Trust: the Lean kernel, and one `native_decide` (`t3_check`), which evaluates the checker
`Engine.checkCert`: reading the file, the integer arithmetic of the cuts, the generation of the
clause set, and the LRAT check by the verified checker of Lean core.
-/
import Erdos811.Engine.Final

open MeasureTheory Erdos811.Engine

namespace Erdos811.Cert

/-- The matching support: the diagonal and the anti-diagonal, `(a, a)` and `(a, 5 - a)`. -/
def matchingSupport : List (Fin 6 × Fin 6) :=
  [(0, 0), (0, 5), (1, 1), (1, 4), (2, 2), (2, 3), (3, 2), (3, 3), (4, 1), (4, 4), (5, 0), (5, 5)]

theorem mem_matchingSupport : ∀ a b : Fin 6,
    (a, b) ∈ matchingSupport ↔ (a = b ∨ a.val + b.val = 5) := by decide

/-- The certificate file of lane L-QD. -/
def t3_json : String := include_str "../../../prover/lanes/LQD/certs/t3_c21_00_11.json"

/-- An LRAT refutation of the clause set of the certificate (generated, not in the repository). -/
def t3_lrat : String := include_str "../../.lake/m1/t3_c21_00_11.lrat"

/-- The checker accepts the certificate for coverage depth 6. -/
theorem t3_check : checkCert t3_json t3_lrat matchingSupport 6 = true := by
  native_decide

/-- **Milestone M1.**  Let `J` be a rainbow-free, 6-covering family of balanced words on a
probability space.  Then no pair of record `(u, v)` of `J` has a table whose support is the
matching support `{(a, a)} ∪ {(a, 5 - a)}`. -/
theorem no_record_matching {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (J : Set (Ω → Fin 6)) (hbal : ∀ w ∈ J, IsBalancedWord μ w)
    (hrf : RainbowFree μ J) (hcov : Covering μ 6 J) (u v : Ω → Fin 6)
    (hrec : IsRecord μ J u v) :
    ¬ ∀ a b : Fin 6, 0 < table μ u v a b ↔ (a = b ∨ a.val + b.val = 5) := by
  intro hS
  exact no_record_of_checkCert t3_check μ J hbal hrf hcov u v hrec
    (fun a b => (hS a b).trans (mem_matchingSupport a b).symm)

end Erdos811.Cert
