/-
Negative tests of the cover checker (`Erdos811/Cover/Check.lean`), by `#guard` (evaluated, no
axioms added).  Lane L-LEAN-COV.
-/
import Erdos811.Cover.Check
import Erdos811.Cert.CoverSingles.C1
import Erdos811.Cert.CoverSingles.C5103
import Erdos811.Cert.CoverSingles.C8493
import Erdos811.Cert.CoverSingles.C8494

open Erdos811.Engine Erdos811.Census Erdos811.Cover Erdos811.Cert.CoverSingles

namespace Erdos811.Cover.Test

/-- The cover check with an arbitrary list `G` of group elements in place of the stabiliser. -/
def coverOkG (G : List (List Col × Bool)) (Ctx : List TableHyp) (regs : List (List TableHyp)) :
    Bool :=
  perms6.all fun L => G.any fun g => regs.any fun H => H.all (holdsIn L g.1 g.2 Ctx)

/-- All of `Γ` (1440 elements). -/
def allGam : List (List Col × Bool) := perms6.flatMap fun ρ => [(ρ, false), (ρ, true)]

-- the enumerations
#guard perms6.length = 720
#guard allGam.length = 1440
#guard (stabList 35721532053).length = 2      -- class 8493 (as cover_check.py: |Stab| = 2)
#guard (stabList 35721532085).length = 4      -- class 8494
#guard (stabList 34630553995).length = 4      -- class 1

-- the covers of record are accepted (the same runs as the `native_decide` theorems)
#guard coverOk 34630553995 [] [H_c1_0, H_c1_1, H_c1_2, H_c1_3]

-- a cover with one region dropped is rejected (every region is needed for the order method)
#guard !coverOk 34630553995 [] [H_c1_1, H_c1_2, H_c1_3]
#guard !coverOk 34630553995 [] [H_c1_0, H_c1_2, H_c1_3]
#guard !coverOk 34630553995 [] [H_c1_0, H_c1_1, H_c1_3]
#guard !coverOk 34630553995 [] [H_c1_0, H_c1_1, H_c1_2]
#guard !coverOk 35721532053 []
  [H_c8493_0, H_c8493_1, H_c8493_2, H_c8493_3, H_c8493_4, H_c8493_5, H_c8493_6, H_c8493_7,
   H_c8493_8, H_c8493_9]

-- a wrong orbit map is rejected: with all of `Γ` in place of the stabiliser, the single region
-- `{0,1}` of class 8493 would "cover" (every top pair is some image of `{0,1}`), with the
-- stabiliser it does not
#guard coverOkG allGam [] [H_c8493_0]
#guard !coverOk 35721532053 [] [H_c8493_0]
-- a colour transposition outside the stabiliser of class 8493 is not accepted as a group element
#guard !fixesOk 35721532053 [1, 0, 2, 3, 4, 5] false
#guard !(stabList 35721532053).contains ([1, 0, 2, 3, 4, 5], false)

-- the context is needed: the low-region cover of class 5103 without `t ≤ 2.04 λ` is rejected
#guard coverOk 35721396901 [thrLo]
  [H_c5103_0, H_c5103_1, H_c5103_2, H_c5103_3, H_c5103_4, H_c5103_5, H_c5103_6, H_c5103_7]
#guard !coverOk 35721396901 []
  [H_c5103_0, H_c5103_1, H_c5103_2, H_c5103_3, H_c5103_4, H_c5103_5, H_c5103_6, H_c5103_7]

-- a hypothesis of a region is accepted from the context only if it is implied by it
#guard imgOk [0, 1, 2, 3, 4, 5] false (thrHyp (-50, -103)) thrLo
#guard imgOk [3, 1, 2, 0, 5, 4] true (thrHyp (-50, -102)) thrLo
#guard !imgOk [0, 1, 2, 3, 4, 5] false (thrHyp (-50, -101)) thrLo
#guard !imgOk [0, 1, 2, 3, 4, 5] false (thrHyp (-49, -102)) thrLo
-- the 8494 region with `D(1,3) ≤ (2/5) λ` is not usable outside that half
#guard !coverOk 35721532085 []
  [H_c8494_0, H_c8494_1, H_c8494_2, H_c8494_3, H_c8494_4, H_c8494_5, H_c8494_6, H_c8494_10]
#guard !coverOk 35721532085 [([((1, 1), 2), ((1, 3), -2)], 0)]
  [H_c8494_0, H_c8494_1, H_c8494_2, H_c8494_3, H_c8494_4, H_c8494_5, H_c8494_6, H_c8494_10]
#guard coverOk 35721532085 [([((1, 1), 2), ((1, 3), -3)], 1)]
  [H_c8494_0, H_c8494_1, H_c8494_2, H_c8494_3, H_c8494_4, H_c8494_5, H_c8494_6, H_c8494_10]

-- splits: opposite hypotheses only
#guard negOk ([((1, 1), 2), ((1, 3), -3)], 0) ([((1, 3), 3), ((1, 1), -2)], 0)
#guard !negOk ([((1, 1), 2), ((1, 3), -3)], 0) ([((1, 3), 3), ((1, 1), -2)], 1)
#guard !negOk ([((1, 1), 2), ((1, 3), -3)], 0) ([((1, 3), 2), ((1, 1), -2)], 0)
#guard !negOk ([((1, 1), 2), ((1, 3), -3)], 0) ([((1, 1), 2), ((1, 3), -3)], 0)

-- order hypotheses: only the form `D(i,i) - D(j,j) ≥ 0` is read as an order
#guard diagOf (diagHyp (2, 5)) = some (2, 5)
#guard diagOf ([((2, 2), 1), ((5, 5), -1)], 1) = none
#guard diagOf ([((2, 2), 2), ((5, 5), -2)], 0) = none
#guard diagOf ([((2, 3), 1), ((5, 5), -1)], 0) = none

end Erdos811.Cover.Test
