/-
Infinite families in the answer set (lane L-LEANFAM): imports all of the lane's modules.

* `Erdos811.General.Pendant`: pendant extension `hasRainbow_of_pendant`, peeling `PeelsTo`, transfer
  `inAnswerSetWith_of_peelsTo` / `inAnswerSet_of_peelsTo`, isomorphism invariance.
* `Erdos811.General.Forest`: `inAnswerSet_of_isAcyclic` (forests with an edge are in `𝒜`).
* `Erdos811.General.RainbowTriangle`: `exists_rainbow_triangle` (copied from `lean_gen`, lane L-FRAME).
* `Erdos811.General.TriangleCore`: `inAnswerSet_of_peelsTo_triangleGraph` (2-core `K₃` ⇒ in `𝒜`).
* `Erdos811.General.UnionBound`: `inAnswerSetWith_of_choose_two_lt` (`m > C(e(H), 2)`),
  `inAnswerSet_of_peelsTo_of_choose_two_lt`.
* `Erdos811.General.Examples`: `inAnswerSet_k4Pendants` (`K₄` plus ten pendant edges is in `𝒜`).
-/
import Erdos811.General.Pendant
import Erdos811.General.Forest
import Erdos811.General.RainbowTriangle
import Erdos811.General.TriangleCore
import Erdos811.General.UnionBound
import Erdos811.General.Examples
