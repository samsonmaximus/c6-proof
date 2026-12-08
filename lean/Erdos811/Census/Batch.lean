/-
The statement of a batch theorem of universal instances (paper Theorem 5.10), as a proposition,
so that the generated batch theorems (`Erdos811/Cert/Cubes/B*.lean`) and the assembly
(`Erdos811/Census/Assembly.lean`, `cubeExcluded_of_batch`) can refer to it.  This module imports
only the engine's soundness theorems (`Erdos811/Engine/Final.lean`), not the census.
-/
import Erdos811.Engine.Final
import Erdos811.LratZ

open MeasureTheory

namespace Erdos811.Census

open Erdos811.Engine

/-- The statement of a batch theorem of depth `d` (paper Theorem 5.10; the shape of
`no_record_cubeEpD3`, `no_record_cubeRg3` and of the generated batch theorems): no pair of
record of a rainbow-free, `d`-covering family of balanced words on a probability space has a
table that matches one of the `cubes` (all cells of `cb.1` present, all cells of `cb.2`
absent). -/
def CubeBatchExcludes (d : ℕ) (cubes : List Cube) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (J : Set (Ω → Fin 6)), (∀ w ∈ J, IsBalancedWord μ w) → RainbowFree μ J → Covering μ d J →
    ∀ u v : Ω → Fin 6, IsRecord μ J u v → ∀ cb ∈ cubes, (∀ s ∈ cb.1, 0 < table μ u v s.1 s.2) →
      (∀ s ∈ cb.2, table μ u v s.1 s.2 = 0) → False

/-- A checker run for a batch gives `CubeBatchExcludes` (`no_record_of_checkCubes`). -/
theorem cubeBatchExcludes_of_checkCubes {json lrat : String} {cubes : List Cube} {d : ℕ}
    (h : checkCubes json lrat cubes d = true) : CubeBatchExcludes d cubes :=
  fun _ _ μ _ J hbal hrf hcov u v hrec cb hcb hpos hneg =>
    no_record_of_checkCubes h μ J hbal hrf hcov u v hrec cb hcb hpos hneg

/-- The same with the compact encoding of the LRAT proof (`Erdos811/LratZ.lean`): `checkCubesZ`
is `checkCubes` on the decoded text. -/
theorem cubeBatchExcludes_of_checkCubesZ {json lratz : String} {cubes : List Cube} {d : ℕ}
    (h : LratZ.checkCubesZ json lratz cubes d = true) : CubeBatchExcludes d cubes :=
  cubeBatchExcludes_of_checkCubes h

end Erdos811.Census
