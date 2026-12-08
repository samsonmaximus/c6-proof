/-
The target statement without hypotheses (lane L-LEAN-QR, at the lead's request): lane L-LEAN-MERGE's
`erdos811_C6_of_cubes_QR` (`Erdos811/Remaining/ClassA.lean`) with the class (b) cube records
(`Cert.Cubes.classBCubesExcluded`, `Erdos811/Cert/Cubes/All.lean`) and the 51 named supports of lane
L-QR (`Cert.ClassAQR.namedQR_excluded`, `Erdos811/Cert/ClassAQR/All.lean`).

Not imported by `Erdos811.lean`: the certificate modules it rests on are outside the default target.
-/
import Erdos811.Remaining.ClassA
import Erdos811.Cert.Cubes.All
import Erdos811.Cert.ClassAQR.All

namespace Erdos811

/-- **Erdős Problem 811, case `C₆`**: no hypotheses. -/
theorem erdos811_C6_proved :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ χ : Colouring (Fin (6 * d + 1)), Balanced d χ → HasRainbowC6 χ :=
  erdos811_C6_of_cubes_QR Cert.Cubes.classBCubesExcluded Cert.ClassAQR.namedQR_excluded

example : type_of% @erdos811_C6 := erdos811_C6_proved

end Erdos811

#print axioms Erdos811.erdos811_C6_proved
