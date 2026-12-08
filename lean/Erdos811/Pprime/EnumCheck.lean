/-
Lemma 8.1 (paper `rainbow_c6.tex`, `lem:enum`, "finite enumeration, by computer"): the run of the check.
No Mathlib.  One `native_decide` on concrete data (the 171 representatives of `Reps.lean`); about one
minute of compiled code.  What it gives: `enum_classify` (`Erdos811/Pprime/EnumLemma.lean`).
-/
import Erdos811.Pprime.Enum

namespace Erdos811.Pp

theorem enumCheck_ok : enumCheck () = true := by native_decide

end Erdos811.Pp
