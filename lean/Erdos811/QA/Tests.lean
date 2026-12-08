/-
Negative tests (lane L-LEAN-QA): the checks reject wrong input.  Each `example` is a `native_decide` that the
check returns `false`.  Not imported by the main theorems.
* a proof with one byte changed, and a truncated proof, are rejected for their own piece;
* the proof of a piece is rejected for another piece, the proof of one forcing formula for the other;
* a piece check with the record string shifted by one record (so that the piece's blocking clauses are those of
  other supports) is rejected.
-/
import Erdos811.QA.Cert.P100
import Erdos811.QA.Cert.P101
import Erdos811.QA.Cert.P001
import Erdos811.QA.Cert.F0
import Erdos811.QA.Cert.F1

namespace Erdos811.QA.Tests

open Erdos811.QA Erdos811.QA.Cert

def flip100 : String := include_latin1 "../../data/qa/test/p100_flip.z"
def trunc100 : String := include_latin1 "../../data/qa/test/p100_trunc.z"

/-- One byte of the binary proof of piece 100 changed. -/
example : checkPiece recData 100 flip100 = false := by native_decide
/-- The first half of the binary proof of piece 100. -/
example : checkPiece recData 100 trunc100 = false := by native_decide
/-- The proof of piece 101 for piece 100, and conversely. -/
example : checkPiece recData 100 cert_p101 = false := by native_decide
example : checkPiece recData 101 cert_p100 = false := by native_decide
/-- The proof of the forcing formula 0 for formula 1, and conversely. -/
example : checkFb 1 cert_fb0 = false := by native_decide
example : checkFb 0 cert_fb1 = false := by native_decide
/-- Piece 1 (4,474 records) with the record string shifted by one record. -/
example : checkPiece (recData.drop 9).toString 1 cert_p001 = false := by native_decide
/-- The genuine checks, for comparison. -/
example : checkPiece recData 100 cert_p100 = true := by native_decide
example : checkPiece recData 1 cert_p001 = true := by native_decide

end Erdos811.QA.Tests
