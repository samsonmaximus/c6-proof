/-
Negative tests of the cover checker with quantities (`Erdos811/Cover/QCheck.lean`) and of the region
certificates of lane L-LEAN-QR, by `#guard` (evaluated; no axioms added).  The drop-one-region tests of
all 51 covers are in `Drops.lean`.
-/
import Erdos811.Cover.QCheck
import Erdos811.LratZ
import Erdos811.Cert.ClassAQR.R0
import Erdos811.Cert.ClassAQR.R7
import Erdos811.Cert.ClassAQR.R51

open Erdos811.Engine Erdos811.Census Erdos811.Cover Erdos811.Cert.ClassAQR

namespace Erdos811.Cert.ClassAQR.Test

-- the enumerations
#guard (permsF 5 (List.range 5)).length = 120
#guard (permsF 7 (List.range 7)).length = 5040
#guard ((permsF 4 (List.range 4)).map fun L => L.mergeSort (· ≤ ·)).all (· == [0, 1, 2, 3])
#guard (stabList 34629009801).length = 4      -- residue 0 (as qr_list.py)
#guard (stabList 35738665202).length = 2      -- residue 7
#guard (stabList 35721073150).length = 12     -- residue 51

-- the covers of record are accepted (the same runs as the `native_decide` theorems)
#guard qcoverOk 34629009801 Q_r0 St_r0 [(H_r0_0, C_r0_0)]
#guard qcoverOk 35721073150 Q_r51 St_r51 [(H_r51_0, C_r51_0), (H_r51_1, C_r51_1), (H_r51_2, C_r51_2)]

-- residue 0: `D(4,4) ≥ D(0,0)` holds on all of 𝒟(S) (4 is pinned: column 4 is `{(4,4)}`); the
-- certificate of record is accepted, one with the column multiplier of colour 0 left out is not
#guard hcertOk 34629009801 [] ([((4, 4), 1), ((0, 0), -1)], 0) ⟨0, 0, 0, 1, [0, 0, 0, 0, 0, 0], [-1, 0, 0, 0, 1, 0]⟩
#guard !hcertOk 34629009801 [] ([((4, 4), 1), ((0, 0), -1)], 0) ⟨0, 0, 0, 1, [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0]⟩
-- the opposite hypothesis `D(0,0) ≥ D(4,4)` has no such certificate (it fails on 𝒟(S))
#guard !hcertOk 34629009801 [] ([((0, 0), 1), ((4, 4), -1)], 0) ⟨0, 0, 0, 1, [0, 0, 0, 0, 0, 0], [1, 0, 0, 0, -1, 0]⟩
-- a constant that the multipliers do not reach, and multiplier lists of the wrong length
#guard !hcertOk 34629009801 [] ([((4, 4), 1), ((0, 0), -1)], 1) ⟨0, 0, 0, 1, [0, 0, 0, 0, 0, 0], [-1, 0, 0, 0, 1, 0]⟩
#guard !hcertOk 34629009801 [] ([((4, 4), 1), ((0, 0), -1)], 0) ⟨0, 0, 0, 1, [0, 0, 0, 0, 0, 0, 5], [-1, 0, 0, 0, 1, 0]⟩
-- residue 0 without the certificates is rejected (no hypothesis may be skipped)
#guard !qcoverOk 34629009801 Q_r0 St_r0 [(H_r0_0, C_r0_0.tail)]

-- residue 7: the strict relations are needed, and reversed ones are rejected
def St7rev : List SCert := St_r7.map fun z => { z with a := z.b, b := z.a }
#guard qcoverOk 35738665202 Q_r7 St_r7
  [(H_r7_0, C_r7_0), (H_r7_1, C_r7_1), (H_r7_2, C_r7_2), (H_r7_3, C_r7_3), (H_r7_4, C_r7_4), (H_r7_5, C_r7_5)]
#guard !qcoverOk 35738665202 Q_r7 []
  [(H_r7_0, C_r7_0), (H_r7_1, C_r7_1), (H_r7_2, C_r7_2), (H_r7_3, C_r7_3), (H_r7_4, C_r7_4), (H_r7_5, C_r7_5)]
#guard !qcoverOk 35738665202 Q_r7 St7rev
  [(H_r7_0, C_r7_0), (H_r7_1, C_r7_1), (H_r7_2, C_r7_2), (H_r7_3, C_r7_3), (H_r7_4, C_r7_4), (H_r7_5, C_r7_5)]
-- residue 7: the two halves of the split `D(0,4) ≤ D(4,4)` / `D(4,4) ≤ D(0,4)` are both needed
#guard !qcoverOk 35738665202 Q_r7 St_r7
  [(H_r7_0, C_r7_0), (H_r7_1, C_r7_1), (H_r7_2, C_r7_2), (H_r7_3, C_r7_3), (H_r7_4, C_r7_4)]
#guard !qcoverOk 35738665202 Q_r7 St_r7
  [(H_r7_0, C_r7_0), (H_r7_1, C_r7_1), (H_r7_2, C_r7_2), (H_r7_3, C_r7_3), (H_r7_5, C_r7_5)]

-- residue 51 (closed by the three "sum" regions; L-SND needed its LP search here): the
-- certificates may not claim that an order hypothesis always holds, and a quantity list that is not
-- closed under the stabiliser (or does not match the hypotheses) is rejected
def C51c0 : List HCert := C_r51_0.map fun z => { z with c := 0 }
#guard !qcoverOk 35721073150 Q_r51 St_r51 [(H_r51_0, C51c0), (H_r51_1, C_r51_1), (H_r51_2, C_r51_2)]
#guard !qcoverOk 35721073150 (Q_r51.set 0 [((0, 3), 1)]) St_r51
  [(H_r51_0, C_r51_0), (H_r51_1, C_r51_1), (H_r51_2, C_r51_2)]
#guard !qcoverOk 35721073150 (Q_r51.take 4) St_r51
  [(H_r51_0, C_r51_0), (H_r51_1, C_r51_1), (H_r51_2, C_r51_2)]

-- the region certificate: accepted as recorded; rejected with a changed byte of the proof, a
-- truncated proof, a hypothesis left out, another support
def flip (s : String) (i : Nat) : String :=
  String.ofList (s.toList.set i (if s.toList.getD i 'x' == 'x' then 'y' else 'x'))
#guard checkCertH js_r0_0 (LratZ.decodeLratZ lz_r0_0) (cellsOfMask 34629009801) H_r0_0 6
#guard !checkCertH js_r0_0 (LratZ.decodeLratZ (flip lz_r0_0 20000)) (cellsOfMask 34629009801) H_r0_0 6
#guard !checkCertH js_r0_0 (LratZ.decodeLratZ (String.ofList (lz_r0_0.toList.take 30000)))
  (cellsOfMask 34629009801) H_r0_0 6
#guard !checkCertH js_r0_0 (LratZ.decodeLratZ lz_r0_0) (cellsOfMask 34629009801) H_r0_0.tail 6
#guard !checkCertH js_r0_0 (LratZ.decodeLratZ lz_r0_0) (cellsOfMask 35738665202) H_r0_0 6

end Erdos811.Cert.ClassAQR.Test
