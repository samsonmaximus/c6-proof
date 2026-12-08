/-
The record string `data/qa/records.txt` (written by `scripts/mk_data.py` from the L-QA data, md5 in
`data/qa/MD5SUMS`): 737,157 records of 9 characters, sorted by piece.  No Mathlib; not precompiled (the
string is only data).
-/
namespace Erdos811.QA

/-- The 737,157 records of the non-forcing part (format: `Erdos811/QA/Pieces.lean`, `decodeRecAt`). -/
def recData : String := include_str "../../data/qa/records.txt"

end Erdos811.QA
