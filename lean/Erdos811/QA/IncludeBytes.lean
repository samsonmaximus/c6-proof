/-
`include_latin1 "path"`: the bytes of a file (relative to the source file, as `include_str`) as a string with one
character per byte (byte `b` becomes the character `U+00b`; `latin1Bytes` maps it back).  Used for the deflated
LRAT proofs in `data/qa/lrat/`.  No Mathlib.  Untrusted: the string is only data given to the checker.
-/
import Lean

namespace Erdos811.QA

open Lean Elab Term in
elab "include_latin1 " p:str : term => do
  let ctx ← readThe Lean.Core.Context
  let some srcDir := (System.FilePath.mk ctx.fileName).parent
    | throwError "cannot compute parent directory of `{ctx.fileName}`"
  let bytes ← IO.FS.readBinFile (srcDir / p.getString)
  return mkStrLit (String.ofList (bytes.toList.map fun b => Char.ofNat b.toNat))

end Erdos811.QA
