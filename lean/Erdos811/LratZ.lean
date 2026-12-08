/-
A compact printable encoding of text LRAT proofs (lane L-LEAN-G), to keep the `.olean` files of the
cube batches small: `include_str` copies a proof into the `.olean`, and the class (b) batches have
about 10–15 GB of LRAT text.  `lean/scripts/lratz.c` writes the encoding; `decodeLratZ` expands it
back to LRAT text (about 2.3 times larger).  Nothing about the decoder is trusted: `checkCubesZ`
is by definition `checkCubes` applied to the decoded text, whose LRAT proof the verified checker
of Lean core then checks; a wrong decoder can only make the check fail.  No Mathlib; compiled to
native code (`precompileModules`, library `Erdos811Zip` of `lakefile.toml`).

Format, per line of the LRAT text: `zz(id - previous id)`; for an addition `nlits + 1`, `zz(lit)`…,
`nhints`, `zz(id - hint)`…; for a deletion `0`, `nids`, `zz(x₁ - id)`, `zz(x₂ - x₁)`, ….  `zz` is the
zig-zag map `ℤ → ℕ`; numbers are written in base 47, least significant digit first, with the bytes
79..125 for a digit that is continued and 32..78 for the last digit.
-/
import Erdos811.Engine.Cube

namespace Erdos811.LratZ

open Erdos811.Engine

/-- One number at byte `i`. -/
partial def readNum (b : ByteArray) (i acc mul : Nat) : Nat × Nat :=
  if i < b.size then
    let x := (b.get! i).toNat
    if x ≥ 79 then readNum b (i + 1) (acc + (x - 79) * mul) (mul * 47)
    else (acc + (x - 32) * mul, i + 1)
  else (acc, i)

/-- The inverse of the zig-zag map. -/
@[inline] def unzz (n : Nat) : Int := if n % 2 = 0 then ((n / 2 : Nat) : Int) else -((n / 2 : Nat) : Int) - 1

/-- `k` hints `id - unzz z`, each written after a space. -/
partial def hints (b : ByteArray) (i k : Nat) (id : Int) (out : String) : String × Nat :=
  if k = 0 then (out, i) else
    let (z, i) := readNum b i 0 1
    hints b i (k - 1) id (out ++ " " ++ toString (id - unzz z))

/-- `k` literals `unzz z`. -/
partial def lits (b : ByteArray) (i k : Nat) (out : String) : String × Nat :=
  if k = 0 then (out, i) else
    let (z, i) := readNum b i 0 1
    lits b i (k - 1) (out ++ " " ++ toString (unzz z))

/-- `k` deleted identifiers, differences of consecutive ones. -/
partial def dels (b : ByteArray) (i k : Nat) (q : Int) (out : String) : String × Nat :=
  if k = 0 then (out, i) else
    let (z, i) := readNum b i 0 1
    let x := q + unzz z
    dels b i (k - 1) x (out ++ " " ++ toString x)

partial def go (b : ByteArray) (i : Nat) (id : Int) (out : String) : String :=
  if i < b.size then
    let (dz, i) := readNum b i 0 1
    let id := id + unzz dz
    let (h, i) := readNum b i 0 1
    if h = 0 then
      let (k, i) := readNum b i 0 1
      let (out, i) := dels b i k id (out ++ toString id ++ " d")
      go b i id (out ++ " 0\n")
    else
      let (out, i) := lits b i (h - 1) (out ++ toString id)
      let (k, i) := readNum b i 0 1
      let (out, i) := hints b i k id (out ++ " 0")
      go b i id (out ++ " 0\n")
  else out

/-- The LRAT text of an encoded proof. -/
def decodeLratZ (s : String) : String := go s.toUTF8 0 0 ""

/-- The checker for a batch of cubes with an encoded LRAT proof: `checkCubes` on the decoded text. -/
def checkCubesZ (json lratz : String) (cubes : List Cube) (d : Nat) : Bool :=
  checkCubes json (decodeLratZ lratz) cubes d

end Erdos811.LratZ
