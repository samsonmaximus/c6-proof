/-
A decoder of raw DEFLATE streams (RFC 1951; the format of `zlib.compressobj(9, DEFLATED, -15)`), after
Mark Adler's `puff.c` (lane L-LEAN-QA).  The LRAT proofs of class (a) are stored deflated in `data/lrat/`
(their binary LRAT is about 20 times larger).  No Mathlib; precompiled.

Nothing about this decoder is trusted: the checker is applied to whatever bytes it returns, and the
soundness theorem of `verifyBinZ` (`Erdos811/QA/Core.lean`) holds for every byte array.  A wrong decoder
can only make a check fail.
-/
namespace Erdos811.QA.Inflate

/-- A canonical Huffman code: the number of codes of each length `0..15` and the symbols ordered by
(length, symbol). -/
structure Huff where
  count : Array Nat
  sym : Array Nat

def mkHuff (lens : Array Nat) : Huff :=
  let count := lens.foldl (fun c l => c.modify l (· + 1)) (Array.replicate 16 0)
  let sym := ((List.range 15).flatMap fun l =>
    (List.range lens.size).filter fun i => lens[i]?.getD 0 == l + 1).toArray
  ⟨count, sym⟩

/-- Bit `pos` of the stream (least significant bit of each byte first). -/
@[inline] def bit (b : ByteArray) (pos : Nat) : Nat := ((b.get! (pos / 8)).toNat >>> (pos % 8)) &&& 1

/-- `n` bits from `pos`, least significant first. -/
def bits (b : ByteArray) (pos n : Nat) : Nat × Nat :=
  (List.range n).foldl (fun (acc : Nat × Nat) i => (acc.1 ||| (bit b (pos + i) <<< i), acc.2 + 1)) (0, pos)

/-- Decode one symbol (`puff.c`, `decode`). -/
def decodeSym (h : Huff) (b : ByteArray) (pos : Nat) : Nat × Nat := Id.run do
  let mut code := 0
  let mut first := 0
  let mut index := 0
  let mut p := pos
  for len in [1:16] do
    code := code ||| bit b p
    p := p + 1
    let count := h.count[len]?.getD 0
    if code < first + count then
      return (h.sym[index + (code - first)]?.getD 0, p)
    index := index + count
    first := (first + count) <<< 1
    code := code <<< 1
  return (0, p)

def lenBase : Array Nat := #[3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99,
  115, 131, 163, 195, 227, 258]
def lenExtra : Array Nat := #[0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0]
def distBase : Array Nat := #[1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025,
  1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577]
def distExtra : Array Nat := #[0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12,
  12, 13, 13]

/-- Copy `len` bytes from `dist` back. -/
def copyBack (out : ByteArray) (dist len : Nat) : ByteArray := Id.run do
  let mut o := out
  for _ in [0:len] do
    o := o.push (o.get! (o.size - dist))
  return o

/-- The symbols of one compressed block, up to the end-of-block symbol. -/
partial def codes (lh dh : Huff) (b : ByteArray) (pos : Nat) (out : ByteArray) : ByteArray × Nat :=
  if pos ≥ 8 * b.size then (out, pos) else
  let (s, pos) := decodeSym lh b pos
  if s < 256 then codes lh dh b pos (out.push s.toUInt8)
  else if s == 256 then (out, pos)
  else
    let i := s - 257
    let (e, pos) := bits b pos (lenExtra[i]?.getD 0)
    let len := lenBase[i]?.getD 0 + e
    let (d, pos) := decodeSym dh b pos
    let (e2, pos) := bits b pos (distExtra[d]?.getD 0)
    let dist := distBase[d]?.getD 1 + e2
    codes lh dh b pos (copyBack out dist len)

def fixedLit : Huff := mkHuff ((List.range 288).toArray.map fun i =>
  if i < 144 then 8 else if i < 256 then 9 else if i < 280 then 7 else 8)
def fixedDist : Huff := mkHuff (Array.replicate 30 5)

def clOrder : Array Nat := #[16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]

/-- The code lengths of a dynamic block. -/
partial def readLens (ch : Huff) (b : ByteArray) (pos total : Nat) (acc : Array Nat) : Array Nat × Nat :=
  if acc.size ≥ total ∨ pos ≥ 8 * b.size then (acc, pos) else
  let (s, pos) := decodeSym ch b pos
  if s < 16 then readLens ch b pos total (acc.push s)
  else if s == 16 then
    let (r, pos) := bits b pos 2
    readLens ch b pos total (acc ++ Array.replicate (3 + r) (acc.back?.getD 0))
  else if s == 17 then
    let (r, pos) := bits b pos 3
    readLens ch b pos total (acc ++ Array.replicate (3 + r) 0)
  else
    let (r, pos) := bits b pos 7
    readLens ch b pos total (acc ++ Array.replicate (11 + r) 0)

/-- All blocks from bit `pos`. -/
partial def blocks (b : ByteArray) (pos : Nat) (out : ByteArray) : ByteArray :=
  if pos ≥ 8 * b.size then out else
  let (last, pos) := bits b pos 1
  let (ty, pos) := bits b pos 2
  let (out, pos) :=
    if ty == 0 then
      let q := (pos + 7) / 8
      let n := (b.get! q).toNat + 256 * (b.get! (q + 1)).toNat
      (out ++ b.extract (q + 4) (q + 4 + n), 8 * (q + 4 + n))
    else if ty == 1 then codes fixedLit fixedDist b pos out
    else
      let (nlen, pos) := bits b pos 5
      let (ndist, pos) := bits b pos 5
      let (ncode, pos) := bits b pos 4
      let (cl, pos) := (List.range (ncode + 4)).foldl (fun (acc : Array Nat × Nat) i =>
        let (v, p) := bits b acc.2 3
        (acc.1.set! (clOrder[i]?.getD 0) v, p)) (Array.replicate 19 0, pos)
      let (lens, pos) := readLens (mkHuff cl) b pos (nlen + 257 + ndist + 1) #[]
      codes (mkHuff (lens.extract 0 (nlen + 257))) (mkHuff (lens.extract (nlen + 257) lens.size)) b pos out
  if last == 1 then out else blocks b pos out

/-- The bytes of a raw DEFLATE stream. -/
def inflate (b : ByteArray) : ByteArray := blocks b 0 ByteArray.empty

end Erdos811.QA.Inflate
