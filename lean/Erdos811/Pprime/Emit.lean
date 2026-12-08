/-
The emitter of the P′ pipeline (untrusted; no Mathlib).  For a cube of `reps` it lists the descriptors of
the clause families of L-PH's static encoder (`prover/lanes/LPH/indep.py`, function `cube`, copied to
`prover/lanes/LLEANP/indep.py`) in the mode of record, in the same order, without the (NF) family, and
writes the clauses that `build` makes of them.  Which descriptors are listed has no bearing on soundness
(`Erdos811/Pprime/Sound.lean`): the checker only uses the descriptors of an UNSAT core, read back from the
certificate.

Word positions (as in `indep.py`): `u`, `v`, the witnesses, then the coverage words cell by cell (cells of
`Q` in the order of `cd.Q`, colours in increasing order, skipping the two colours of the cell).  The word
index of a position is `0`, `1`, `2 + k`, `covIdx cd x c`.
-/
import Erdos811.Pprime.Clauses

namespace Erdos811.Pp

/-- The word indices of the cube, in position order. -/
def cubeWords (cd : CubeData) : List Nat :=
  [0, 1] ++ (List.range cd.wits.length).map (2 + ·) ++
    (cd.Q.zipIdx.flatMap fun ⟨ab, x⟩ =>
      (allCols.filter fun c => c ≠ ab.1 ∧ c ≠ ab.2).map fun c => covIdx cd x c)

/-- Bit mask of a list of colours. -/
def maskOf (l : List Nat) : Nat := l.foldl (fun acc c => acc ||| (1 <<< c)) 0

/-- All `s`-subsets of a list, in the order of `itertools.combinations`. -/
def combs {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | s + 1, x :: xs => (combs s xs).map (x :: ·) ++ combs (s + 1) xs

/-- The permutations of a list in lexicographic order of positions (the order of
`itertools.permutations`); `fuel` is the length. -/
def lexPerms : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | f + 1, l => l.flatMap fun x => (lexPerms f (l.erase x)).map (x :: ·)

/-- The descriptors of the cube in the mode of record (`indep.cube` with modes `rfcore`, `nonf` and
`puv` / `pcore`, `two` as recorded in `cd`), in `indep.py`'s order.  Calls `k` on each. -/
def forDescs (cd : CubeData) (k : PDesc → IO Unit) : IO Unit := do
  let ws := (cubeWords cd).toArray
  let m := ws.size
  let ncore := 2 + cd.wits.length
  let cols := List.range 6
  -- (S)
  for a in cols do
    for b in cols do k (.S a b)
  -- (M) for every pair, (H) for the pairs meeting the core
  for i in List.range m do
    for j in List.range m do
      if i < j then
        let wi := ws[i]!; let wj := ws[j]!
        for a in cols do
          k (.Mr wi wj a); k (.Mc wi wj a)
        if i < ncore then
          for s in [1, 2, 3, 4, 5] do
            for A in (combs s cols).filter (fun A => A.contains 0) do
              for C in combs s cols do
                let am := maskOf A; let cm := maskOf C
                for a in cols do
                  for b in cols do
                    if A.contains a ∧ ¬ C.contains b then k (.H wi wj am cm (6 * a + b) 0)
                for a in cols do
                  for b in cols do
                    if ¬ A.contains a ∧ C.contains b then k (.H wi wj am cm (6 * a + b) 1)
  -- (RF) for the triples meeting the core
  let perms := lexPerms 6 cols
  for i in List.range m do
    for j in List.range m do
      for l in List.range m do
        if i < j ∧ j < l ∧ i < ncore then
          for p in perms do
            let n := p.foldr (fun d acc => d + 6 * acc) 0
            k (.RF ws[i]! ws[j]! ws[l]! n)
  -- (V)
  for kk in List.range cd.wits.length do
    k (.V kk 0); k (.V kk 1)
  -- (R)
  for x in List.range cd.Q.length do
    for i in List.range m do
      k (.R1 x ws[i]!)
      for c in cols do
        for d in cols do
          if c < d then k (.R2 x ws[i]! c d)
    k (.Ru x); k (.Rv x)
    for i in List.range m do
      for j in List.range m do
        if i < j then
          for c in cols do
            for d in cols do k (.Rq x ws[i]! ws[j]! c d)
  -- (C)
  for ⟨ab, x⟩ in cd.Q.zipIdx do
    for c in allCols do
      if c ≠ ab.1 ∧ c ≠ ab.2 then k (.C x c.val)
  -- (T): every word other than u, v; not the witnesses when there are two
  for w in List.range m do
    if 2 ≤ w ∧ (w ≥ ncore ∨ ncore = 3) then
      let ww := ws[w]!
      for a in cols do
        for b in cols do
          for c in cols do
            k (.Tp ww a b c 0); k (.Tp ww a b c 1); k (.Tp ww a b c 2)
      for a in cols do
        for b in cols do
          k (.Tx ww a b 0); k (.Tx ww a b 1); k (.Tx ww a b 2)
      for x in List.range cd.Q.length do
        for c in cols do k (.Tr x ww c)
  -- (SC) for the pairs with u or v (puv), or with a core word (pcore)
  for i in List.range m do
    for j in List.range m do
      if i < j ∧ (if cd.mode = 1 then i < ncore else i < 2) then
        let wi := ws[i]!; let wj := ws[j]!
        for B in List.range 10 do
          for s in [B, B + 10] do
            for a in cols do
              for b in cols do
                if inMask s (col a) (col b) = false then k (.Es wi wj s a b)
        if cd.two then
          for t in List.range 10 do k (.Et wi wj t)
        else k (.Ea wi wj)

/-- Writes the clauses (without header) and the descriptors of the cube; returns the largest variable
and the number of clauses. -/
def emitCube (cd : CubeData) (bodyPath descPath : String) : IO (Nat × Nat) := do
  let hb ← IO.FS.Handle.mk bodyPath .write
  let hd ← IO.FS.Handle.mk descPath .write
  let st ← IO.mkRef ((0 : Nat), (0 : Nat))
  forDescs cd fun d => do
    match build cd d with
    | some c =>
      hb.putStr (" ".intercalate (c.map toString) ++ " 0\n")
      hd.putStr (" ".intercalate (d.toNats.map toString) ++ "\n")
      st.modify fun (nv, nc) => (c.foldl (fun acc i => max acc i.natAbs) nv, nc + 1)
    | none => throw (IO.userError s!"descriptor without clause: {repr d}")
  hb.flush; hd.flush
  st.get

end Erdos811.Pp
