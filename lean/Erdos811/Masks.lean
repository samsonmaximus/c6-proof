/-
The 20 masks of split-compatibility (paper Definition 3.1), as a computable function.
No Mathlib: this file is imported by the checker.
-/

namespace Erdos811

/-- The ten 3-subsets of the colours that contain colour `0`. -/
def maskSets : List (List (Fin 6)) :=
  [[0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 3, 4],
   [0, 3, 5], [0, 4, 5]]

/-- Membership of a colour in the `m`-th 3-set. -/
def inB (m : Nat) (a : Fin 6) : Bool := (maskSets.getD m []).contains a

/-- The cell `(a, b)` lies in mask `m`: for `m < 10` the mask `B × B ∪ Bᶜ × Bᶜ`, for
`10 ≤ m < 20` the mask `B × Bᶜ ∪ Bᶜ × B`, with `B` the 3-set number `m % 10`. -/
def inMask (m : Nat) (a b : Fin 6) : Bool :=
  if m < 10 then inB m a == inB m b else inB (m - 10) a != inB (m - 10) b

/-- Paper §6.2, the *average word*: "`g_AW(σ,a) = [a = σ_1] + [a = σ_2]`.  Then
`G^{g_AW}_P(w) = agr(u,w) + agr(v,w)` and `Ḡ^{g_AW}_P = 2λ`." -/
def gAW (a b c : Fin 6) : Int := (if c = a then 1 else 0) + (if c = b then 1 else 0)

end Erdos811
