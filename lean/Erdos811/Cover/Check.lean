/-
Covers by regions (paper §5.7 "Covers by regions"; Proposition 7.1; lane L-SND, `CLOSURES.md`
§1.1 (COVER), §6.1–6.2), computable part.  No Mathlib: the modules with the `native_decide` runs
import only this file, the engine and the row-dichotomy checker.  The meaning is in
`Erdos811/Cover/Sound.lean`.

A *cover* of a single support `S` (the mask `m`) under a *context* `Ctx` (a list of hypotheses on
the table, e.g. the threshold `t ≤ 2.04λ`) by regions `H₁, …, H_p` (the hypothesis lists of
certificates) is checked by the *order method*, purely combinatorially:

* `perms6`: the `720` orders of the six colours (lists without repetition; `L.idxOf x` is the
  rank of the colour `x`, rank `0` the largest diagonal entry);
* `stabList m`: the elements `γ = (ρ, e)` of `Γ` (a colour permutation `ρ`, given by the list of
  its values, and a transposition flag `e`) with `γ S = S`, `γ` acting on cells by `actC`;
* `holdsIn L ρ e Ctx h`: the hypothesis `h` of a region, moved by `γ`, holds for every table whose
  diagonal is ordered by `L` and which satisfies `Ctx`: either `h` is an order hypothesis
  `D(i,i) ≥ D(j,j)` and `ρ i` comes before `ρ j` in `L`, or the image of `h` under `γ` is (as a
  linear form, coefficient by coefficient: `imgOk`) a hypothesis of `Ctx` with a larger or equal
  constant;
* `coverOk m Ctx regs`: for every order `L` some `γ` and some region have all their hypotheses
  holding in this sense.

Soundness (`Cover/Sound.lean`): a table `D` with support `S` satisfying `Ctx` has an order `L`
of its diagonal (sort the colours by `D(a,a)`); then the region found for `L` contains the table
`D ∘ γ`, which is the table of the pair `γ⁻¹(u, v)` (Lemma 4.5).

* `negOk h₁ h₂`: `h₂` is the opposite of `h₁` (coefficients negated, constant at most the
  negated one), so every table satisfies `h₁` or `h₂` (a *split* of a region).
-/
import Erdos811.RowDich.Check

namespace Erdos811.Cover

open Erdos811.Engine Erdos811.Census

/-- All words of length `n` over the six colours. -/
def allWords : Nat → List (List Col)
  | 0 => [[]]
  | n + 1 => (allWords n).flatMap fun w => (List.finRange 6).map fun c => c :: w

/-- The list `ρ`, read as the function `x ↦ ρ[x]` of colours, is injective. -/
def injOk (ρ : List Col) : Bool :=
  (List.finRange 6).all fun x => (List.finRange 6).all fun y =>
    (ρ.getD x.val 0 == ρ.getD y.val 0) == (x == y)

/-- The `720` orders (= permutations) of the colours. -/
def perms6 : List (List Col) := (allWords 6).filter injOk

/-- The action of `(ρ, e)` on a cell. -/
def actC (ρ : List Col) (e : Bool) (s : Col × Col) : Col × Col :=
  if e then (ρ.getD s.2.val 0, ρ.getD s.1.val 0) else (ρ.getD s.1.val 0, ρ.getD s.2.val 0)

/-- The `36` cells. -/
def allCells : List (Col × Col) :=
  (List.finRange 6).flatMap fun a => (List.finRange 6).map fun b => (a, b)

/-- `(ρ, e)` maps the support of mask `m` to itself. -/
def fixesOk (m : Nat) (ρ : List Col) (e : Bool) : Bool :=
  allCells.all fun s =>
    m.testBit (6 * (actC ρ e s).1.val + (actC ρ e s).2.val) == m.testBit (6 * s.1.val + s.2.val)

/-- The stabiliser of the support of mask `m` in `Γ`. -/
def stabList (m : Nat) : List (List Col × Bool) :=
  (perms6.flatMap fun ρ => [(ρ, false), (ρ, true)]).filter fun g => fixesOk m g.1 g.2

/-- The coefficient of the cell `t` in the linear form `∑ c · D(f(s))` of the list `l`. -/
def coefAt (l : List ((Col × Col) × Int)) (f : Col × Col → Col × Col) (t : Col × Col) : Int :=
  (l.map fun e => if f e.1 = t then e.2 else 0).sum

/-- The image of the hypothesis `h` under `(ρ, e)` is the hypothesis `c` of the context, as a
linear form, with a constant at least that of `h`. -/
def imgOk (ρ : List Col) (e : Bool) (h c : TableHyp) : Bool :=
  decide (h.2 ≤ c.2) && allCells.all fun t => coefAt h.1 (actC ρ e) t == coefAt c.1 id t

/-- The order pair of an order hypothesis `D(i,i) - D(j,j) ≥ 0` (`diagHyp`). -/
def diagOf (h : TableHyp) : Option (Col × Col) :=
  match h.1 with
  | [(p, _), (q, _)] => if h = diagHyp (p.1, q.1) then some (p.1, q.1) else none
  | _ => none

/-- The hypothesis `h`, moved by `(ρ, e)`, holds for every table with the diagonal ordered by `L`
that satisfies the context. -/
def holdsIn (L ρ : List Col) (e : Bool) (Ctx : List TableHyp) (h : TableHyp) : Bool :=
  (match diagOf h with
   | some p => decide (L.idxOf (ρ.getD p.1.val 0) ≤ L.idxOf (ρ.getD p.2.val 0))
   | none => false)
  || Ctx.any (imgOk ρ e h)

/-- **The cover check** (order method): for every order of the diagonal some element of the
stabiliser and some region have all hypotheses holding. -/
def coverOk (m : Nat) (Ctx : List TableHyp) (regs : List (List TableHyp)) : Bool :=
  let G := stabList m
  perms6.all fun L => G.any fun g => regs.any fun H => H.all (holdsIn L g.1 g.2 Ctx)

/-- The six averaging instances of one region (colours `a = 0, …, 5` of the coverage word). -/
def checkAvgAll (jsons lrats : Col → String) (S : List (Col × Col)) (H : List TableHyp)
    (σ : Col × Col) (g : Col → Col → Col → Int) (kn kd c : Int) (R C : List Int) (d : Nat) : Bool :=
  (List.finRange 6).all fun a => checkCertAvg (jsons a) (lrats a) S H σ a g kn kd c R C d

/-- The threshold `-50 t ≥ -102 λ` (`t ≤ 2.04 λ`), the context of the low regions. -/
def thrLo : TableHyp := thrHyp (-50, -102)

/-- `h₂` is the opposite of `h₁`: every table satisfies one of them. -/
def negOk (h₁ h₂ : TableHyp) : Bool :=
  decide (h₂.2 ≤ -h₁.2) && allCells.all fun t => coefAt h₂.1 id t == -coefAt h₁.1 id t

end Erdos811.Cover
