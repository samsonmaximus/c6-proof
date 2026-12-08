/-
Lane L-LEANC5: definitions for the certificate inequality (Lemma C of `prover/frontier/C5/NOTES.md` §3)
in the form used by the Lean proof.

A colouring of `K₅` is `H : Fin 10 → Fin 5`, edges in the order `01,02,03,04,12,13,14,23,24,34`
(`pa k`, `pb k` are the ends of edge `k`, `pidx i j` the index of the edge `ij`).

The certificate is evaluated at the *standard sample* (vertices `0,1,2` the type, `3,4` the free
pair; root `0` and pairs `12`,`34` for the block "one"; `x = 0, u = 1, (v₁,v₂,v₃) = (2,3,4)` for the
balance term) and then summed over the 120 vertex permutations (`Vdef`). This is the same as
NOTES (*) up to the positive factor `120 · A`, `A = 120 · 2^40`:

  `Vdef H = 120 · A · (rb(H) − Σ_s ⟨Q_s, C̄_s(H)⟩ + Σ_O y_O a_O(H))`

with `Q_s = L_s L_sᵀ / 2^40` and `y = Y / 2^20` (the reduced certificate, see `Data.lean`).
Only `Vdef ≥ Λ₀` (checked in `Check.lean`) and the elementary properties used in `Average.lean`
matter for the proof; the identification with NOTES (*) is documentation.
-/
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Erdos811.General.C5.Data

open Finset

namespace Erdos811Gen.C5

/-! ### Parsing the data -/

/-- Parse a string of space-separated integers. -/
def parseInts (s : String) : Array Int :=
  (((s.splitOn " ").filter (· ≠ "")).map String.toInt!).toArray

def Larr0 : Array Int := parseInts Lstr0
def Larr1 : Array Int := parseInts Lstr1
def Larr2 : Array Int := parseInts Lstr2
def Larr3 : Array Int := parseInts Lstr3

/-- Rank (number of columns) of block `s`. -/
def rk : Fin 4 → ℕ
  | 0 => rk0 | 1 => rk1 | 2 => rk2 | 3 => rk3

/-- Entry `(i, k)` of the integer matrix `L_s` (blocks `aaa, aab, abc, one`). -/
def Lf (s : Fin 4) (i : Fin 125) (k : ℕ) : ℤ :=
  match s with
  | 0 => Larr0[i.val * rk0 + k]!
  | 1 => Larr1[i.val * rk1 + k]!
  | 2 => Larr2[i.val * rk2 + k]!
  | 3 => Larr3[i.val * rk3 + k]!

/-- The Gram matrix `G_s = L_s L_sᵀ` (so `Q_s = G_s / 2^40`). -/
def GL (s : Fin 4) (i j : Fin 125) : ℤ := ∑ k ∈ range (rk s), Lf s i k * Lf s j k

/-! ### Fast tables -/

theorem ofFn_getElem! {α : Type} [Inhabited α] {n : ℕ} (f : Fin n → α) (k : ℕ) (hk : k < n) :
    (Array.ofFn f)[k]! = f ⟨k, hk⟩ := by
  rw [getElem!_pos (Array.ofFn f) k (by simpa using hk), Array.getElem_ofFn]

def Garr0 : Array Int := Array.ofFn (n := 15625) fun t => GL 0 ⟨t / 125, by omega⟩ ⟨t % 125, by omega⟩
def Garr1 : Array Int := Array.ofFn (n := 15625) fun t => GL 1 ⟨t / 125, by omega⟩ ⟨t % 125, by omega⟩
def Garr2 : Array Int := Array.ofFn (n := 15625) fun t => GL 2 ⟨t / 125, by omega⟩ ⟨t % 125, by omega⟩
def Garr3 : Array Int := Array.ofFn (n := 15625) fun t => GL 3 ⟨t / 125, by omega⟩ ⟨t % 125, by omega⟩

/-- `GL` read from the precomputed tables. -/
def Gfast (s : Fin 4) (i j : Fin 125) : ℤ :=
  match s with
  | 0 => Garr0[i.val * 125 + j.val]!
  | 1 => Garr1[i.val * 125 + j.val]!
  | 2 => Garr2[i.val * 125 + j.val]!
  | 3 => Garr3[i.val * 125 + j.val]!

theorem idx_div (i j : Fin 125) : (⟨(i.val * 125 + j.val) / 125, by omega⟩ : Fin 125) = i := by
  ext; simp only; omega

theorem idx_mod (i j : Fin 125) : (⟨(i.val * 125 + j.val) % 125, by omega⟩ : Fin 125) = j := by
  ext; simp only; omega

theorem Gfast_eq (s : Fin 4) (i j : Fin 125) : Gfast s i j = GL s i j := by
  have hk : i.val * 125 + j.val < 15625 := by omega
  match s with
  | 0 => simp only [Gfast, Garr0]; rw [ofFn_getElem! _ _ hk, idx_div, idx_mod]
  | 1 => simp only [Gfast, Garr1]; rw [ofFn_getElem! _ _ hk, idx_div, idx_mod]
  | 2 => simp only [Gfast, Garr2]; rw [ofFn_getElem! _ _ hk, idx_div, idx_mod]
  | 3 => simp only [Gfast, Garr3]; rw [ofFn_getElem! _ _ hk, idx_div, idx_mod]

/-! ### Colour / vertex permutations of `Fin 5` -/

def permArr : Array (Array (Fin 5)) := ((List.permutations [0, 1, 2, 3, 4]).map List.toArray).toArray

/-- The 120 permutations of `Fin 5`, as functions. -/
def perm (i : Fin 120) (c : Fin 5) : Fin 5 := (permArr[i.val]!)[c.val]!

/-! ### Edges of `K₅` -/

/-- First end of edge `k` (edge order `01,02,03,04,12,13,14,23,24,34`). -/
def pa : Fin 10 → Fin 5
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 1 | 5 => 1 | 6 => 1 | 7 => 2 | 8 => 2 | 9 => 3

/-- Second end of edge `k`. -/
def pb : Fin 10 → Fin 5
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 2 | 5 => 3 | 6 => 4 | 7 => 3 | 8 => 4 | 9 => 4

/-- Index of the edge `ij` (`i ≠ j`; the value on the diagonal is irrelevant). -/
def pidx (i j : Fin 5) : Fin 10 :=
  ⟨((min i.val j.val) * (9 - min i.val j.val) / 2 + max i.val j.val - min i.val j.val - 1) % 10,
    Nat.mod_lt _ (by norm_num)⟩

/-- Vertex permutation `π` acting on a colouring of `K₅`: `(vact π H)(ij) = H(π i π j)`. -/
def vact (π : Fin 5 → Fin 5) (H : Fin 10 → Fin 5) : Fin 10 → Fin 5 :=
  fun k => H (pidx (π (pa k)) (π (pb k)))

/-! ### The terms of the certificate at the standard sample -/

/-- Flag index `25 a + 5 b + c`. -/
def fl (a b c : Fin 5) : Fin 125 := ⟨25 * a.val + 5 * b.val + c.val, by omega⟩

/-- The σ-blocks: the type `(c01, c02, c12) = (a, b, c)` selects block `aaa = 000`, `aab = 001`,
`abc = 012` or none. -/
def sig (G : Fin 4 → Fin 125 → Fin 125 → ℤ) (a b c : Fin 5) (f g : Fin 125) : ℤ :=
  if a = 0 ∧ b = 0 ∧ c = 0 then G 0 f g
  else if a = 0 ∧ b = 0 ∧ c = 1 then G 1 f g
  else if a = 0 ∧ b = 1 ∧ c = 2 then G 2 f g
  else 0

/-- One colour permutation `h` applied to the σ-block term at the standard sample (type `012`,
free vertices `3`, `4`). -/
def sigTerm (G : Fin 4 → Fin 125 → Fin 125 → ℤ) (h : Fin 5 → Fin 5)
    (a b c x1 x2 x3 y1 y2 y3 : Fin 5) : ℤ :=
  sig G (h a) (h b) (h c) (fl (h x1) (h x2) (h x3)) (fl (h y1) (h y2) (h y3))

/-- σ-blocks averaged over colour permutations. Arguments: `H01 H02 H12`, `H03 H13 H23`, `H04 H14 H24`. -/
def Kdef (G : Fin 4 → Fin 125 → Fin 125 → ℤ) (a b c x1 x2 x3 y1 y2 y3 : Fin 5) : ℤ :=
  ∑ i : Fin 120, sigTerm G (perm i) a b c x1 x2 x3 y1 y2 y3

/-- Block "one" averaged over colour permutations. Arguments: `H01 H02 H12`, `H03 H04 H34`. -/
def K1def (G : Fin 4 → Fin 125 → Fin 125 → ℤ) (a b c x y z : Fin 5) : ℤ :=
  ∑ i : Fin 120, G 3 (fl (perm i a) (perm i b) (perm i c)) (fl (perm i x) (perm i y) (perm i z))

/-- Is `(a, b, c)` one of the three types? -/
def isTy (a b c : Fin 5) : Prop := (a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 1) ∨ (a = 0 ∧ b = 1 ∧ c = 2)

instance (a b c : Fin 5) : Decidable (isTy a b c) := by unfold isTy; infer_instance

/-- Digit of `t` at place `m` (a power of 5). -/
def dg (t m : ℕ) : Fin 5 := ⟨t / m % 5, Nat.mod_lt _ (by norm_num)⟩

/-- For each type triple `t = 25 a + 5 b + c`, the permutations mapping it to a type. -/
def goodArr : Array (Finset (Fin 120)) :=
  Array.ofFn (n := 125) fun t =>
    univ.filter fun i => isTy (perm i (dg t.val 25)) (perm i (dg t.val 5)) (perm i (dg t.val 1))

/-- `Kdef` summed only over the permutations that can contribute. -/
def Kcomp (G : Fin 4 → Fin 125 → Fin 125 → ℤ) (a b c x1 x2 x3 y1 y2 y3 : Fin 5) : ℤ :=
  ∑ i ∈ goodArr[(fl a b c).val]!, sigTerm G (perm i) a b c x1 x2 x3 y1 y2 y3

def code9 (a b c x1 x2 x3 y1 y2 y3 : Fin 5) : ℕ :=
  a.val + 5 * b.val + 25 * c.val + 125 * x1.val + 625 * x2.val + 3125 * x3.val +
    15625 * y1.val + 78125 * y2.val + 390625 * y3.val

def Ktab : Array Int :=
  Array.ofFn (n := 1953125) fun t =>
    Kcomp Gfast (dg t 1) (dg t 5) (dg t 25) (dg t 125) (dg t 625) (dg t 3125) (dg t 15625)
      (dg t 78125) (dg t 390625)

def Kfast (a b c x1 x2 x3 y1 y2 y3 : Fin 5) : ℤ := Ktab[code9 a b c x1 x2 x3 y1 y2 y3]!

def code6 (a b c x y z : Fin 5) : ℕ :=
  a.val + 5 * b.val + 25 * c.val + 125 * x.val + 625 * y.val + 3125 * z.val

def K1tab : Array Int :=
  Array.ofFn (n := 15625) fun t =>
    K1def Gfast (dg t 1) (dg t 5) (dg t 25) (dg t 125) (dg t 625) (dg t 3125)

def K1fast (a b c x y z : Fin 5) : ℤ := K1tab[code6 a b c x y z]!

/-! ### Balance multipliers -/

def Ypairs : Array Int := parseInts Ystr

/-- Sparse table: value of the key with code `k` (restricted-growth keys only). -/
def YS : Array Int :=
  (List.range (Ypairs.size / 2)).foldl (fun a k => a.set! (Ypairs[2 * k]!).toNat (Ypairs[2 * k + 1]!))
    (Array.replicate 78125 0)

/-- Restricted-growth relabelling (colours renamed in order of first appearance), encoded in
base 5, little endian. -/
def rgsCode (s : List ℕ) : ℕ :=
  (s.foldl (fun (st : List ℕ × ℕ × ℕ) c =>
      let (seen, acc, pw) := st
      match seen.idxOf? c with
      | some j => (seen, acc + j * pw, pw * 5)
      | none => (seen ++ [c], acc + seen.length * pw, pw * 5)) ([], 0, 1)).2.1

def Yarr : Array Int :=
  Array.ofFn (n := 78125) fun t =>
    YS[rgsCode [t.val % 5, t.val / 5 % 5, t.val / 25 % 5, t.val / 125 % 5, t.val / 625 % 5,
      t.val / 3125 % 5, t.val / 15625 % 5]]!

def code7 (c t0 t1 t2 t3 t4 t5 : Fin 5) : ℕ :=
  c.val + 5 * t0.val + 25 * t1.val + 125 * t2.val + 625 * t3.val + 3125 * t4.val + 15625 * t5.val

/-- The balance multiplier `Y(c; t)` (scale `2^20`). -/
def Y7 (c t0 t1 t2 t3 t4 t5 : Fin 5) : ℤ := Yarr[code7 c t0 t1 t2 t3 t4 t5]!

/-! ### The standard-sample function `T` and its vertex symmetrisation `V` -/

/-- `rb` at the standard sample: the 5-cycle `0-1-2-3-4-0` is rainbow. -/
def rbP (H : Fin 10 → Fin 5) : Prop :=
  H 0 ≠ H 4 ∧ H 0 ≠ H 7 ∧ H 0 ≠ H 9 ∧ H 0 ≠ H 3 ∧ H 4 ≠ H 7 ∧ H 4 ≠ H 9 ∧ H 4 ≠ H 3 ∧
    H 7 ≠ H 9 ∧ H 7 ≠ H 3 ∧ H 9 ≠ H 3

instance (H : Fin 10 → Fin 5) : Decidable (rbP H) := by unfold rbP; infer_instance

def rb (H : Fin 10 → Fin 5) : ℤ := if rbP H then 1 else 0

/-- The balance term at the standard sample: `x = 0`, `u = 1`, `t` = colours of `02,03,04,23,24,34`. -/
def Bdef (c t0 t1 t2 t3 t4 t5 : Fin 5) : ℤ :=
  5 * Y7 c t0 t1 t2 t3 t4 t5 - ∑ c' : Fin 5, Y7 c' t0 t1 t2 t3 t4 t5

def bal (H : Fin 10 → Fin 5) : ℤ := Bdef (H 0) (H 1) (H 2) (H 3) (H 7) (H 8) (H 9)

def Btab : Array Int :=
  Array.ofFn (n := 78125) fun t =>
    Bdef (dg t 1) (dg t 5) (dg t 25) (dg t 125) (dg t 625) (dg t 3125) (dg t 15625)

def Bfast (c t0 t1 t2 t3 t4 t5 : Fin 5) : ℤ := Btab[code7 c t0 t1 t2 t3 t4 t5]!

def cA : ℤ := 120 * 2 ^ 40
def cC : ℤ := 24 * 2 ^ 20

def Tdef (H : Fin 10 → Fin 5) : ℤ :=
  cA * rb H - Kdef GL (H 0) (H 1) (H 4) (H 2) (H 5) (H 7) (H 3) (H 6) (H 8)
    - K1def GL (H 0) (H 1) (H 4) (H 2) (H 3) (H 9) + cC * bal H

def Tfast (H : Fin 10 → Fin 5) : ℤ :=
  cA * rb H - Kfast (H 0) (H 1) (H 4) (H 2) (H 5) (H 7) (H 3) (H 6) (H 8)
    - K1fast (H 0) (H 1) (H 4) (H 2) (H 3) (H 9) + cC * Bfast (H 0) (H 1) (H 2) (H 3) (H 7) (H 8) (H 9)

/-- Read a colouring stored in an array. -/
def rd (a : Array (Fin 5)) (k : Fin 10) : Fin 5 := a[k.val]!

def Vdef (H : Fin 10 → Fin 5) : ℤ := ∑ i : Fin 120, Tdef (vact (perm i) H)

/-- `Vdef` computed with the tables (the permuted colouring is stored in an array once). -/
def Vfast (H : Fin 10 → Fin 5) : ℤ := ∑ i : Fin 120, Tfast (rd (Array.ofFn (vact (perm i) H)))

/-! ### Restricted growth strings -/

/-- `rm H k = max_{j < k} (H j + 1)`: the number of colours used by `H 0, …, H (k-1)` if `H` is a
restricted growth string. -/
def rm (H : Fin 10 → Fin 5) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if h : k < 10 then max (rm H k) ((H ⟨k, h⟩).val + 1) else rm H k

/-- `H` is a restricted growth string. -/
def RGS (H : Fin 10 → Fin 5) : Prop := ∀ k : Fin 10, (H k).val ≤ rm H k.val

/-- Fast test (with fuel). -/
def rgsGo (H : Fin 10 → Fin 5) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, k, m => if h : k < 10 then decide ((H ⟨k, h⟩).val ≤ m) && rgsGo H f (k + 1) (max m ((H ⟨k, h⟩).val + 1))
      else true

/-- The colouring with `H 0 = 0` and `H 1, …, H 9` the base-5 digits of `t`. -/
def Hof (t : ℕ) : Fin 10 → Fin 5 :=
  let a : Array (Fin 5) := #[0, dg t 1, dg t 5, dg t 25, dg t 125, dg t 625, dg t 3125, dg t 15625,
    dg t 78125, dg t 390625]
  fun k => a[k.val]!

/-- The certified bound: `Vdef H ≥ Λ₀` for every `H`. `Λ₀ / (120 A) ≈ 0.0024998`. -/
def Λ₀ : ℤ := 39579288321600

def checkAt (t : ℕ) : Bool := !(rgsGo (Hof t) 10 0 0) || decide (Λ₀ ≤ Vfast (Hof t))

/-- `allBelow p n = true` iff `p k` for all `k < n`. -/
def allBelow (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => p k && allBelow p k

end Erdos811Gen.C5
