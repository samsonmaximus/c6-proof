/-
Forced rainbow triangles (copied verbatim, for use in `lean/`, from lane L-FRAME's standalone project:
`lean_gen/Erdos811Gen/Triangle.lean` (`sum_rot`, `sum_ne_const`, `exists_rainbow_triangle`) and
`lean_gen/Erdos811Gen/Split.lean` (`card_colour_set`); copied by lane L-LEANFAM).

Every balanced `m`-colouring of `K_{m d + 1}` with `m ≥ 3`, `d ≥ 1` contains a triangle with three distinct
colours.

Proof (double counting). Call `(x; y, z)` a *cherry* if `x, y, z` are distinct and the edges `xy`, `xz`
have different colours. Fixing `x` and `y`, balance gives exactly `(m - 1) d` vertices `z` (the neighbours of
`x` whose colour differs from that of `xy`), so there are `n (n - 1) (m - 1) d` cherries. A triangle that
is not rainbow is the centre-set of at most two of its three cherries (up to the order of the two leaves),
so without rainbow triangles `3 n (n-1) (m-1) d ≤ 2 n (n-1) (n-2)`, i.e. `3 (m-1) d ≤ 2 (m d - 1)`,
i.e. `(m - 3) d + 2 ≤ 0`: impossible.
-/
import Erdos811.General.Basic

open Finset SimpleGraph

namespace Erdos811Gen

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- In a balanced colouring, a vertex has exactly `#B * d` neighbours whose colour lies in `B`. -/
theorem card_colour_set {m d : ℕ} {χ : TopEdgeLabeling V (Fin m)} (hχ : Balanced d χ) (v : V)
    (B : Finset (Fin m)) : #{w : V | ∃ h : v ≠ w, χ.get v w h ∈ B} = #B * d := by
  rw [balanced_iff_card] at hχ
  have : ({w : V | ∃ h : v ≠ w, χ.get v w h ∈ B} : Finset V) =
      B.biUnion fun c => ({w : V | ∃ h : v ≠ w, χ.get v w h = c} : Finset V) := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    constructor
    · rintro ⟨h, hc⟩
      exact ⟨_, hc, h, rfl⟩
    · rintro ⟨c, hc, h, rfl⟩
      exact ⟨h, hc⟩
  rw [this, card_biUnion]
  · simp only [hχ, sum_const, smul_eq_mul]
  · intro c _ c' _ hcc
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w hw hw'
    simp only [mem_filter, mem_univ, true_and] at hw hw'
    obtain ⟨h1, rfl⟩ := hw
    obtain ⟨h2, rfl⟩ := hw'
    exact hcc rfl

/-- Rotating the three summation variables does not change a triple sum. -/
theorem sum_rot (F : V → V → V → ℕ) :
    ∑ x, ∑ y, ∑ z, F y z x = ∑ x, ∑ y, ∑ z, F x y z := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]

/-- `∑_y [x ≠ y] k = (n - 1) k`. -/
theorem sum_ne_const (x : V) (k : ℕ) :
    ∑ y, (if x ≠ y then k else 0) = (Fintype.card V - 1) * k := by
  rw [← Finset.sum_filter, sum_const, smul_eq_mul]
  congr 1
  have : (univ.filter fun y => x ≠ y) = univ.erase x := by
    ext y; simp [eq_comm]
  rw [this, card_erase_of_mem (mem_univ x), card_univ]

/-- **Forced rainbow triangle.** For `m ≥ 3` and `d ≥ 1`, every balanced `m`-colouring of the complete graph
on `m d + 1` vertices contains a rainbow triangle. -/
theorem exists_rainbow_triangle {m d : ℕ} (hm : 3 ≤ m) (hd : 1 ≤ d) {χ : TopEdgeLabeling V (Fin m)}
    (hχ : Balanced d χ) (hV : Fintype.card V = m * d + 1) :
    ∃ (x y z : V) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z),
      χ.get x y hxy ≠ χ.get y z hyz ∧ χ.get y z hyz ≠ χ.get x z hxz ∧
        χ.get x y hxy ≠ χ.get x z hxz := by
  by_contra hno
  set n := Fintype.card V with hn
  let col : V → V → Option (Fin m) := fun x y => if h : x ≠ y then some (χ.get x y h) else none
  have col_eq : ∀ x y (h : x ≠ y), col x y = some (χ.get x y h) := fun x y h => dif_pos h
  let g : V → V → V → ℕ := fun x y z => if x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ col x y ≠ col x z then 1 else 0
  let D : V → V → V → ℕ := fun x y z => if x ≠ y ∧ x ≠ z ∧ y ≠ z then 1 else 0
  -- cherries with centre `x` and first leaf `y`
  have hrow : ∀ x y, ∑ z, g x y z = if x ≠ y then (m - 1) * d else 0 := by
    intro x y
    by_cases hxy : x = y
    · simp [g, hxy]
    · simp only [g, hxy, ne_eq, not_false_eq_true, true_and, if_true]
      rw [← Finset.sum_filter, sum_const, smul_eq_mul, mul_one]
      have hset : (univ.filter fun z => ¬x = z ∧ ¬y = z ∧ ¬col x y = col x z) =
          ({z : V | ∃ h : x ≠ z, χ.get x z h ∈ ({χ.get x y hxy}ᶜ : Finset (Fin m))} : Finset V) := by
        ext z
        simp only [mem_filter, mem_univ, true_and, mem_compl, mem_singleton]
        constructor
        · rintro ⟨hxz, -, hc⟩
          refine ⟨hxz, fun he => hc ?_⟩
          rw [col_eq x y hxy, col_eq x z hxz, he]
        · rintro ⟨hxz, hc⟩
          refine ⟨hxz, ?_, ?_⟩
          · rintro rfl
            exact hc rfl
          · rw [col_eq x y hxy, col_eq x z hxz]
            intro he
            exact hc (Option.some_injective _ he).symm
      rw [hset, card_colour_set hχ x, card_compl, card_singleton, Fintype.card_fin]
  have hrowD : ∀ x y, ∑ z, D x y z = if x ≠ y then n - 2 else 0 := by
    intro x y
    by_cases hxy : x = y
    · simp [D, hxy]
    · simp only [D, hxy, ne_eq, not_false_eq_true, true_and, if_true]
      rw [← Finset.sum_filter, sum_const, smul_eq_mul, mul_one]
      have hset : (univ.filter fun z => ¬x = z ∧ ¬y = z) = (univ.erase x).erase y := by
        ext z
        simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨Ne.symm h2, Ne.symm h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨Ne.symm h2, Ne.symm h1⟩
      rw [hset, card_erase_of_mem (mem_erase.mpr ⟨fun e => hxy e.symm, mem_univ y⟩),
        card_erase_of_mem (mem_univ x), card_univ]
      omega
  have hlow : ∑ x, ∑ y, ∑ z, g x y z = n * ((n - 1) * ((m - 1) * d)) := by
    simp only [hrow, sum_ne_const, sum_const, card_univ, smul_eq_mul]
    rfl
  have hD : ∑ x, ∑ y, ∑ z, D x y z = n * ((n - 1) * (n - 2)) := by
    simp only [hrowD, sum_ne_const, sum_const, card_univ, smul_eq_mul]
    rfl
  -- a triangle that is not rainbow carries at most two cherries
  have hpt : ∀ x y z, g x y z + g y z x + g z x y ≤ 2 * D x y z := by
    intro x y z
    by_cases hd3 : x ≠ y ∧ x ≠ z ∧ y ≠ z
    · obtain ⟨hxy, hxz, hyz⟩ := hd3
      have hD1 : D x y z = 1 := by simp [D, hxy, hxz, hyz]
      rw [hD1]
      by_contra hbig
      have hg : ∀ a b c, g a b c ≤ 1 := by
        intro a b c; simp only [g]; split_ifs <;> omega
      have hg1 := hg x y z
      have hg2 := hg y z x
      have hg3 := hg z x y
      have e1 : g x y z = 1 := by omega
      have e2 : g y z x = 1 := by omega
      have e3 : g z x y = 1 := by omega
      have h1 : col x y ≠ col x z := by
        intro h; simp only [g] at e1; rw [if_neg (fun hc => hc.2.2.2 h)] at e1; exact absurd e1 (by norm_num)
      have h2 : col y z ≠ col y x := by
        intro h; simp only [g] at e2; rw [if_neg (fun hc => hc.2.2.2 h)] at e2; exact absurd e2 (by norm_num)
      have h3 : col z x ≠ col z y := by
        intro h; simp only [g] at e3; rw [if_neg (fun hc => hc.2.2.2 h)] at e3; exact absurd e3 (by norm_num)
      rw [col_eq _ _ hxy, col_eq _ _ hxz] at h1
      rw [col_eq _ _ hyz, col_eq _ _ (Ne.symm hxy)] at h2
      rw [col_eq _ _ (Ne.symm hxz), col_eq _ _ (Ne.symm hyz)] at h3
      apply hno
      refine ⟨x, y, z, hxy, hyz, hxz, ?_, ?_, ?_⟩
      · intro he
        apply h2
        have hc : χ.get y x (Ne.symm hxy) = χ.get x y hxy := EdgeLabeling.get_comm x y _
        rw [hc, he]
      · intro he
        apply h3
        have hc1 : χ.get z x (Ne.symm hxz) = χ.get x z hxz := EdgeLabeling.get_comm x z _
        have hc2 : χ.get z y (Ne.symm hyz) = χ.get y z hyz := EdgeLabeling.get_comm y z _
        rw [hc1, hc2, he]
      · intro he
        exact h1 (congrArg some he)
    · have hD0 : D x y z = 0 := by simp only [D]; rw [if_neg hd3]
      rw [hD0]
      have : g x y z = 0 ∧ g y z x = 0 ∧ g z x y = 0 := by
        simp only [g]
        refine ⟨?_, ?_, ?_⟩ <;> (rw [if_neg]; intro h; apply hd3; tauto)
      omega
  have hsum : 3 * ∑ x, ∑ y, ∑ z, g x y z ≤ 2 * ∑ x, ∑ y, ∑ z, D x y z := by
    have e1 := sum_rot g
    have e2 := sum_rot fun a b c => g b c a
    calc 3 * ∑ x, ∑ y, ∑ z, g x y z
        = ∑ x, ∑ y, ∑ z, (g x y z + g y z x + g z x y) := by
          simp only [Finset.sum_add_distrib]; rw [e1, e2, e1]; ring
      _ ≤ ∑ x, ∑ y, ∑ z, 2 * D x y z := by
          gcongr with x _ y _ z _
          exact hpt x y z
      _ = 2 * ∑ x, ∑ y, ∑ z, D x y z := by simp only [Finset.mul_sum]
  rw [hlow, hD] at hsum
  -- arithmetic: 3 (m-1) d ≤ 2 (n - 2) with n = m d + 1 is impossible
  have hn1 : n - 1 = m * d := by omega
  have hk : 0 < n * (n - 1) := by
    rw [hn1]; exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) hd)
  have h3 : 3 * ((m - 1) * d) ≤ 2 * (n - 2) := by
    have : n * (n - 1) * (3 * ((m - 1) * d)) ≤ n * (n - 1) * (2 * (n - 2)) := by
      calc n * (n - 1) * (3 * ((m - 1) * d)) = 3 * (n * ((n - 1) * ((m - 1) * d))) := by ring
        _ ≤ 2 * (n * ((n - 1) * (n - 2))) := hsum
        _ = n * (n - 1) * (2 * (n - 2)) := by ring
    exact Nat.le_of_mul_le_mul_left this hk
  have hmd : 3 * d ≤ m * d := Nat.mul_le_mul_right d hm
  have hsub : (m - 1) * d = m * d - d := Nat.sub_one_mul m d
  rw [hsub] at h3
  omega

end Erdos811Gen
