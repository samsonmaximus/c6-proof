import Erdos811.Statement

/-!
# The hypothesis of `erdos811_C6` is satisfiable for every even `d`

`erdos811_C6_proved` says: `∃ d₀, ∀ d ≥ d₀, ∀ χ : Colouring (Fin (6 * d + 1)), Balanced d χ → HasRainbowC6 χ`.
If no balanced colouring existed for large `d`, that statement would be vacuously true. This file rules
that out: for every even `d` the *cyclic colouring* of `K_{6d+1}` is balanced. It colours the edge `xy` of
`ℤ/(6d+1)` by `(circular distance of x and y) - 1 mod 6`; the circular distances `1, …, 3d` take each residue
mod 6 exactly `d/2` times, and every vertex has exactly two neighbours at each distance.
-/

open Finset

namespace Erdos811

open SimpleGraph

/-- Colour of a difference `a ∈ {1, …, n-1}` in `ℤ/n`: circular distance minus one, mod 6. -/
def colNat (n a : ℕ) : ℕ := (min a (n - a) - 1) % 6

theorem colNat_lt (n a : ℕ) : colNat n a < 6 := Nat.mod_lt _ (by norm_num)

theorem colNat_symm (n a : ℕ) (h : a ≤ n) : colNat n (n - a) = colNat n a := by
  unfold colNat
  have : min (n - a) (n - (n - a)) = min a (n - a) := by omega
  rw [this]

theorem fin_sub_val_eq {n : ℕ} (x y : Fin n) (h : x ≠ y) :
    ((x - y : Fin n) : ℕ) = n - ((y - x : Fin n) : ℕ) := by
  have hx := x.isLt
  have hy := y.isLt
  have hne : (x : ℕ) ≠ y := fun e => h (Fin.ext e)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)
    have h2 := Fin.sub_val_of_le (Fin.le_iff_val_le_val.mpr (Nat.le_of_lt hlt))
    omega
  · have h1 := Fin.sub_val_of_le (Fin.le_iff_val_le_val.mpr (Nat.le_of_lt hgt))
    have h2 := Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hgt)
    omega

/-- The colour of the edge `xy` in the cyclic colouring of `K_n`. -/
def cycCol (n : ℕ) (x y : Fin n) : Fin 6 := ⟨colNat n ((x - y : Fin n) : ℕ), colNat_lt _ _⟩

theorem cycCol_symm {n : ℕ} (x y : Fin n) (h : x ≠ y) : cycCol n x y = cycCol n y x := by
  apply Fin.ext
  show colNat n ((x - y : Fin n) : ℕ) = colNat n ((y - x : Fin n) : ℕ)
  rw [fin_sub_val_eq x y h, colNat_symm _ _ (Nat.le_of_lt (y - x).isLt)]

/-- The cyclic colouring of `K_n`. -/
def χcyc (n : ℕ) : Colouring (Fin n) :=
  EdgeLabeling.mk (fun x y _ => cycCol n x y) (fun x y h => (cycCol_symm x y h).symm)

@[simp] theorem χcyc_get (n : ℕ) (x y : Fin n) (h : x ≠ y) : (χcyc n).get x y h = cycCol n x y := rfl

/-- Counting on `ℕ`: among `1, …, 12k`, exactly `2k` differences get colour `c`. -/
theorem count_nat (k c : ℕ) (hc : c < 6) :
    ((Finset.range (6 * (2 * k) + 1)).filter
      (fun a => a ≠ 0 ∧ colNat (6 * (2 * k) + 1) a = c)).card = 2 * k := by
  have key : (Finset.range (6 * (2 * k) + 1)).filter
      (fun a => a ≠ 0 ∧ colNat (6 * (2 * k) + 1) a = c) =
      (Finset.range (2 * k)).image
        (fun j => if j < k then 6 * j + c + 1 else 6 * (2 * k) + 1 - (6 * (j - k) + c + 1)) := by
    ext a
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    unfold colNat
    constructor
    · rintro ⟨ha, ha0, hcol⟩
      by_cases hle : a ≤ 6 * k
      · refine ⟨(a - 1) / 6, Finset.mem_range.mpr (by omega), ?_⟩
        rw [if_pos (by omega)]
        omega
      · refine ⟨k + (6 * (2 * k) + 1 - a - 1) / 6, Finset.mem_range.mpr (by omega), ?_⟩
        rw [if_neg (by omega)]
        omega
    · rintro ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj
      split_ifs with h
      · refine ⟨?_, ?_, ?_⟩ <;> omega
      · refine ⟨?_, ?_, ?_⟩ <;> omega
  rw [key, card_image_of_injOn, card_range]
  intro i hi j hj hij
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  simp only at hij
  split_ifs at hij <;> omega

/-- **The cyclic colouring of `K_{6d+1}` is balanced for every even `d = 2k`.** -/
theorem χcyc_balanced (k : ℕ) : Balanced (2 * k) (χcyc (6 * (2 * k) + 1)) := by
  rw [balanced_iff_card]
  intro c v
  simp only [χcyc_get]
  refine Eq.trans ?_ (count_nat k c.val c.isLt)
  refine Finset.card_bij (fun w _ => ((v - w : Fin (6 * (2 * k) + 1)) : ℕ)) ?_ ?_ ?_
  · intro w hw
    obtain ⟨hvw, hcol⟩ := (Finset.mem_filter.mp hw).2
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨(v - w).isLt, ?_, ?_⟩
    · intro h0
      apply hvw
      have : v - w = 0 := Fin.ext (by simpa using h0)
      exact sub_eq_zero.mp this
    · have := congrArg Fin.val hcol
      simpa [cycCol] using this
  · intro w₁ _ w₂ _ h
    have : v - w₁ = v - w₂ := Fin.ext h
    exact sub_right_injective this
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha
    obtain ⟨ha, ha0, hcol⟩ := ha
    refine ⟨v - ⟨a, ha⟩, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hne : v ≠ v - ⟨a, ha⟩ := by
        intro h
        have h' : (⟨a, ha⟩ : Fin (6 * (2 * k) + 1)) = 0 := by
          have := congrArg (fun z => v - z) h
          simpa using this.symm
        exact ha0 (by simpa using congrArg Fin.val h')
      refine ⟨hne, ?_⟩
      apply Fin.ext
      simp [cycCol, hcol]
    · simp

/-- For every even `d` there is a balanced 6-colouring of `K_{6d+1}`. -/
theorem exists_balanced_of_even {d : ℕ} (hd : Even d) :
    ∃ χ : Colouring (Fin (6 * d + 1)), Balanced d χ := by
  obtain ⟨k, hk⟩ := hd
  have : d = 2 * k := by omega
  subst this
  exact ⟨_, χcyc_balanced k⟩

/-- Balanced 6-colourings of `K_{6d+1}` exist exactly for even `d`. -/
theorem exists_balanced_iff (d : ℕ) :
    (∃ χ : Colouring (Fin (6 * d + 1)), Balanced d χ) ↔ Even d :=
  ⟨fun ⟨_, h⟩ => h.even, exists_balanced_of_even⟩

/-- **Non-vacuity of the headline.** For every `d₀` there is `d ≥ d₀` and a balanced colouring of
`K_{6d+1}`, so the hypothesis of `erdos811_C6_proved` is satisfied for infinitely many `d`. -/
theorem hypothesis_satisfiable (d₀ : ℕ) :
    ∃ d ≥ d₀, ∃ χ : Colouring (Fin (6 * d + 1)), Balanced d χ :=
  ⟨2 * d₀, by omega, exists_balanced_of_even ⟨d₀, by omega⟩⟩

end Erdos811
