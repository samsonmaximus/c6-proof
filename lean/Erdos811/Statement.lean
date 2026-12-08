/-
Erdős Problem 811, case `C₆`: the target statement.

Design choice (see `lean/BLUEPRINT.md`, node T0).  A 6-colouring of the edges of the complete graph
on `V` is a term of Mathlib's `SimpleGraph.TopEdgeLabeling V (Fin 6)`, i.e. a function on the edge
set of `⊤ : SimpleGraph V`.  This is the type Mathlib itself uses for Ramsey-type statements
(`Mathlib/Combinatorics/SimpleGraph/Coloring/EdgeLabeling.lean`); it has no junk values on the
diagonal and symmetry holds by construction.  "Balanced" is stated with Mathlib's
`SimpleGraph.IsRegularOfDegree` applied to the colour classes `χ.labelGraph c`.  A rainbow 6-cycle
is an injective map `Fin 6 ↪ V` whose six consecutive edges (indices mod 6) receive six distinct
colours.  Elementary reformulations (`balanced_iff_card`, `hasRainbowC6_iff`) are proved below, so
that a reader can check the definitions against the informal statement without knowing the API.
-/
import Mathlib

open Finset

namespace Erdos811

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A 6-colouring of the edges of the complete graph on `V`. -/
abbrev Colouring (V : Type*) := TopEdgeLabeling V (Fin 6)

/-- `χ` is balanced with parameter `d`: every vertex is incident with exactly `d` edges of each of
the six colours, i.e. every colour class is a `d`-regular graph. -/
def Balanced (d : ℕ) (χ : Colouring V) : Prop :=
  ∀ c : Fin 6, (χ.labelGraph c).IsRegularOfDegree d

theorem fin6_ne_succ (i : Fin 6) : i ≠ i + 1 := by revert i; decide

/-- The colour of the `i`-th edge `f i — f (i+1)` (indices mod 6) of the closed walk given by an
injective `f : Fin 6 ↪ V`. -/
def cycleColour (χ : Colouring V) (f : Fin 6 ↪ V) (i : Fin 6) : Fin 6 :=
  χ.get (f i) (f (i + 1)) (f.injective.ne (fin6_ne_succ i))

/-- `χ` contains a rainbow 6-cycle: six distinct vertices `f 0, …, f 5` such that the six edges
`f i — f (i+1)` (indices mod 6) have six distinct colours. -/
def HasRainbowC6 (χ : Colouring V) : Prop :=
  ∃ f : Fin 6 ↪ V, Function.Injective (cycleColour χ f)

/-! ### Elementary reformulations -/

omit [Fintype V] [DecidableEq V] in
/-- Unfolded form of `HasRainbowC6`: vertices `v 0, …, v 5`, pairwise distinct, with
the colours of `v i — v (i+1)` pairwise distinct. -/
theorem hasRainbowC6_iff (χ : Colouring V) :
    HasRainbowC6 χ ↔ ∃ (v : Fin 6 → V) (hv : Function.Injective v),
      ∀ i j : Fin 6, χ.get (v i) (v (i + 1)) (hv.ne (fin6_ne_succ i)) =
        χ.get (v j) (v (j + 1)) (hv.ne (fin6_ne_succ j)) → i = j := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, f.injective, fun i j h => hf h⟩
  · rintro ⟨v, hv, h⟩
    exact ⟨⟨v, hv⟩, fun i j hij => h i j hij⟩

/-- Unfolded form of `Balanced`: for every vertex `v` and colour `c`, exactly `d` vertices `w ≠ v`
have `χ(vw) = c`. -/
theorem balanced_iff_card (d : ℕ) (χ : Colouring V) :
    Balanced d χ ↔
      ∀ (c : Fin 6) (v : V), #{w : V | ∃ h : v ≠ w, χ.get v w h = c} = d := by
  unfold Balanced SimpleGraph.IsRegularOfDegree
  refine forall_congr' fun c => forall_congr' fun v => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have : (χ.labelGraph c).neighborFinset v =
      ({w : V | ∃ h : v ≠ w, χ.get v w h = c} : Finset V) := by
    ext w
    simp [TopEdgeLabeling.labelGraph_adj]
  rw [this]

/-! ### Sanity lemmas -/

/-- In a balanced colouring of a nonempty vertex set, the number of vertices is `6 d + 1`. -/
theorem Balanced.card_eq [Nonempty V] {d : ℕ} {χ : Colouring V} (h : Balanced d χ) :
    Fintype.card V = 6 * d + 1 := by
  obtain ⟨v⟩ := ‹Nonempty V›
  rw [balanced_iff_card] at h
  have h1 : #(univ.erase v) = ∑ c : Fin 6, #{w : V | ∃ h : v ≠ w, χ.get v w h = c} := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext w
      simp only [mem_erase, mem_univ, and_true, mem_biUnion, mem_filter, true_and]
      constructor
      · intro hw
        exact ⟨_, fun h => hw h.symm, rfl⟩
      · rintro ⟨c, hne, -⟩
        exact fun h => hne h.symm
    · intro c _ c' _ hcc
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw hw'
      simp only [mem_filter, mem_univ, true_and] at hw hw'
      obtain ⟨h1, rfl⟩ := hw
      obtain ⟨h2, rfl⟩ := hw'
      exact hcc rfl
  simp only [h, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
  rw [Finset.card_erase_of_mem (mem_univ v), card_univ] at h1
  have : 0 < Fintype.card V := Fintype.card_pos
  omega

/-- **Parity.** If a balanced colouring with parameter `d` exists on an odd number of vertices
then `d` is even: each colour class is `d`-regular, and by the handshake lemma
`d * |V| = 2 * |E|`. -/
theorem Balanced.even_of_odd_card {d : ℕ} {χ : Colouring V} (h : Balanced d χ)
    (hV : Odd (Fintype.card V)) : Even d := by
  have h0 := (χ.labelGraph 0).sum_degrees_eq_twice_card_edges
  simp only [(h 0).degree_eq, sum_const, card_univ, smul_eq_mul] at h0
  have h2 : Even (Fintype.card V * d) := ⟨_, h0.trans (two_mul _)⟩
  rcases Nat.even_mul.mp h2 with h3 | h3
  · exact absurd hV (Nat.not_odd_iff_even.mpr h3)
  · exact h3

/-- A balanced 6-colouring of `K_{6d+1}` forces `d` to be even. -/
theorem Balanced.even {d : ℕ} {χ : Colouring (Fin (6 * d + 1))} (h : Balanced d χ) : Even d :=
  h.even_of_odd_card (by rw [Fintype.card_fin]; exact ⟨3 * d, by ring⟩)

/-- For odd `d` there is no balanced 6-colouring of `K_{6d+1}`: the statement for `d` is vacuous. -/
theorem not_balanced_of_odd {d : ℕ} (hd : Odd d) (χ : Colouring (Fin (6 * d + 1))) :
    ¬ Balanced d χ :=
  fun h => (Nat.not_even_iff_odd.mpr hd) h.even

/-- So for odd `d` the conclusion holds trivially. -/
theorem vacuous_of_odd {d : ℕ} (hd : Odd d) (χ : Colouring (Fin (6 * d + 1))) :
    Balanced d χ → HasRainbowC6 χ :=
  fun h => absurd h (not_balanced_of_odd hd χ)

/-! ### A concrete example: the cyclic colouring of `K₁₃` (`d = 2`) -/

/-- Colour of a nonzero difference in `ℤ/13`: the circular distance minus one. -/
def cyc : Fin 13 → Fin 6 := ![0, 0, 1, 2, 3, 4, 5, 5, 4, 3, 2, 1, 0]

theorem cyc_symm : ∀ x y : Fin 13, cyc (y - x) = cyc (x - y) := by decide

/-- The cyclic colouring of `K₁₃`: the edge `xy` gets the colour `(circular distance of x, y) - 1`. -/
def χ13 : Colouring (Fin 13) :=
  EdgeLabeling.mk (fun x y _ => cyc (x - y)) (fun x y _ => cyc_symm x y)

@[simp] theorem χ13_get (x y : Fin 13) (h : x ≠ y) : χ13.get x y h = cyc (x - y) := rfl

/-- The cyclic colouring of `K₁₃` is balanced with `d = 2`. -/
theorem χ13_balanced : Balanced 2 χ13 := by
  rw [balanced_iff_card]
  simp only [χ13_get, exists_prop]
  decide

/-- The 6-cycle `0 — 1 — 3 — 6 — 2 — 7 — 0` in the cyclic colouring of `K₁₃`. Its edges have the
differences `1, 2, 3, 4, 5, 6`, hence the six colours. -/
def hex13 : Fin 6 ↪ Fin 13 := ⟨![0, 1, 3, 6, 2, 7], by decide⟩

theorem χ13_cycleColour_hex13 : cycleColour χ13 hex13 = ![0, 1, 2, 3, 4, 5] := by
  funext i
  simp only [cycleColour, χ13_get]
  revert i
  decide

/-- The cyclic colouring of `K₁₃` contains a rainbow 6-cycle. -/
theorem χ13_hasRainbowC6 : HasRainbowC6 χ13 :=
  ⟨hex13, by rw [χ13_cycleColour_hex13]; decide⟩

/-- The 6-cycle `0 — 1 — 2 — 3 — 4 — 5 — 0` is not rainbow in the cyclic colouring: five of its
edges have colour `0`. -/
def hex13' : Fin 6 ↪ Fin 13 := ⟨![0, 1, 2, 3, 4, 5], by decide⟩

theorem χ13_hex13'_not_rainbow : ¬ Function.Injective (cycleColour χ13 hex13') := by
  intro h
  have h01 : cycleColour χ13 hex13' 0 = cycleColour χ13 hex13' 1 := by
    simp only [cycleColour, χ13_get]; decide
  exact absurd (h h01) (by decide)

/-! ### The target -/

/-- **Erdős Problem 811 for `C₆`** (target; not proved here).  For all large `d`, every balanced
6-colouring of the edges of `K_{6d+1}` contains a rainbow 6-cycle.  (For odd `d` there is no
balanced colouring, see `not_balanced_of_odd`, so the statement is about even `d`.) -/
theorem erdos811_C6 :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ χ : Colouring (Fin (6 * d + 1)), Balanced d χ → HasRainbowC6 χ := by
  sorry

end Erdos811
