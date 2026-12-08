/-
`K₅ ∉ 𝒜` (lane L-K5), from a new seed found by SAT (`prover/frontier/K5/`).

The seed is a balanced 10-colouring of `K₂₁` (every colour class 2-regular, `d₀ = 2`) with no rainbow
`K₅`. It is invariant under the semiregular `ℤ₇`-action `7 i + x ↦ 7 i + (x + 1 mod 7)` with every
colour fixed: writing a vertex as `7 i + x` (`i < 3`, `x < 7`), the colour of `{7 i + x, 7 j + y}` is
`T[i][j][(y - x) mod 7]` for a table `T` of `3 × 3 × 7` entries (`blockTable`, stored as the decimal
digits of `blockCode`). By Axenovich–Clemen (arXiv:2209.13867), Lemma 4.1, the cyclic (`ℤ₂₁`)
colouring of `K₂₁` contains a rainbow `K₅` (the Singer set `{0, 1, 4, 14, 16}`), so a seed of this size
cannot be cyclic; this one is only `ℤ₇`-invariant.

Trust base: kernel only, no `native_decide`. The three seed facts are checked by `decide +kernel`;
the no-rainbow fact goes through the Boolean function `checkAll` over the `C(21, 5) = 20349` sorted
five-tuples (about a minute of kernel time), and `seedNoRainbow` derives the `SeedNoRainbow` form by
sorting the image of an injective `Fin 5 → Fin 21` (`Finset.orderEmbOfFin`). The same facts were
checked outside Lean by two independent programs (`prover/frontier/K5/check.py`, `check2.c`).
-/
import Erdos811.General.LexPower

open Finset SimpleGraph

namespace Erdos811Gen

namespace K5

/-- `T[i][j][δ]` at index `21 i + 7 j + δ`: the colour of `{7 i + x, 7 j + y}` with `y - x ≡ δ (mod 7)`.
The entries with `i = j`, `δ = 0` are never used (written `0`). -/
def blockTable : List ℕ := [
    0, 2, 9, 8, 8, 9, 2,
    7, 5, 3, 4, 5, 7, 4,
    6, 1, 0, 3, 0, 6, 1,
    7, 4, 7, 5, 4, 3, 5,
    0, 0, 1, 6, 6, 1, 0,
    8, 2, 3, 2, 9, 8, 9,
    6, 1, 6, 0, 3, 0, 1,
    8, 9, 8, 9, 2, 3, 2,
    0, 7, 5, 4, 4, 5, 7]

/-- `blockTable` packed as decimal digits (entry `k` is digit `k` from the least significant end),
so that the kernel looks colours up with accelerated `Nat` arithmetic. -/
def blockCode : ℕ := 754457023298981030616989232801661005345747160301647543572988920

/-- `blockCode` stores exactly `blockTable` (`decide +kernel`). -/
theorem blockCode_digits : (List.range 63).map (fun k => blockCode / 10 ^ k % 10) = blockTable := by
  decide +kernel

/-- The seed colour of `{a, b}` as a natural number. -/
def col (a b : ℕ) : ℕ := blockCode / 10 ^ (21 * (a / 7) + 7 * (b / 7) + (b % 7 + 7 - a % 7) % 7) % 10

/-- The `ℤ₇`-invariant seed colouring of `K₂₁` with colours `Fin 10`. -/
def seed (a b : Fin 21) : Fin 10 := ⟨col a.val b.val, Nat.mod_lt _ (by norm_num)⟩

/-- Seed fact 1: the seed is symmetric (`decide +kernel`). -/
theorem seed_symm : ∀ a b : Fin 21, seed a b = seed b a := by decide +kernel

/-- Seed fact 2: every colour class of the seed is 2-regular (`decide +kernel`). -/
theorem seed_card : ∀ (a : Fin 21) (c : Fin 10), #{b | b ≠ a ∧ seed a b = c} = 2 := by
  decide +kernel

/-- Boolean check: no sorted five-tuple `a < b < c < d < e < 21` spans ten distinct colours. -/
def checkAll : Bool :=
  (List.range 21).all fun a =>
  (List.range' (a + 1) (20 - a)).all fun b =>
  (List.range' (b + 1) (20 - b)).all fun c =>
  (List.range' (c + 1) (20 - c)).all fun d =>
  (List.range' (d + 1) (20 - d)).all fun e =>
    !decide ([col a b, col a c, col a d, col a e, col b c, col b d, col b e, col c d, col c e,
      col d e].Nodup)

/-- Seed fact 3, computational part: `checkAll` holds (`decide +kernel`, about a minute). -/
theorem checkAll_eq : checkAll = true := by decide +kernel

/-- No sorted five-tuple is rainbow. -/
theorem sorted_noRainbow (a b c d e : Fin 21) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hde : d < e) :
    ¬ [seed a b, seed a c, seed a d, seed a e, seed b c, seed b d, seed b e, seed c d, seed c e,
      seed d e].Nodup := by
  intro hnd
  have h := checkAll_eq
  simp only [checkAll, List.all_eq_true, List.mem_range, List.mem_range'_1] at h
  have h' := h a.val a.isLt b.val ⟨by omega, by omega⟩ c.val ⟨by omega, by omega⟩
    d.val ⟨by omega, by omega⟩ e.val ⟨by omega, by omega⟩
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h'
  exact h' (hnd.map Fin.val_injective)

/-- Seed fact 3: the seed has no rainbow `K₅`. -/
theorem seedNoRainbow : Lex.SeedNoRainbow 5 seed := by
  intro f hf
  by_contra hcon
  push_neg at hcon
  have hcard : (univ.image f).card = 5 := by
    rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin]
  set g := (univ.image f).orderEmbOfFin hcard with hg
  have hmem : ∀ i, ∃ u, f u = g i := by
    intro i
    have := (univ.image f).orderEmbOfFin_mem hcard i
    simpa only [mem_image, mem_univ, true_and] using this
  choose π hπ using hmem
  have key : ∀ i j k l : Fin 5, i ≠ j → k ≠ l → s(i, j) ≠ s(k, l) →
      seed (g i) (g j) ≠ seed (g k) (g l) := by
    intro i j k l hij hkl hne
    rw [← hπ i, ← hπ j, ← hπ k, ← hπ l]
    have hinj : ∀ x y, π x = π y → x = y := fun x y h =>
      g.injective (by rw [← hπ x, ← hπ y, h])
    refine hcon (π i) (π j) (π k) (π l) (fun h => hij (hinj _ _ h)) (fun h => hkl (hinj _ _ h))
      (fun h => hne ?_)
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hinj _ _ h1, hinj _ _ h2]
    · rw [hinj _ _ h1, hinj _ _ h2, Sym2.eq_swap]
  apply sorted_noRainbow (g 0) (g 1) (g 2) (g 3) (g 4) (g.strictMono (by decide))
    (g.strictMono (by decide)) (g.strictMono (by decide)) (g.strictMono (by decide))
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true]
  constructorm* _ ∧ _
  all_goals
    intro heq
    exact absurd heq (key _ _ _ _ (by decide) (by decide) (by decide))

/-- **The `K₅` colourings.** For every `k` there is a balanced 10-colouring of `K_{21^k}`
(written `K_{10 d + 1}`, `d = dseq 10 2 k = (21^k - 1)/10`) with no rainbow `K₅`. -/
theorem exists_balanced_noRainbowK5 (k : ℕ) :
    ∃ χ : TopEdgeLabeling (Fin (10 * Lex.dseq 10 2 k + 1)) (Fin 10),
      Balanced (Lex.dseq 10 2 k) χ ∧ ¬ HasRainbow (⊤ : SimpleGraph (Fin 5)) χ :=
  Lex.exists_lexPower (m := 10) (d₀ := 2) seed seed_symm seed_card seedNoRainbow (by norm_num) k

theorem card_edgeFinset_top_fin5 : #(⊤ : SimpleGraph (Fin 5)).edgeFinset = 10 := by decide

end K5

/-- **`K₅ ∉ 𝒜`** (`ℤ₇`-invariant seed on `K₂₁`; kernel-checked, no `native_decide`). -/
theorem not_inAnswerSet_K5 : ¬ InAnswerSet (⊤ : SimpleGraph (Fin 5)) := by
  unfold InAnswerSet
  rw [K5.card_edgeFinset_top_fin5]
  exact Lex.not_inAnswerSetWith_of_seed (m := 10) (d₀ := 2) (by norm_num) (by norm_num)
    K5.seed K5.seed_symm K5.seed_card K5.seedNoRainbow

end Erdos811Gen
