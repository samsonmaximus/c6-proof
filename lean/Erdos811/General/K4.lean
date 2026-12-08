/-
`K₄ ∉ 𝒜` (lane L-LEANK4), after Clemen–Wagner (arXiv:2303.15476).

The seed is the 6-colouring of `K₁₃` of Clemen–Wagner, Figure 1(a), transcribed in
`prover/frontier/FRAME_scripts/lexpow.py` (matrix `CW`, colours `1..6`); here colour `c` of CW is
`c - 1 : Fin 6`, and the diagonal entries (`0` in CW) are written `0` and never used.
Every colour class of the seed is 2-regular and the seed has no rainbow `K₄`; these three finite
facts are checked by plain `decide` (`seed_symm`, `seed_card`, `seed_noRainbow`). Its lexicographic
powers (`Erdos811.General.LexPower`) are balanced 6-colourings of `K_{13^k}` (`d = (13^k - 1)/6`) with
no rainbow `K₄`.
-/
import Erdos811.General.LexPower

open Finset SimpleGraph

namespace Erdos811Gen

namespace K4

/-- The Clemen–Wagner seed, row by row (`13 a + b ↦ σ(a, b)`), colours shifted to `0..5`. -/
def seedTable : List (Fin 6) := [
    0, 1, 4, 3, 0, 2, 2, 5, 3, 1, 5, 4, 0,
    1, 0, 2, 5, 4, 5, 3, 0, 2, 0, 3, 4, 1,
    4, 2, 0, 4, 3, 1, 5, 2, 0, 5, 1, 0, 3,
    3, 5, 4, 0, 1, 3, 4, 1, 0, 2, 2, 0, 5,
    0, 4, 3, 1, 0, 2, 0, 5, 1, 4, 3, 5, 2,
    2, 5, 1, 3, 2, 0, 0, 3, 4, 5, 4, 1, 0,
    2, 3, 5, 4, 0, 0, 0, 1, 4, 3, 1, 5, 2,
    5, 0, 2, 1, 5, 3, 1, 0, 2, 4, 0, 3, 4,
    3, 2, 0, 0, 1, 4, 4, 2, 0, 3, 5, 1, 5,
    1, 0, 5, 2, 4, 5, 3, 4, 3, 0, 0, 2, 1,
    5, 3, 1, 2, 3, 4, 1, 0, 5, 0, 0, 2, 4,
    4, 4, 0, 0, 5, 1, 5, 3, 1, 2, 2, 0, 3,
    0, 1, 3, 5, 2, 0, 2, 4, 5, 1, 4, 3, 0]

/-- The Clemen–Wagner seed colouring of `K₁₃` with colours `Fin 6`. -/
def seed (a b : Fin 13) : Fin 6 := seedTable.getD (13 * a.val + b.val) 0

/-- Seed fact 1: the seed is symmetric (`decide`). -/
theorem seed_symm : ∀ a b : Fin 13, seed a b = seed b a := by decide

/-- Seed fact 2: every colour class of the seed is 2-regular (`decide`). -/
theorem seed_card : ∀ (a : Fin 13) (c : Fin 6), #{b | b ≠ a ∧ seed a b = c} = 2 := by decide

/-- The six colours of a `K₄` are pairwise distinct. -/
def Rainbow6 (x₁ x₂ x₃ x₄ x₅ x₆ : Fin 6) : Prop := [x₁, x₂, x₃, x₄, x₅, x₆].Nodup

instance (x₁ x₂ x₃ x₄ x₅ x₆ : Fin 6) : Decidable (Rainbow6 x₁ x₂ x₃ x₄ x₅ x₆) := by
  unfold Rainbow6; infer_instance

set_option maxHeartbeats 0 in
/-- Seed fact 3: the seed has no rainbow `K₄` (plain `decide` over all `13⁴` quadruples, about a
minute). -/
theorem seed_noRainbow : ∀ a b c e : Fin 13, a ≠ b → a ≠ c → a ≠ e → b ≠ c → b ≠ e → c ≠ e →
    ¬ Rainbow6 (seed a b) (seed a c) (seed a e) (seed b c) (seed b e) (seed c e) := by
  decide

theorem seedNoRainbow : Lex.SeedNoRainbow 4 seed := by
  intro a ha
  by_contra hcon
  push_neg at hcon
  apply seed_noRainbow (a 0) (a 1) (a 2) (a 3) (ha.ne (by decide)) (ha.ne (by decide))
    (ha.ne (by decide)) (ha.ne (by decide)) (ha.ne (by decide)) (ha.ne (by decide))
  simp only [Rainbow6, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true]
  constructorm* _ ∧ _
  all_goals
    intro heq
    exact absurd heq (hcon _ _ _ _ (by decide) (by decide) (by decide))

/-- **The Clemen–Wagner colourings.** For every `k` there is a balanced 6-colouring of `K_{13^k}`
(written `K_{6 d + 1}`, `d = dseq 6 2 k = (13^k - 1)/6`) with no rainbow `K₄`. -/
theorem exists_balanced_noRainbowK4 (k : ℕ) :
    ∃ χ : TopEdgeLabeling (Fin (6 * Lex.dseq 6 2 k + 1)) (Fin 6),
      Balanced (Lex.dseq 6 2 k) χ ∧ ¬ HasRainbow (⊤ : SimpleGraph (Fin 4)) χ :=
  Lex.exists_lexPower (m := 6) (d₀ := 2) seed seed_symm seed_card seedNoRainbow (by norm_num) k

theorem six_mul_dseq_add_one (k : ℕ) : 6 * Lex.dseq 6 2 k + 1 = 13 ^ k :=
  Lex.mul_dseq_add_one 6 2 k

theorem card_edgeFinset_top_fin4 : #(⊤ : SimpleGraph (Fin 4)).edgeFinset = 6 := by decide

end K4

/-- **`K₄ ∉ 𝒜`** (Clemen–Wagner). -/
theorem not_inAnswerSet_K4 : ¬ InAnswerSet (⊤ : SimpleGraph (Fin 4)) := by
  unfold InAnswerSet
  rw [K4.card_edgeFinset_top_fin4]
  exact Lex.not_inAnswerSetWith_of_seed (m := 6) (d₀ := 2) (by norm_num) (by norm_num)
    K4.seed K4.seed_symm K4.seed_card K4.seedNoRainbow

end Erdos811Gen
