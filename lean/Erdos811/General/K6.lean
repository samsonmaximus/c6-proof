/-
`K₆ ∉ 𝒜` (lane L-LEANK4, optional extension), from the Axenovich–Clemen seed (arXiv:2209.13867):
the 15-colouring of `K₁₆` with `c(i, j) = (i + j) mod 15` for `i, j < 15` and `c(i, 15) = 2 i mod 15`.
Every colour class is a perfect matching (`d₀ = 1`) and there is no rainbow `K₆`.

Trust base: the third seed fact `seed_noRainbow` (no rainbow `K₆` among the `C(16, 6) = 8008` six-sets)
is checked by `native_decide`, so `not_inAnswerSet_K6` depends on `Lean.ofReduceBool` (the compiler).
The other two seed facts and everything else are kernel-checked.
-/
import Erdos811.General.LexPower

open Finset SimpleGraph

namespace Erdos811Gen

namespace K6

/-- The Axenovich–Clemen seed colouring of `K₁₆` with colours `Fin 15`. -/
def seed (a b : Fin 16) : Fin 15 :=
  if a.val < 15 ∧ b.val < 15 then ⟨(a.val + b.val) % 15, Nat.mod_lt _ (by norm_num)⟩
  else if a.val < 15 then ⟨2 * a.val % 15, Nat.mod_lt _ (by norm_num)⟩
  else ⟨2 * b.val % 15, Nat.mod_lt _ (by norm_num)⟩

/-- Seed fact 1: the seed is symmetric (`decide`). -/
theorem seed_symm : ∀ a b : Fin 16, seed a b = seed b a := by decide

/-- Seed fact 2: every colour class of the seed is a perfect matching (`decide`). -/
theorem seed_card : ∀ (a : Fin 16) (c : Fin 15), #{b | b ≠ a ∧ seed a b = c} = 1 := by decide

/-- Seed fact 3: the seed has no rainbow `K₆` (`native_decide` over the 8008 six-subsets).
This is the only use of `native_decide`. -/
theorem seed_noRainbow :
    ∀ s ∈ (univ : Finset (Fin 16)).powersetCard 6, ¬ Lex.RainbowSet seed s := by
  native_decide

theorem seedNoRainbow : Lex.SeedNoRainbow 6 seed :=
  Lex.seedNoRainbow_of_forall_powersetCard seed_noRainbow

theorem card_edgeFinset_top_fin6 : #(⊤ : SimpleGraph (Fin 6)).edgeFinset = 15 := by decide

end K6

/-- **`K₆ ∉ 𝒜`** (Axenovich–Clemen seed; uses `native_decide` for one seed fact). -/
theorem not_inAnswerSet_K6 : ¬ InAnswerSet (⊤ : SimpleGraph (Fin 6)) := by
  unfold InAnswerSet
  rw [K6.card_edgeFinset_top_fin6]
  exact Lex.not_inAnswerSetWith_of_seed (m := 15) (d₀ := 1) (by norm_num) (by norm_num)
    K6.seed K6.seed_symm K6.seed_card K6.seedNoRainbow

end Erdos811Gen
