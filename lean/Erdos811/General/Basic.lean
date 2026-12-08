/-
Erdős Problem 811 for an arbitrary finite simple graph `G` (from lane L-FRAME, `lean_gen/Erdos811Gen/Basic.lean`, unchanged apart from this line).

* `G : SimpleGraph α` with `α` finite; `m := #G.edgeFinset` colours.
* A colouring of `K_n` with colour type `K` is a `TopEdgeLabeling V K` (as in `lean/Erdos811/Statement.lean`).
* `Balanced d χ`: every colour class is `d`-regular.
* `IsRainbowCopy G χ f`: `f : α ↪ V` is injective on vertices and distinct edges of `G` get distinct colours.
* `InAnswerSet G`: for all large `d`, every balanced `m`-colouring of `K_{m d + 1}` has a rainbow copy of `G`.

The parametrisation `n = m d + 1` is the problem's `n ≡ 1 (mod m)`, `⌊n/m⌋ = d`.
Degenerate case: if `G` has no edges (`m = 0`) then `n = 1`, and `InAnswerSet G` holds iff `G` has at most one
vertex; the original problem is not meaningful for `m = 0`.
-/
import Mathlib

open Finset SimpleGraph

namespace Erdos811Gen

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {K : Type*}

/-- `χ` is balanced with parameter `d`: every colour class is a `d`-regular graph. -/
def Balanced {m : ℕ} (d : ℕ) (χ : TopEdgeLabeling V (Fin m)) : Prop :=
  ∀ c : Fin m, (χ.labelGraph c).IsRegularOfDegree d

/-- `f` is a rainbow copy of `G` in `χ`: `f` is injective and two edges of `G` with the same colour
(of their images) are the same edge. -/
def IsRainbowCopy (G : SimpleGraph α) (χ : TopEdgeLabeling V K) (f : α ↪ V) : Prop :=
  ∀ ⦃u v u' v' : α⦄ (h : G.Adj u v) (h' : G.Adj u' v'),
    χ.get (f u) (f v) (f.injective.ne h.ne) = χ.get (f u') (f v') (f.injective.ne h'.ne) →
      s(u, v) = s(u', v')

/-- `χ` contains a rainbow copy of `G`. -/
def HasRainbow (G : SimpleGraph α) (χ : TopEdgeLabeling V K) : Prop :=
  ∃ f : α ↪ V, IsRainbowCopy G χ f

/-- The answer-set property with an explicit number `m` of colours. -/
def InAnswerSetWith (G : SimpleGraph α) (m : ℕ) : Prop :=
  ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ χ : TopEdgeLabeling (Fin (m * d + 1)) (Fin m), Balanced d χ → HasRainbow G χ

/-- **Erdős Problem 811, general form.** `G` is in the answer set `𝒜`: with `m = e(G)` colours, for all
large `d` every balanced `m`-colouring of `K_{m d + 1}` contains a rainbow copy of `G`. -/
def InAnswerSet (G : SimpleGraph α) [DecidableRel G.Adj] : Prop :=
  InAnswerSetWith G #G.edgeFinset

/-- Unfolded form of balance: every vertex has exactly `d` neighbours of each colour. -/
theorem balanced_iff_card {m : ℕ} (d : ℕ) (χ : TopEdgeLabeling V (Fin m)) :
    Balanced d χ ↔ ∀ (c : Fin m) (v : V), #{w : V | ∃ h : v ≠ w, χ.get v w h = c} = d := by
  unfold Balanced SimpleGraph.IsRegularOfDegree
  refine forall_congr' fun c => forall_congr' fun v => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have : (χ.labelGraph c).neighborFinset v =
      ({w : V | ∃ h : v ≠ w, χ.get v w h = c} : Finset V) := by
    ext w
    simp [TopEdgeLabeling.labelGraph_adj]
  rw [this]

end Erdos811Gen
