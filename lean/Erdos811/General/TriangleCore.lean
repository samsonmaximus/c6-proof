/-
Graphs whose 2-core is a triangle are in the answer set (lane L-LEANFAM; FRAMEWORK Thm 2.5, consequence
"2-core K₃", using the forced rainbow triangle, Thm 2.8).

* `triangleGraph a b c`: the graph on `α` whose only edges are `ab`, `bc`, `ac` (a triangle plus
  `v(G) - 3` isolated vertices).
* `exists_embedding_three`: an embedding `α ↪ V` with prescribed (distinct) images of `a, b, c`.
* `inAnswerSetWith_triangleGraph`: for `m ≥ 3`, `d ≥ v`, every balanced `m`-colouring of `K_{m d + 1}`
  contains a rainbow `triangleGraph a b c`.
* `inAnswerSet_of_peelsTo_triangleGraph`: **every `G` that peels to a triangle is in `𝒜`** — i.e. every
  graph obtained from `K₃` by repeatedly adding pendant edges and isolated vertices (the graphs whose
  2-core is `K₃`).
* `inAnswerSet_of_iso_peelsTo_triangleGraph`: the same, up to isomorphism.
-/
import Erdos811.General.Pendant
import Erdos811.General.RainbowTriangle

open Finset SimpleGraph

namespace Erdos811Gen

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The triangle on the vertices `a, b, c` of `α`, all other vertices isolated. -/
def triangleGraph (a b c : α) : SimpleGraph α := fromEdgeSet {s(a, b), s(b, c), s(a, c)}

instance (a b c : α) : DecidableRel (triangleGraph a b c).Adj := by
  unfold triangleGraph; infer_instance

omit [Fintype α] [DecidableEq α] in
theorem triangleGraph_adj {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (triangleGraph a b c).Adj a b ∧ (triangleGraph a b c).Adj b c ∧ (triangleGraph a b c).Adj a c := by
  simp [triangleGraph, hab, hbc, hac]

omit [Fintype α] [DecidableEq α] in
theorem mem_edgeSet_triangleGraph {a b c : α} {e : Sym2 α} (he : e ∈ (triangleGraph a b c).edgeSet) :
    e = s(a, b) ∨ e = s(b, c) ∨ e = s(a, c) := by
  simp only [triangleGraph, edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_insert_iff,
    Set.mem_singleton_iff] at he
  exact he.1

omit [DecidableEq α] in
/-- An embedding with prescribed images of three distinct vertices (composing any embedding with three
transpositions). -/
theorem exists_embedding_three {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) {x y z : V}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (h : Fintype.card α ≤ Fintype.card V) :
    ∃ f : α ↪ V, f a = x ∧ f b = y ∧ f c = z := by
  obtain ⟨g₀⟩ := Function.Embedding.nonempty_of_card_le h
  let g₁ := g₀.trans (Equiv.swap (g₀ a) x).toEmbedding
  have h1a : g₁ a = x := by simp [g₁]
  let g₂ := g₁.trans (Equiv.swap (g₁ b) y).toEmbedding
  have h2b : g₂ b = y := by simp [g₂]
  have h2a : g₂ a = x := by
    have : x ≠ g₁ b := h1a ▸ g₁.injective.ne hab
    simp only [g₂, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, h1a]
    exact Equiv.swap_apply_of_ne_of_ne this hxy
  let g₃ := g₂.trans (Equiv.swap (g₂ c) z).toEmbedding
  refine ⟨g₃, ?_, ?_, by simp [g₃]⟩
  · have : x ≠ g₂ c := h2a ▸ g₂.injective.ne hac
    simp only [g₃, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, h2a]
    exact Equiv.swap_apply_of_ne_of_ne this hxz
  · have : y ≠ g₂ c := h2b ▸ g₂.injective.ne hbc
    simp only [g₃, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, h2b]
    exact Equiv.swap_apply_of_ne_of_ne this hyz

/-- With `m ≥ 3` colours and `d ≥ v(α)`, every balanced `m`-colouring of `K_{m d + 1}` contains a rainbow
copy of the triangle `abc` plus isolated vertices (by the forced rainbow triangle). -/
theorem inAnswerSetWith_triangleGraph {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) {m : ℕ}
    (hm : 3 ≤ m) : InAnswerSetWith (triangleGraph a b c) m := by
  have hα : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
  refine ⟨Fintype.card α, fun d hd χ hχ => ?_⟩
  obtain ⟨x, y, z, hxy, hyz, hxz, h1, h2, h3⟩ :=
    exists_rainbow_triangle hm (by omega) hχ (Fintype.card_fin _)
  have hcard : Fintype.card α ≤ Fintype.card (Fin (m * d + 1)) := by
    rw [Fintype.card_fin]
    have : d ≤ m * d := Nat.le_mul_of_pos_left d (by omega)
    omega
  obtain ⟨f, hfa, hfb, hfc⟩ := exists_embedding_three hab hbc hac hxy hyz hxz hcard
  refine ⟨f, ?_⟩
  rw [isRainbowCopy_iff_injOn]
  have e1 : edgeCol χ f s(a, b) = some (χ.get x y hxy) := by
    simp only [edgeCol_mk, hfa, hfb, pairCol_of_ne χ hxy]
  have e2 : edgeCol χ f s(b, c) = some (χ.get y z hyz) := by
    simp only [edgeCol_mk, hfb, hfc, pairCol_of_ne χ hyz]
  have e3 : edgeCol χ f s(a, c) = some (χ.get x z hxz) := by
    simp only [edgeCol_mk, hfa, hfc, pairCol_of_ne χ hxz]
  intro e he e' he' hc
  rcases mem_edgeSet_triangleGraph he with rfl | rfl | rfl <;>
    rcases mem_edgeSet_triangleGraph he' with rfl | rfl | rfl <;>
    simp only [e1, e2, e3, Option.some.injEq] at hc <;>
    first
    | rfl
    | exact absurd hc h1 | exact absurd hc h2 | exact absurd hc h3
    | exact absurd hc.symm h1 | exact absurd hc.symm h2 | exact absurd hc.symm h3

/-- A graph that peels to a triangle has at least three edges. -/
theorem three_le_card_edgeFinset {G : SimpleGraph α} [DecidableRel G.Adj] {a b c : α} (hab : a ≠ b)
    (hbc : b ≠ c) (hac : a ≠ c) (hle : triangleGraph a b c ≤ G) : 3 ≤ #G.edgeFinset := by
  obtain ⟨h1, h2, h3⟩ := triangleGraph_adj hab hbc hac
  have hsub : ({s(a, b), s(b, c), s(a, c)} : Finset (Sym2 α)) ⊆ G.edgeFinset := by
    intro e he
    simp only [mem_insert, mem_singleton] at he
    rw [mem_edgeFinset]
    rcases he with rfl | rfl | rfl
    · exact hle h1
    · exact hle h2
    · exact hle h3
  have h3 : #({s(a, b), s(b, c), s(a, c)} : Finset (Sym2 α)) = 3 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    all_goals simp [hab, hac, hbc, Ne.symm hab, Ne.symm hac]
  exact h3 ▸ card_le_card hsub

/-- **Graphs whose 2-core is a triangle are in the answer set.**

Let `G` be a graph on `α` and `a, b, c` distinct vertices such that `PeelsTo (triangleGraph a b c) G`:
deleting, repeatedly, the edges at a vertex with at most one neighbour, one can reduce `G` to the triangle
`abc` (all other vertices isolated). Equivalently, `G` is obtained from the triangle `abc` by repeatedly
attaching a pendant edge at a currently isolated vertex; i.e. `G` is `K₃` plus pendant trees plus forest
components plus isolated vertices; i.e. the 2-core of `G` is the triangle `abc`. Then `G ∈ 𝒜`: for
`d ≥ v(G)`, every balanced `e(G)`-colouring of `K_{e(G) d + 1}` contains a rainbow copy of `G`. -/
theorem inAnswerSet_of_peelsTo_triangleGraph {G : SimpleGraph α} [DecidableRel G.Adj] {a b c : α}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (hP : PeelsTo (triangleGraph a b c) G) :
    InAnswerSet G :=
  inAnswerSet_of_peelsTo hP
    (inAnswerSetWith_triangleGraph hab hbc hac (three_le_card_edgeFinset hab hbc hac hP.le))

/-- The same, up to isomorphism: if `G'` is isomorphic to a graph `G` that peels to a triangle, then
`G' ∈ 𝒜`. -/
theorem inAnswerSet_of_iso_peelsTo_triangleGraph {β : Type*} [Fintype β] [DecidableEq β]
    {G' : SimpleGraph β} [DecidableRel G'.Adj] {G : SimpleGraph α} [DecidableRel G.Adj] {a b c : α}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (hP : PeelsTo (triangleGraph a b c) G) (e : G ≃g G') :
    InAnswerSet G' :=
  inAnswerSet_of_iso e (inAnswerSet_of_peelsTo_triangleGraph hab hbc hac hP)

/-- Sanity check: `K₃` itself (`PeelsTo.refl`; compare lane L-FRAME's `inAnswerSet_K3`). -/
example : InAnswerSet (triangleGraph (0 : Fin 3) 1 2) :=
  inAnswerSet_of_peelsTo_triangleGraph (by decide) (by decide) (by decide) PeelsTo.refl

end Erdos811Gen
