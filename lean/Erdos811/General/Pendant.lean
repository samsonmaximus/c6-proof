/-
Pendant extension and peeling (lane L-LEANFAM; the finite, "exact" half of FRAMEWORK Thm 2.5(2)).

* `edgeCol χ f e`: the colour (as an `Option`) of the image under `f` of a pair `e : Sym2 α`;
  `isRainbowCopy_iff_injOn`: `f` is a rainbow copy of `G` iff `edgeCol χ f` is injective on the edges of `G`.
* `hasRainbow_of_pendant` (**pendant extension**): if `v` has at most one neighbour in `G`, the colouring is
  balanced with `d ≥ v(G)` and has at least `e(G)` colours, then a rainbow copy of `G − v` (the edges at `v`
  deleted, `v` kept as an isolated vertex) gives a rainbow copy of `G`. (`v` is re-embedded at a fresh vertex
  joined to the image of its neighbour by an unused colour.)
* `PeelsTo H G`: `H` arises from `G` by repeatedly deleting the edges at a vertex with at most one neighbour
  (same vertex type); equivalently `G` arises from `H` by repeatedly attaching a pendant edge at a vertex
  that is isolated in the current graph.
* `hasRainbow_of_peelsTo`, `inAnswerSetWith_of_peelsTo`, `inAnswerSet_of_peelsTo`: transfer along peeling.
* `inAnswerSetWith_of_iso`, `inAnswerSet_of_iso`: both predicates are invariant under graph isomorphism.
-/
import Erdos811.General.Basic

open Finset SimpleGraph

namespace Erdos811Gen

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {β : Type*} [Fintype β] [DecidableEq β]
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {K : Type*}

/-- The colour of the pair `x y` of vertices of `K_n` (`none` on the diagonal). -/
def pairCol (χ : TopEdgeLabeling V K) (x y : V) : Option K :=
  if h : x ≠ y then some (χ.get x y h) else none

set_option linter.unusedSectionVars false

theorem pairCol_of_ne (χ : TopEdgeLabeling V K) {x y : V} (h : x ≠ y) :
    pairCol χ x y = some (χ.get x y h) := dite_eq_left_of_eq_true (eq_true h)

theorem pairCol_comm (χ : TopEdgeLabeling V K) (x y : V) : pairCol χ x y = pairCol χ y x := by
  by_cases h : x = y
  · subst h; rfl
  · rw [pairCol_of_ne χ h, pairCol_of_ne χ (Ne.symm h), EdgeLabeling.get_comm]

/-- The colour of the image under `f` of the pair `e`. -/
def edgeCol (χ : TopEdgeLabeling V K) (f : α → V) : Sym2 α → Option K :=
  Sym2.lift ⟨fun a b => pairCol χ (f a) (f b), fun a b => pairCol_comm χ (f a) (f b)⟩

@[simp] theorem edgeCol_mk (χ : TopEdgeLabeling V K) (f : α → V) (a b : α) :
    edgeCol χ f s(a, b) = pairCol χ (f a) (f b) := rfl

/-- Rainbow copies are the embeddings whose edge colouring is injective on `E(G)`. -/
theorem isRainbowCopy_iff_injOn (G : SimpleGraph α) (χ : TopEdgeLabeling V K) (f : α ↪ V) :
    IsRainbowCopy G χ f ↔ Set.InjOn (edgeCol χ f) G.edgeSet := by
  constructor
  · intro hf e he e' he' hc
    induction e using Sym2.ind with | h u v => ?_
    induction e' using Sym2.ind with | h u' v' => ?_
    rw [mem_edgeSet] at he he'
    simp only [edgeCol_mk, pairCol_of_ne χ (f.injective.ne he.ne),
      pairCol_of_ne χ (f.injective.ne he'.ne), Option.some.injEq] at hc
    exact hf he he' hc
  · intro hf u v u' v' h h' hc
    apply hf (G.mem_edgeSet.mpr h) (G.mem_edgeSet.mpr h')
    simp only [edgeCol_mk, pairCol_of_ne χ (f.injective.ne h.ne),
      pairCol_of_ne χ (f.injective.ne h'.ne), hc]

/-- An edge of `G` either avoids `v` (so is an edge of `G.deleteIncidenceSet v`) or is `s(v, w)` for the
unique neighbour `w` of `v`. -/
theorem mem_edgeSet_cases {G : SimpleGraph α} {v w : α} (hw : G.Adj v w)
    (huniq : ∀ w', G.Adj v w' → w' = w) {e : Sym2 α} (he : e ∈ G.edgeSet) :
    e = s(v, w) ∨ e ∈ (G.deleteIncidenceSet v).edgeSet := by
  induction e using Sym2.ind with | h a b => ?_
  rw [mem_edgeSet] at he
  by_cases ha : a = v
  · subst ha; left; rw [huniq b he]
  by_cases hb : b = v
  · subst hb; left; rw [huniq a he.symm, Sym2.eq_swap]
  right
  rw [mem_edgeSet, deleteIncidenceSet_adj]
  exact ⟨he, ha, hb⟩

/-- **Pendant extension.** Let `v` be a vertex with at most one neighbour in `G`. If `χ` is a balanced
`m`-colouring with `d ≥ v(G)` and `m ≥ e(G)`, then a rainbow copy of `G − v` (`G` with the edges at `v`
deleted, `v` kept as an isolated vertex) yields a rainbow copy of `G`. -/
theorem hasRainbow_of_pendant {G : SimpleGraph α} [DecidableRel G.Adj] {v : α}
    (hv : ∀ w w', G.Adj v w → G.Adj v w' → w = w') {m d : ℕ} {χ : TopEdgeLabeling V (Fin m)}
    (hχ : Balanced d χ) (hd : Fintype.card α ≤ d) (hm : #G.edgeFinset ≤ m)
    (h : HasRainbow (G.deleteIncidenceSet v) χ) : HasRainbow G χ := by
  by_cases hw : ∃ w, G.Adj v w
  swap
  · -- `v` is isolated: nothing to do
    push Not at hw
    have hG : G.deleteIncidenceSet v = G := by
      ext a b
      rw [deleteIncidenceSet_adj]
      constructor
      · exact fun h => h.1
      · intro hab
        refine ⟨hab, ?_, ?_⟩
        · rintro rfl; exact hw b hab
        · rintro rfl; exact hw a hab.symm
    rwa [hG] at h
  obtain ⟨w, hw⟩ := hw
  have huniq : ∀ w', G.Adj v w' → w' = w := fun w' h' => hv w' w h' hw
  have hdeg : G.degree v = 1 := by
    rw [degree_eq_one_iff_existsUnique_adj]
    exact ⟨w, hw, huniq⟩
  have hcard' : #(G.deleteIncidenceSet v).edgeFinset + 1 ≤ m := by
    have hpos : 0 < #G.edgeFinset := card_pos.mpr ⟨s(v, w), G.mem_edgeFinset.mpr hw⟩
    rw [card_edgeFinset_deleteIncidenceSet, hdeg]
    omega
  obtain ⟨f, hf⟩ := h
  rw [isRainbowCopy_iff_injOn] at hf
  -- an unused colour
  set used := (G.deleteIncidenceSet v).edgeFinset.image (edgeCol χ f) with hused
  have hlt : #used < #((univ : Finset (Fin m)).image some) := by
    rw [card_image_of_injective _ (Option.some_injective _), card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt card_image_le (by omega)
  obtain ⟨_, hc, hcu⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨c, -, rfl⟩ := mem_image.mp hc
  -- a fresh vertex joined to `f w` in colour `c`
  set N : Finset V := {y : V | ∃ h : f w ≠ y, χ.get (f w) y h = c} with hN
  have hNc : #N = d := (balanced_iff_card d χ).mp hχ c (f w)
  set U : Finset V := (univ.erase v).image f with hU
  have hUc : #U < #N := by
    have h1 : #U ≤ #(univ.erase v) := card_image_le
    rw [card_erase_of_mem (mem_univ v), card_univ] at h1
    have : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨v⟩
    omega
  obtain ⟨y, hyN, hyU⟩ := exists_mem_notMem_of_card_lt_card hUc
  have hyN' : ∃ h : f w ≠ y, χ.get (f w) y h = c := by simpa [hN] using hyN
  have hyU' : ∀ a, a ≠ v → f a ≠ y := by
    intro a ha hfa
    exact hyU (mem_image.mpr ⟨a, mem_erase.mpr ⟨ha, mem_univ a⟩, hfa⟩)
  let g : α → V := Function.update f v y
  have g_v : g v = y := Function.update_self v y f
  have g_ne : ∀ a, a ≠ v → g a = f a := fun a ha => Function.update_of_ne ha y f
  have g_inj : Function.Injective g := by
    intro a b hab
    by_cases ha : a = v
    · by_cases hb : b = v
      · rw [ha, hb]
      · rw [ha, g_v, g_ne b hb] at hab; exact absurd hab.symm (hyU' b hb)
    · by_cases hb : b = v
      · rw [hb, g_v, g_ne a ha] at hab; exact absurd hab (hyU' a ha)
      · rw [g_ne a ha, g_ne b hb] at hab; exact f.injective hab
  refine ⟨⟨g, g_inj⟩, ?_⟩
  rw [isRainbowCopy_iff_injOn]
  have hwv : w ≠ v := hw.ne.symm
  -- colours of the edges of `G − v` are unchanged, the new edge has colour `c`
  have hcol' : ∀ e ∈ (G.deleteIncidenceSet v).edgeSet, edgeCol χ g e = edgeCol χ f e := by
    intro e he
    induction e using Sym2.ind with | h a b => ?_
    rw [mem_edgeSet, deleteIncidenceSet_adj] at he
    simp only [edgeCol_mk]
    rw [g_ne a he.2.1, g_ne b he.2.2]
  have hcolv : edgeCol χ g s(v, w) = some c := by
    obtain ⟨hne, hcy⟩ := hyN'
    simp only [edgeCol_mk]
    rw [g_v, g_ne w hwv, pairCol_comm, pairCol_of_ne χ hne, hcy]
  have hnew : ∀ e ∈ (G.deleteIncidenceSet v).edgeSet, edgeCol χ g e ≠ some c := by
    intro e he hce
    apply hcu
    rw [← hce, hcol' e he]
    exact mem_image.mpr ⟨e, (G.deleteIncidenceSet v).mem_edgeFinset.mpr he, rfl⟩
  intro e he e' he' hce
  change edgeCol χ g e = edgeCol χ g e' at hce
  rcases mem_edgeSet_cases hw huniq he with rfl | h1 <;>
    rcases mem_edgeSet_cases hw huniq he' with rfl | h2
  · rfl
  · exact absurd (hce.symm.trans hcolv) (hnew _ h2)
  · exact absurd (hce.trans hcolv) (hnew _ h1)
  · rw [hcol' _ h1, hcol' _ h2] at hce
    exact hf h1 h2 hce

/-- `PeelsTo H G`: `H` is obtained from `G` by repeatedly choosing a vertex with at most one neighbour and
deleting the edges at it (the vertex set stays the same; deleted vertices become isolated).

Read backwards: `G` is obtained from `H` by repeatedly attaching a pendant edge from a vertex that is
isolated in the current graph to any other vertex. So, up to isomorphism (`inAnswerSet_of_iso`), the
graphs `G` with `PeelsTo H G` and `H` = (a graph `H₀` plus isolated vertices) are exactly the graphs
obtained from `H₀` by repeatedly adding pendant edges and isolated vertices. If `H₀` has minimum degree
`≥ 2`, this says that the 2-core of `G` is `H₀`. -/
inductive PeelsTo (H : SimpleGraph α) : SimpleGraph α → Prop
  | refl : PeelsTo H H
  | step {G : SimpleGraph α} (v : α) (hv : ∀ w w', G.Adj v w → G.Adj v w' → w = w')
      (h : PeelsTo H (G.deleteIncidenceSet v)) : PeelsTo H G

/-- Peeling only deletes edges. -/
theorem PeelsTo.le {H G : SimpleGraph α} (h : PeelsTo H G) : H ≤ G := by
  induction h with
  | refl => exact le_rfl
  | step v _ _ ih => exact ih.trans (deleteIncidenceSet_le _ v)

theorem PeelsTo.trans {H G G' : SimpleGraph α} (h₁ : PeelsTo H G) (h₂ : PeelsTo G G') :
    PeelsTo H G' := by
  induction h₂ with
  | refl => exact h₁
  | step v hv _ ih => exact PeelsTo.step v hv ih

theorem hasRainbow_of_peelsTo_aux {H G : SimpleGraph α} (hP : PeelsTo H G) {m d : ℕ}
    {χ : TopEdgeLabeling V (Fin m)} (hχ : Balanced d χ) (hd : Fintype.card α ≤ d)
    (hH : HasRainbow H χ) : ∀ [DecidableRel G.Adj], #G.edgeFinset ≤ m → HasRainbow G χ := by
  induction hP with
  | refl => exact fun _ => hH
  | @step G v hv _ ih =>
    intro _ hm
    refine hasRainbow_of_pendant hv hχ hd hm (ih ?_)
    rw [card_edgeFinset_deleteIncidenceSet]
    omega

/-- **Peeling transfer (one colouring).** If `H` is obtained from `G` by peeling, `χ` is a balanced
`m`-colouring with `d ≥ v(G)` and `m ≥ e(G)`, then a rainbow copy of `H` gives a rainbow copy of `G`. -/
theorem hasRainbow_of_peelsTo {H G : SimpleGraph α} [DecidableRel G.Adj] (hP : PeelsTo H G) {m d : ℕ}
    {χ : TopEdgeLabeling V (Fin m)} (hχ : Balanced d χ) (hd : Fintype.card α ≤ d)
    (hm : #G.edgeFinset ≤ m) (hH : HasRainbow H χ) : HasRainbow G χ :=
  hasRainbow_of_peelsTo_aux hP hχ hd hH hm

/-- **Peeling transfer.** If `H` is obtained from `G` by peeling and `m ≥ e(G)`, then
`InAnswerSetWith H m` implies `InAnswerSetWith G m`. -/
theorem inAnswerSetWith_of_peelsTo {H G : SimpleGraph α} [DecidableRel G.Adj] (hP : PeelsTo H G)
    {m : ℕ} (hm : #G.edgeFinset ≤ m) (hH : InAnswerSetWith H m) : InAnswerSetWith G m := by
  obtain ⟨d₀, hd₀⟩ := hH
  refine ⟨max d₀ (Fintype.card α), fun d hd χ hχ => ?_⟩
  exact hasRainbow_of_peelsTo hP hχ (le_of_max_le_right hd) hm (hd₀ d (le_of_max_le_left hd) χ hχ)

/-- **2-core reduction, finite form (FRAMEWORK Thm 2.5(2) "if").** If `H` is obtained from `G` by
peeling and, for all large `d`, every balanced `e(G)`-colouring of `K_{e(G) d + 1}` has a rainbow `H`,
then `G` is in the answer set. -/
theorem inAnswerSet_of_peelsTo {H G : SimpleGraph α} [DecidableRel G.Adj] (hP : PeelsTo H G)
    (hH : InAnswerSetWith H #G.edgeFinset) : InAnswerSet G :=
  inAnswerSetWith_of_peelsTo hP le_rfl hH

/-- Rainbow copies are transported along graph isomorphisms. -/
theorem hasRainbow_of_iso {G : SimpleGraph α} {G' : SimpleGraph β} (e : G ≃g G')
    {χ : TopEdgeLabeling V K} (h : HasRainbow G χ) : HasRainbow G' χ := by
  obtain ⟨f, hf⟩ := h
  refine ⟨e.symm.toEquiv.toEmbedding.trans f, ?_⟩
  intro u v u' v' huv huv' hc
  have h1 : G.Adj (e.symm u) (e.symm v) := e.symm.map_adj_iff.mpr huv
  have h2 : G.Adj (e.symm u') (e.symm v') := e.symm.map_adj_iff.mpr huv'
  have := hf h1 h2 hc
  have := congrArg (Sym2.map e) this
  simpa using this

theorem inAnswerSetWith_of_iso {G : SimpleGraph α} {G' : SimpleGraph β} (e : G ≃g G') {m : ℕ}
    (h : InAnswerSetWith G m) : InAnswerSetWith G' m := by
  obtain ⟨d₀, hd₀⟩ := h
  exact ⟨d₀, fun d hd χ hχ => hasRainbow_of_iso e (hd₀ d hd χ hχ)⟩

/-- The answer set is closed under graph isomorphism. -/
theorem inAnswerSet_of_iso {G : SimpleGraph α} [DecidableRel G.Adj] {G' : SimpleGraph β}
    [DecidableRel G'.Adj] (e : G ≃g G') (h : InAnswerSet G) : InAnswerSet G' := by
  unfold InAnswerSet at h ⊢
  rw [← e.card_edgeFinset_eq]
  exact inAnswerSetWith_of_iso e h

end Erdos811Gen
