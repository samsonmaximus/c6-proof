/-
Semantics of the certificate engine, part 2: the truth assignment of a configuration and the
soundness of the clauses that do not come from cuts (paper Theorem 5.3, clause families (1)–(4);
`prover/lanes/LQD/DPROOF.md` §3, Lemma 3.1; `prover/lanes/LBR/BRIDGE.md` Lemma 3.3).

A *configuration* assigns a word of the family to every word index.  Differently from the
documents, every word index always gets a word of `J` (a coverage word whose base class is empty
is an arbitrary word of `J`), so no variable has to be made false for "non-existing" nodes, and
the clauses of families (1) and (2) hold without trigger guards.
-/
import Erdos811.Engine.Mass

open MeasureTheory

set_option linter.unusedSectionVars false

namespace Erdos811.Engine

variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}

/-- Value of a row: `∑ c · μ_n(l)`. -/
noncomputable def rowVal (μ : Measure Ω) (I : Inst k) (wd : Wd k → Ω → Fin 6) (r : Row) : ℝ :=
  (r.entries.map fun e => (e.2.2 : ℝ) * μ.real (cls wd ((I.W e.1).zip e.2.1))).sum

/-- The row holds: `∑ c · μ_n(l) ≥ κ · λ`. -/
def RowHolds (μ : Measure Ω) (I : Inst k) (wd : Wd k → Ω → Fin 6) (r : Row) : Prop :=
  (r.kappa : ℝ) / 6 ≤ rowVal μ I wd r

/-- A configuration of the instance `I` in the family `J` with pair of record `(u, v)`:
`wd` assigns words of `J` to the word indices, `u` and `v` to `0` and `1`; the support of the
table of `(u, v)` lies in `I.S` and contains `I.pos`; every coverage word covers its base class in its colour whenever the base class
has positive mass (paper Lemma 5.1); the hypotheses and the mixed rows hold. -/
structure Ctx (μ : Measure Ω) (J : Set (Ω → Fin 6)) (u v : Ω → Fin 6) (I : Inst k)
    (wd : Wd k → Ω → Fin 6) : Prop where
  bal : ∀ w ∈ J, IsBalancedWord μ w
  rf : RainbowFree μ J
  record : IsRecord μ J u v
  supp : ∀ a b, 0 < table μ u v a b → (a, b) ∈ I.S
  pos : ∀ a b, (a, b) ∈ I.pos → 0 < table μ u v a b
  mem : ∀ w, wd w ∈ J
  w0 : wd 0 = u
  w1 : wd 1 = v
  cover : ∀ (j : ℕ) (d : WordDef k), I.defs[j]? = some d → Present μ wd d.base → Present μ wd (d.cov j)
  hyp : ∀ (i : ℕ) (r : Row), I.hyps[i]? = some r → RowHolds μ I wd r
  mrow : ∀ (i : ℕ) (r : Row), I.mrows[i]? = some r → RowHolds μ I wd r

/-- The truth value of a variable in a configuration (paper, proof of Theorem 5.3: "read off the
truth values from the actual words"). -/
def val (μ : Measure Ω) (I : Inst k) (wd : Wd k → Ω → Fin 6) : Var k → Prop
  | .Q i j a b => 0 < table μ (wd i) (wd j) a b
  | .G i j => agr μ (wd 0) (wd 1) ≤ agr μ (wd i) (wd j)
  | .sel i j m => ∀ a b, 0 < table μ (wd i) (wd j) a b → inMask m a b = true
  | .A n l => Present μ wd ((I.W n).zip l)

/-- The truth value of a literal. -/
def litVal (μ : Measure Ω) (I : Inst k) (wd : Wd k → Ω → Fin 6) (lit : Lit k) : Prop :=
  lit.1 = true ↔ val μ I wd lit.2

/-- The clause is satisfied. -/
def Sat (μ : Measure Ω) (I : Inst k) (wd : Wd k → Ω → Fin 6) (c : List (Lit k)) : Prop :=
  ∃ lit ∈ c, litVal μ I wd lit

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {J : Set (Ω → Fin 6)} {u v : Ω → Fin 6}
  {I : Inst k} {wd : Wd k → Ω → Fin 6}

theorem Ctx.meas (C : Ctx μ J u v I wd) (w : Wd k) : Measurable (wd w) := (C.bal _ (C.mem w)).1

theorem Ctx.row_holds (C : Ctx μ J u v I wd) (t : RowT) : RowHolds μ I wd (I.row t) := by
  unfold Inst.row
  cases hm : t.mixed
  · cases hr : I.hyps[t.r]? with
    | none => simp [RowHolds, rowVal]
    | some r => simpa [hr] using C.hyp _ r hr
  · cases hr : I.mrows[t.r]? with
    | none => simp [RowHolds, rowVal]
    | some r => simpa [hr] using C.mrow _ r hr

/-- A cell of `pos` is present at the root. -/
theorem Ctx.present_root (C : Ctx μ J u v I wd) {a b : Col} (h : (a, b) ∈ I.pos) :
    Present μ wd [(0, a), (1, b)] := by
  have h1 := C.pos a b h
  have : cls wd [((0 : Wd k), a), (1, b)] = {x | u x = a ∧ v x = b} := by
    ext x
    simp [cls, C.w0, C.w1]
  rw [Present, this]
  exact h1

/-! ### Legality of an instance, unpacked -/

theorem Inst.legal_word {d j : ℕ} {wdef : WordDef k} (h : I.legal d = true)
    (hj : I.defs[j]? = some wdef) : wdef.legal I d j = true := by
  simp only [Inst.legal, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  have hj' : j < I.defs.size := by
    by_contra hcon
    rw [Array.getElem?_eq_none (by omega)] at hj
    cases hj
  have := h.1.1.2 j hj'
  rw [hj] at this
  exact this

theorem Inst.legal_size {d : ℕ} (h : I.legal d = true) : I.defs.size ≤ k := by
  simp only [Inst.legal, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1

theorem Inst.legal_root {d : ℕ} (h : I.legal d = true) : I.W 0 = [0, 1] := by
  simp only [Inst.legal, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

theorem Inst.legal_node {d n : ℕ} (h : I.legal d = true) (hn : n < I.nodes.size) :
    ∃ rest, I.W n = 0 :: 1 :: rest := by
  simp only [Inst.legal, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  have := h.2 n hn
  split at this
  · rename_i x y rest heq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨rest, by rw [heq, this.1, this.2]⟩
  · cases this

/-! ### Guards -/

/-- If the guard literals of a coverage word are true, its coverage type is present. -/
theorem guard_sound (C : Ctx μ J u v I wd) {d : ℕ} (hl : I.legal d = true) :
    ∀ (j : ℕ) (wdef : WordDef k), I.defs[j]? = some wdef →
      (∀ g ∈ wdef.guard, Present μ wd ((I.W g.1).zip g.2)) → Present μ wd (wdef.cov j) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro wdef hj hg
    refine C.cover j wdef hj ?_
    have hleg := Inst.legal_word hl hj
    unfold WordDef.legal at hleg
    simp only [Bool.and_eq_true] at hleg
    obtain ⟨-, hjust⟩ := hleg
    split at hjust
    · -- root
      split at hjust
      · rename_i x a y b heq
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hjust
        rw [heq, hjust.1.1, hjust.1.2]
        exact C.present_root hjust.2
      · cases hjust
    · -- marg
      rename_i y _
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hjust
      obtain ⟨hy, hm⟩ := hjust
      split at hm
      · rename_i d' hd'
        simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hm
        have := ih y hy d' hd' (fun g hg' => hg g (hm.2 g hg'))
        exact this.mono hm.1
      · cases hm
    · -- trig
      rename_i n l _
      simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hjust
      exact (hg (n, l) hjust.2).mono hjust.1

/-! ### Soundness of the base clauses -/

theorem root_sound (C : Ctx μ J u v I wd) {a b : Col} {cl : List (Lit k)}
    (h : rootClause I a b = some cl) : Sat μ I wd cl := by
  unfold rootClause at h
  split_ifs at h with hS hp
  · cases h
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    simp only [litVal, val, C.w0, C.w1, true_iff]
    exact C.pos a b hp
  · cases h
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    simp only [litVal, val, C.w0, C.w1]
    constructor
    · intro h; cases h
    · intro hq; exact absurd (C.supp a b hq) hS

/-- The cells of the table of `(u, v)` are the types of the root. -/
theorem root_cls (C : Ctx μ J u v I wd) {d : ℕ} (hl : I.legal d = true) (a b : Col) :
    μ.real (cls wd ((I.W 0).zip [a, b])) = table μ u v a b := by
  rw [Inst.legal_root hl]
  unfold table
  congr 1
  ext x
  simp [cls, C.w0, C.w1]

theorem rootA_sound (C : Ctx μ J u v I wd) {d : ℕ} (hl : I.legal d = true) (a b : Col) :
    Sat μ I wd (rootAClause a b) := by
  by_cases hq : 0 < table μ u v a b
  · refine ⟨(true, Var.A 0 [a, b]), by simp [rootAClause], ?_⟩
    simp only [litVal, val, true_iff, Present]
    rw [root_cls C hl]
    exact hq
  · refine ⟨(false, Var.Q 0 1 a b), by simp [rootAClause], ?_⟩
    simpa [litVal, val, C.w0, C.w1] using hq

theorem rf_sound (C : Ctx μ J u v I wd) {i j l : Wd k} {a b c d e f : Col} {cl : List (Lit k)}
    (h : rfClause i j l a b c d e f = some cl) : Sat μ I wd cl := by
  unfold rfClause at h
  split_ifs at h with hn
  cases h
  have hrf := C.rf _ (C.mem i) _ (C.mem j) _ (C.mem l) a b c d e f hn
  by_cases h1 : 0 < table μ (wd i) (wd l) a f
  · by_cases h2 : 0 < table μ (wd i) (wd j) b c
    · have h3 : ¬0 < table μ (wd j) (wd l) d e := fun h3 => hrf ⟨h1, h2, h3⟩
      exact ⟨(false, Var.Q j l d e), by simp, by simpa [litVal, val] using h3⟩
    · exact ⟨(false, Var.Q i j b c), by simp, by simpa [litVal, val] using h2⟩
  · exact ⟨(false, Var.Q i l a f), by simp, by simpa [litVal, val] using h1⟩

theorem rec_sound (C : Ctx μ J u v I wd) (i j : Wd k) : Sat μ I wd (recClause i j) := by
  rcases C.record.2.2.2 _ (C.mem i) _ (C.mem j) with hsc | hagr
  · obtain ⟨m, hm, h⟩ := isSC_iff_mask.mp hsc
    refine ⟨(true, Var.sel i j m), ?_, by simpa [litVal, val] using h⟩
    simp only [recClause, List.mem_cons, List.mem_map, List.mem_range]
    exact Or.inr ⟨m, hm, rfl⟩
  · refine ⟨(true, Var.G i j), by simp [recClause], ?_⟩
    simpa [litVal, val, C.w0, C.w1] using hagr

theorem sel_sound {i j : Wd k} {m : ℕ} {a b : Col} {cl : List (Lit k)}
    (h : selClause i j m a b = some cl) : Sat μ I wd cl := by
  unfold selClause at h
  split_ifs at h with hm
  cases h
  by_cases hs : val μ I wd (Var.sel i j m)
  · refine ⟨(false, Var.Q i j a b), by simp, ?_⟩
    simp only [litVal, val]
    constructor
    · intro h; cases h
    · intro hq; exact absurd (hs a b hq) hm
  · exact ⟨(false, Var.sel i j m), by simp, by simpa [litVal] using hs⟩

theorem presQ_sound {n : ℕ} {l : List Col} {i j : Wd k} {a b : Col} {cl : List (Lit k)}
    (h : presQClause I n l i j a b = some cl) : Sat μ I wd cl := by
  unfold presQClause at h
  simp only at h
  split_ifs at h with hz
  cases h
  simp only [Bool.and_eq_true, List.contains_iff_mem] at hz
  by_cases hA : Present μ wd ((I.W n).zip l)
  · refine ⟨(true, Var.Q i j a b), by simp, ?_⟩
    simp only [litVal, val, true_iff]
    exact lt_of_lt_of_le hA (measureReal_mono fun x hx => ⟨hx _ hz.1, hx _ hz.2⟩)
  · exact ⟨(false, Var.A n l), by simp, by simpa [litVal, val] using hA⟩

theorem presA_sound {n p : ℕ} {l l' : List Col} {cl : List (Lit k)}
    (h : presAClause I n l p l' = some cl) : Sat μ I wd cl := by
  unfold presAClause at h
  simp only at h
  split_ifs at h with hz
  cases h
  simp only [List.all_eq_true, List.contains_iff_mem] at hz
  by_cases hA : Present μ wd ((I.W n).zip l)
  · exact ⟨(true, Var.A p l'), by simp, by simpa [litVal, val] using hA.mono hz⟩
  · exact ⟨(false, Var.A n l), by simp, by simpa [litVal, val] using hA⟩

/-- The requirement of a node: either one of its guard literals (negated triggers) is true, or
the requirement type is present. -/
theorem req_present (C : Ctx μ J u v I wd) {d : ℕ} (hl : I.legal d = true) {n y : ℕ}
    {l : List Col} {nd : NodeDef k} (hn : I.nodes[n]? = some nd) (hr : nd.req = some (l, y))
    (hsome : (reqClause I n).isSome = true) :
    (∃ lit ∈ reqGuard I n, litVal μ I wd lit) ∨ Present μ wd ((I.W n).zip l) := by
  unfold reqClause at hsome
  simp only [hn, hr] at hsome
  cases hd : I.defs[y]? with
  | none => simp [hd] at hsome
  | some wdef =>
    simp only [hd] at hsome
    by_cases hall : (nd.ws.zip l).all (wdef.cov y).contains = true
    swap
    · simp [hall] at hsome
    simp only [List.all_eq_true, List.contains_iff_mem] at hall
    have hW : I.W n = nd.ws := by simp [Inst.W, hn]
    have hG : reqGuard I n = wdef.guard.map fun g => ((false, Var.A g.1 g.2) : Lit k) := by
      simp [reqGuard, hn, hr, hd]
    by_cases hg : ∀ g ∈ wdef.guard, Present μ wd ((I.W g.1).zip g.2)
    · right
      rw [hW]
      exact (guard_sound C hl y wdef hd hg).mono hall
    · left
      push Not at hg
      obtain ⟨g, hgm, hgn⟩ := hg
      refine ⟨(false, Var.A g.1 g.2), ?_, by simpa [litVal, val] using hgn⟩
      rw [hG]
      exact List.mem_map.mpr ⟨g, hgm, rfl⟩

theorem req_sound (C : Ctx μ J u v I wd) {d : ℕ} (hl : I.legal d = true) {n : ℕ}
    {cl : List (Lit k)} (h : reqClause I n = some cl) : Sat μ I wd cl := by
  have hsome : (reqClause I n).isSome = true := by rw [h]; rfl
  unfold reqClause at h
  cases hn : I.nodes[n]? with
  | none => simp [hn] at h
  | some nd =>
    simp only [hn] at h
    cases hr : nd.req with
    | none => simp [hr] at h
    | some ly =>
      obtain ⟨l, y⟩ := ly
      simp only [hr] at h
      cases hd : I.defs[y]? with
      | none => simp [hd] at h
      | some wdef =>
        simp only [hd] at h
        split_ifs at h
        cases h
        rcases req_present C hl hn hr hsome with ⟨lit, hlit, hv⟩ | hp
        · exact ⟨lit, List.mem_cons_of_mem _ hlit, hv⟩
        · exact ⟨(true, Var.A n l), by simp, by simpa [litVal, val] using hp⟩

theorem mem_allLists : ∀ (l : List Col), l ∈ allLists l.length
  | [] => by simp [allLists]
  | a :: l => by
    simp only [List.length_cons, allLists, List.mem_flatMap, List.mem_map, List.mem_finRange,
      true_and]
    exact ⟨l, mem_allLists l, a, rfl⟩

theorem mem_zip_map_self {α β : Type*} (f : α → β) :
    ∀ (ws : List α) (w : α), w ∈ ws → (w, f w) ∈ ws.zip (ws.map f)
  | [], _, h => by simp at h
  | a :: ws, w, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · simp only [List.map_cons, List.zip_cons_cons, List.mem_cons]
      exact Or.inr (mem_zip_map_self f ws w h)

theorem mem_extLists (cand : Wd k → List Col) (τ : Ty k) (h : ∀ w, τ w ∈ cand w) :
    ∀ ws : List (Wd k), ws.map τ ∈ extLists cand ws
  | [] => by simp [extLists]
  | w :: ws => by
    simp only [List.map_cons, extLists, List.mem_flatMap, List.mem_map]
    exact ⟨τ w, h w, ws.map τ, mem_extLists cand τ h ws, rfl⟩

/-- (F1) A present type of a node extends to a present type of a node with more words. -/
theorem ext_sound (C : Ctx μ J u v I wd) {n p : ℕ} {l : List Col} {cl : List (Lit k)}
    (h : extClause I n l p = some cl) : Sat μ I wd cl := by
  classical
  unfold extClause at h
  split_ifs at h with hsub
  cases h
  simp only [List.all_eq_true, List.contains_iff_mem] at hsub
  by_cases hA : Present μ wd ((I.W n).zip l)
  · let P : Ty k → Prop := fun τ => ∀ q ∈ (I.W n).zip l, τ q.1 = q.2
    have hset : {x | P (typ wd (I.W p) x)} = cls wd ((I.W n).zip l) := by
      ext x
      simp only [Set.mem_ofPred_eq, cls, P]
      refine forall_congr' fun q => forall_congr' fun hq => ?_
      have : q.1 ∈ I.W p := hsub _ (List.of_mem_zip hq).1
      simp [typ, this]
    have hsum := sum_ite_mass (μ := μ) C.meas (I.W p) P
    rw [hset] at hsum
    have hex : ∃ τ, P τ ∧ 0 < mass μ wd (I.W p) τ := by
      by_contra hcon
      push Not at hcon
      have hle : ∑ τ, (if P τ then mass μ wd (I.W p) τ else 0) ≤ 0 :=
        Finset.sum_nonpos fun τ _ => by
          split_ifs with hP
          · exact hcon τ hP
          · exact le_rfl
      unfold Present at hA
      linarith
    obtain ⟨τ, hP, hm⟩ := hex
    refine ⟨(true, Var.A p ((I.W p).map τ)), ?_, ?_⟩
    · refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(I.W p).map τ, ?_, rfl⟩)
      refine mem_extLists _ τ (fun w => ?_) (I.W p)
      simp only [List.mem_filter, List.mem_finRange, true_and, List.all_eq_true, Bool.or_eq_true,
        bne_iff_ne, ne_eq, beq_iff_eq]
      intro q hq
      by_cases hqw : q.1 = w
      · right
        rw [← hqw]
        exact (hP q hq).symm
      · left
        exact hqw
    · simp only [litVal, val, true_iff]
      exact lt_of_lt_of_le hm (measureReal_mono (typ_preimage_subset_cls _ _))
  · exact ⟨(false, Var.A n l), by simp, by simpa [litVal, val] using hA⟩

/-- Soundness of every clause built from a descriptor. -/
theorem build_sound (C : Ctx μ J u v I wd) {d : ℕ} (hl : I.legal d = true) (ds : Desc k)
    {cl : List (Lit k)} (h : build I ds = some cl) : Sat μ I wd cl := by
  cases ds with
  | root a b => exact root_sound C h
  | rootA a b => cases h; exact rootA_sound C hl a b
  | ext n l p => exact ext_sound C h
  | rf i j l a b c d e f => exact rf_sound C h
  | record i j => cases h; exact rec_sound C i j
  | sel i j m a b => exact sel_sound h
  | presQ n l i j a b => exact presQ_sound h
  | presA n l p l' => exact presA_sound h
  | req n => exact req_sound C hl h

end Erdos811.Engine
