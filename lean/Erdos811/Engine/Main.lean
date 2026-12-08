/-
The certificate engine: the configuration lemma (paper Lemma 5.1, with Remark 3.7 for several
words on one class), the link to the DIMACS clause list, and the soundness theorem of the
checker (paper Theorem 5.3).
-/
import Erdos811.Engine.CutSound

open MeasureTheory

set_option linter.unusedSectionVars false

namespace Erdos811.Engine

variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {J : Set (Ω → Fin 6)} {u v : Ω → Fin 6}
  {I : Inst k}

/-! ### The configuration lemma -/

theorem cls_update {wd : Wd k → Ω → Fin 6} {L : List (Wd k × Col)} {x : Wd k}
    (w : Ω → Fin 6) (h : ∀ p ∈ L, p.1 ≠ x) : cls (Function.update wd x w) L = cls wd L := by
  ext y
  simp only [cls, Set.mem_ofPred_eq]
  refine forall_congr' fun p => forall_congr' fun hp => ?_
  rw [Function.update_of_ne (h p hp)]

theorem WordDef.legal_base {d j : ℕ} {wdef : WordDef k} (h : wdef.legal I d j = true) :
    wdef.base.length ≤ d ∧ ∀ p ∈ wdef.base, p.1.val < j + 2 := by
  unfold WordDef.legal at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1, h.1.2⟩

theorem wix_val {j : ℕ} (h : j < k) : (wix k j).val = j + 2 := by
  simp [wix, h]

/-- **Configuration lemma with a free choice** (paper Lemma 5.1, "existence, with a free
choice").  In a `d`-covering family, suppose words of the family are given (`wd0`) such that the
first `m0` coverage words of a legal instance of coverage depth at most `d` cover their base
classes.  Then words of the family can be chosen for the other coverage words, in order, so that
every coverage word covers its base class in its colour whenever the base class has positive
mass; the first `m0` coverage words are not changed.  The base of a word may contain earlier
coverage words with their colours: this is how "several words on one class" are chosen (paper
Remark 3.7). -/
theorem exists_config_from {d : ℕ} (hl : I.legal d = true) (hcov : Covering μ d J)
    (m0 : ℕ) (wd0 : Wd k → Ω → Fin 6) (hmem0 : ∀ w, wd0 w ∈ J) (h00 : wd0 0 = u)
    (h01 : wd0 1 = v) (hm0 : m0 ≤ I.defs.size)
    (hc0 : ∀ (j : ℕ), j < m0 → ∀ (wdef : WordDef k), I.defs[j]? = some wdef →
      Present μ wd0 wdef.base → Present μ wd0 (wdef.cov j)) :
    ∃ wd : Wd k → Ω → Fin 6, (∀ w, wd w ∈ J) ∧ wd 0 = u ∧ wd 1 = v ∧
      (∀ j, j < m0 → wd (wix k j) = wd0 (wix k j)) ∧
      ∀ (j : ℕ) (wdef : WordDef k), I.defs[j]? = some wdef →
        Present μ wd wdef.base → Present μ wd (wdef.cov j) := by
  have hsize := Inst.legal_size hl
  have key : ∀ t, m0 + t ≤ I.defs.size →
      ∃ wd : Wd k → Ω → Fin 6, (∀ w, wd w ∈ J) ∧ wd 0 = u ∧ wd 1 = v ∧
        (∀ j, j < m0 → wd (wix k j) = wd0 (wix k j)) ∧
        ∀ (j : ℕ), j < m0 + t → ∀ (wdef : WordDef k), I.defs[j]? = some wdef →
          Present μ wd wdef.base → Present μ wd (wdef.cov j) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨wd0, hmem0, h00, h01, fun _ _ => rfl, fun j hj => hc0 j (by simpa using hj)⟩
    | succ t ih =>
      intro hm
      obtain ⟨wd, hmem, h0, h1, hfix, hc⟩ := ih (by omega)
      obtain ⟨m, hmdef⟩ : ∃ m, m = m0 + t := ⟨_, rfl⟩
      rw [← hmdef] at hc
      have hmk : m < k := by omega
      have hfix' : ∀ (w : Ω → Fin 6) (j : ℕ), j < m0 →
          Function.update wd (wix k m) w (wix k j) = wd0 (wix k j) := by
        intro w j hj
        have hne : wix k j ≠ wix k m := by
          intro heq
          have h2 := congrArg Fin.val heq
          rw [wix_val (by omega), wix_val hmk] at h2
          omega
        rw [Function.update_of_ne hne]
        exact hfix j hj
      have hx : (wix k m).val = m + 2 := wix_val hmk
      obtain ⟨wdef, hdef⟩ : ∃ wdef, I.defs[m]? = some wdef :=
        ⟨I.defs[m], Array.getElem?_eq_getElem (by omega)⟩
      obtain ⟨hlen, hlt⟩ := WordDef.legal_base (Inst.legal_word hl hdef)
      have hbase : ∀ p ∈ wdef.base, p.1 ≠ wix k m := by
        intro p hp heq
        have := hlt p hp
        rw [heq, hx] at this
        omega
      -- words of index `j < m` do not see the word `m`
      have hold : ∀ (w : Ω → Fin 6) (j : ℕ), j < m → ∀ (wdef' : WordDef k),
          I.defs[j]? = some wdef' →
          Present μ (Function.update wd (wix k m) w) wdef'.base →
            Present μ (Function.update wd (wix k m) w) (wdef'.cov j) := by
        intro w j hj wdef' hdef'
        obtain ⟨-, hlt'⟩ := WordDef.legal_base (Inst.legal_word hl hdef')
        have hb : ∀ p ∈ wdef'.base, p.1 ≠ wix k m := by
          intro p hp heq
          have := hlt' p hp
          rw [heq, hx] at this
          omega
        have hcv : ∀ p ∈ wdef'.cov j, p.1 ≠ wix k m := by
          intro p hp
          simp only [WordDef.cov, List.mem_append, List.mem_singleton] at hp
          rcases hp with hp | rfl
          · exact hb p hp
          · intro heq
            have h1 : (wix k j).val = j + 2 := wix_val (by omega)
            have h2 := congrArg Fin.val heq
            simp only at h2
            rw [h1, hx] at h2
            omega
        unfold Present
        rw [cls_update w hb, cls_update w hcv]
        exact hc j hj wdef' hdef'
      have h0x : (0 : Wd k) ≠ wix k m := by
        intro heq
        have := congrArg Fin.val heq
        rw [hx] at this
        simp at this
      have h1x : (1 : Wd k) ≠ wix k m := by
        intro heq
        have := congrArg Fin.val heq
        rw [hx] at this
        simp at this
      by_cases hp : Present μ wd wdef.base
      · -- choose the word by covering
        have hset : {x | ∀ i : Fin wdef.base.length, wd (wdef.base.get i).1 x = (wdef.base.get i).2}
            = cls wd wdef.base := by
          ext x
          simp only [cls, Set.mem_ofPred_eq]
          constructor
          · intro h p hp'
            obtain ⟨i, rfl⟩ := List.get_of_mem hp'
            exact h i
          · intro h i
            exact h _ (List.get_mem _ i)
        obtain ⟨w, hwJ, hw⟩ := hcov wdef.base.length hlen (fun i => wd (wdef.base.get i).1)
          (fun i => hmem _) (fun i => (wdef.base.get i).2) (by rw [hset]; exact hp) wdef.col
        have hset2 : {x | (∀ i : Fin wdef.base.length,
              wd (wdef.base.get i).1 x = (wdef.base.get i).2) ∧ w x = wdef.col}
            = {x | x ∈ cls wd wdef.base ∧ w x = wdef.col} := by
          ext x
          have := Set.ext_iff.mp hset x
          simp only [Set.mem_ofPred_eq] at this ⊢
          rw [this]
        rw [hset2] at hw
        refine ⟨Function.update wd (wix k m) w, fun y => ?_, ?_, ?_, hfix' w,
          fun j hj wdef' hdef' => ?_⟩
        · by_cases hy : y = wix k m
          · rw [hy, Function.update_self]; exact hwJ
          · rw [Function.update_of_ne hy]; exact hmem y
        · rw [Function.update_of_ne h0x]; exact h0
        · rw [Function.update_of_ne h1x]; exact h1
        · rcases Nat.lt_succ_iff_lt_or_eq.mp (show j < m + 1 by omega) with hj' | rfl
          · exact hold w j hj' wdef' hdef'
          · rw [hdef] at hdef'
            cases hdef'
            intro _
            have : cls (Function.update wd (wix k j) w) (wdef.cov j)
                = {x | x ∈ cls wd wdef.base ∧ w x = wdef.col} := by
              ext x
              simp only [cls, WordDef.cov, List.mem_append, List.mem_singleton, Set.mem_ofPred_eq]
              constructor
              · intro h
                refine ⟨fun p hp' => ?_, ?_⟩
                · have := h p (Or.inl hp')
                  rwa [Function.update_of_ne (hbase p hp')] at this
                · have := h (wix k j, wdef.col) (Or.inr rfl)
                  simpa using this
              · rintro ⟨h1', h2'⟩ p (hp' | rfl)
                · rw [Function.update_of_ne (hbase p hp')]
                  exact h1' p hp'
                · simpa using h2'
            unfold Present
            rw [this]
            exact hw
      · -- the base class is empty: any word of the family will do
        refine ⟨wd, hmem, h0, h1, hfix, fun j hj wdef' hdef' => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp (show j < m + 1 by omega) with hj' | rfl
        · exact hc j hj' wdef' hdef'
        · rw [hdef] at hdef'
          cases hdef'
          intro h
          exact absurd h hp
  obtain ⟨wd, h1, h2, h3, hf, h4⟩ := key (I.defs.size - m0) (by omega)
  refine ⟨wd, h1, h2, h3, hf, fun j wdef hj => h4 j ?_ wdef hj⟩
  by_contra hcon
  rw [Array.getElem?_eq_none (by omega)] at hj
  cases hj

/-- **Configuration lemma** (paper Lemma 5.1). -/
theorem exists_config {d : ℕ} (hl : I.legal d = true) (hcov : Covering μ d J) (hu : u ∈ J)
    (hv : v ∈ J) :
    ∃ wd : Wd k → Ω → Fin 6, (∀ w, wd w ∈ J) ∧ wd 0 = u ∧ wd 1 = v ∧
      ∀ (j : ℕ) (wdef : WordDef k), I.defs[j]? = some wdef →
        Present μ wd wdef.base → Present μ wd (wdef.cov j) := by
  obtain ⟨wd, h1, h2, h3, -, h4⟩ := exists_config_from (μ := μ) (u := u) (v := v) hl hcov 0
    (fun w => if w = 1 then v else u)
    (fun w => by
      split_ifs
      · exact hv
      · exact hu)
    (by
      have : (0 : Wd k) ≠ 1 := by simp
      simp [this])
    (by simp) (Nat.zero_le _) (fun j hj => absurd hj (by omega))
  exact ⟨wd, h1, h2, h3, h4⟩


/-! ### From the clause list in DIMACS form to the clauses -/

theorem exists_zip_of_mem_right {α β : Type*} : ∀ (l₁ : List α) (l₂ : List β),
    l₁.length = l₂.length → ∀ b ∈ l₂, ∃ a, (a, b) ∈ l₁.zip l₂
  | [], [], _, b, hb => by simp at hb
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | a :: l₁, b' :: l₂, h, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨a, by simp⟩
    · obtain ⟨a', ha'⟩ := exists_zip_of_mem_right l₁ l₂ (by simpa using h) b hb
      exact ⟨a', by simp [ha']⟩

theorem exists_zip_of_mem_left {α β : Type*} : ∀ (l₁ : List α) (l₂ : List β),
    l₁.length = l₂.length → ∀ a ∈ l₁, ∃ b, (a, b) ∈ l₁.zip l₂
  | [], [], _, a, ha => by simp at ha
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | a' :: l₁, b :: l₂, h, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨b, by simp⟩
    · obtain ⟨b', hb'⟩ := exists_zip_of_mem_left l₁ l₂ (by simpa using h) a ha
      exact ⟨b', by simp [hb']⟩

/-- If all literals of a clause of the DIMACS form are false under an assignment that agrees
with a valuation of the variables on the numbered variables, then some clause has all its literals
false under the valuation. -/
theorem false_clause_of_dimacs {cls : List (List (Lit k))} {dim : List (List Int)}
    {names : Array (Var k)} (h : checkNum cls dim names = true) (valv : Var k → Prop)
    (a : ℕ → Bool) (ha : ∀ n x, names[n]? = some x → (a n = true ↔ valv x))
    {dc : List Int} (hdc : dc ∈ dim) (hfalse : ∀ i ∈ dc, litTrue a i = false) :
    ∃ c ∈ cls, ∀ lit ∈ c, ¬(lit.1 = true ↔ valv lit.2) := by
  simp only [checkNum, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨hlen, hall⟩ := h
  obtain ⟨c, hc⟩ := exists_zip_of_mem_right cls dim hlen dc hdc
  refine ⟨c, (List.of_mem_zip hc).1, fun lit hlit => ?_⟩
  obtain ⟨hlen', hlits⟩ := hall (c, dc) hc
  obtain ⟨x, hx⟩ := exists_zip_of_mem_left c dc hlen' lit hlit
  obtain ⟨⟨hname, hsign⟩, -⟩ := hlits (lit, x) hx
  have hf := hfalse x (List.of_mem_zip hx).2
  have hax := ha _ _ hname
  simp only [litTrue] at hf
  intro hiff
  rw [← hsign] at hiff
  by_cases hv : valv lit.2
  · have hpos : decide (0 < x) = true := hiff.mpr hv
    have h1 : a (x.natAbs - 1) = true := hax.mpr hv
    rw [h1, hpos] at hf
    simp at hf
  · have h2 : decide (0 < x) = false := by
      cases hd : decide (0 < x) with
      | false => rfl
      | true => exact absurd (hiff.mp hd) hv
    have h1 : a (x.natAbs - 1) = false := by
      cases hd : a (x.natAbs - 1) with
      | false => rfl
      | true => exact absurd (hax.mp hd) hv
    rw [h1, h2] at hf
    simp at hf

/-- If the DIMACS form of a clause list is unsatisfiable, then under every valuation of the
variables some clause has all its literals false. -/
theorem exists_false_clause {cls : List (List (Lit k))} {dim : List (List Int)}
    {names : Array (Var k)} (h : checkNum cls dim names = true) (hunsat : DimacsUnsat dim)
    (valv : Var k → Prop) : ∃ c ∈ cls, ∀ lit ∈ c, ¬(lit.1 = true ↔ valv lit.2) := by
  classical
  obtain ⟨dc, hdc, hfalse⟩ := hunsat fun n =>
    match names[n]? with
    | some x => decide (valv x)
    | none => false
  exact false_clause_of_dimacs h valv _ (fun n x hx => by simp [hx]) hdc hfalse

/-! ### Soundness of the checker -/

/-- **Soundness of the checker** (paper Theorem 5.3, in the form with mixed rows): if the checker
accepts, there is no configuration of the instance in which all hypotheses and all mixed rows
hold. -/
theorem check_sound_ctx {d : ℕ} {ds : List (List (Lit k)) → List (Desc k)} {cuts : List (Cut k)}
    {lrat : String} (h : check I d ds cuts lrat = true) {wd : Wd k → Ω → Fin 6}
    (C : Ctx μ J u v I wd) : False := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hleg, -⟩, hnum⟩, hlrat⟩ := h
  have hunsat := dimacsUnsat_of_verifyCert _ _ hlrat
  obtain ⟨c, hc, hfalse⟩ := exists_false_clause hnum hunsat (val μ I wd)
  have hsat : Sat μ I wd c := by
    simp only [clauseSet, List.mem_append, List.mem_filterMap, List.mem_map] at hc
    rcases hc with ⟨desc, -, hb⟩ | ⟨x, ⟨cut, -, rfl⟩, hx⟩
    · exact build_sound C hleg desc hb
    · exact cut_sound C hleg cut hx
  obtain ⟨lit, hlit, hv⟩ := hsat
  exact hfalse lit hlit hv

/-- **Soundness of the checker, instances without mixed rows** (paper Theorem 5.3; with
`I.pos ≠ I.S`: paper Theorem 5.10, cubes): if the checker accepts an instance for coverage depth
`d`, then no rainbow-free `d`-covering family of balanced words on a probability space has a pair
of record whose table has its support inside `I.S`, has all cells of `I.pos` in its support, and
satisfies the hypotheses of the instance. -/
theorem no_record_of_check {d : ℕ} {ds : List (List (Lit k)) → List (Desc k)}
    {cuts : List (Cut k)} {lrat : String} (h : check I d ds cuts lrat = true)
    (hh : ∀ wd : Wd k → Ω → Fin 6, wd 0 = u → wd 1 = v →
      ∀ (i : ℕ) (r : Row), I.hyps[i]? = some r → RowHolds μ I wd r)
    (hm : I.mrows.isEmpty = true)
    (hbal : ∀ w ∈ J, IsBalancedWord μ w) (hrf : RainbowFree μ J) (hcov : Covering μ d J)
    (hrec : IsRecord μ J u v) (hS : ∀ a b, 0 < table μ u v a b → (a, b) ∈ I.S)
    (hpos : ∀ a b, (a, b) ∈ I.pos → 0 < table μ u v a b) : False := by
  have hleg : I.legal d = true := by
    simp only [check, Bool.and_eq_true] at h
    exact h.1.1.1
  obtain ⟨wd, h1, h2, h3, h4⟩ := exists_config (μ := μ) hleg hcov hrec.1 hrec.2.1
  refine check_sound_ctx h (wd := wd)
    { bal := hbal, rf := hrf, record := hrec, supp := hS, pos := hpos, mem := h1, w0 := h2,
      w1 := h3,
      cover := h4, hyp := hh wd h2 h3, mrow := fun i r hr => ?_ }
  · have : I.mrows.size = 0 := by simpa using hm
    have hi : i < I.mrows.size := by
      by_contra hcon
      rw [Array.getElem?_eq_none (by omega)] at hr
      cases hr
    omega

/-! ### Batches of cubes -/

theorem findVar_spec {names : Array (Var k)} {x : Var k} {q : ℕ}
    (h : findVar names x = some q) : names[q]? = some x := by
  unfold findVar at h
  simp only at h
  split_ifs at h with hh
  cases h
  exact hh

theorem cubeLit_spec {names : Array (Var k)} {j : ℕ} {sign : Bool} {s : Col × Col}
    {dc : List Int} (h : cubeLit names j sign s = some dc) :
    ∃ q, names[q]? = some (Var.Q 0 1 s.1 s.2)
      ∧ dc = [-((names.size + 1 + j : ℕ) : ℤ),
              if sign then ((q + 1 : ℕ) : ℤ) else -((q + 1 : ℕ) : ℤ)] := by
  unfold cubeLit at h
  split at h
  · rename_i q hq
    cases h
    exact ⟨q, findVar_spec hq, rfl⟩
  · cases h

/-- **Soundness of the checker for a batch of cubes** (paper Theorem 5.10 with "Batches"): if
the checker accepts, there is no configuration of the instance in which all hypotheses and all
mixed rows hold and the support of the table of `(u, v)` matches one of the cubes. -/
theorem batch_sound_ctx {d : ℕ} {ds : List (List (Lit k)) → List (Desc k)} {cuts : List (Cut k)}
    {cubes : List Cube} {lrat : String} (h : checkBatch I d ds cuts cubes lrat = true)
    {wd : Wd k → Ω → Fin 6} (C : Ctx μ J u v I wd) (i : ℕ) (cb : Cube)
    (hi : cubes[i]? = some cb) (hpos : ∀ s ∈ cb.1, 0 < table μ u v s.1 s.2)
    (hneg : ∀ s ∈ cb.2, ¬0 < table μ u v s.1 s.2) : False := by
  classical
  simp only [checkBatch, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hleg, -⟩, hnum⟩, hlrat⟩ := h
  have hunsat := dimacsUnsat_of_verifyCert _ _ hlrat
  generalize hcls : clauseSet I (ds ((cuts.map (cutClause I)).filterMap id))
    ((cuts.map (cutClause I)).filterMap id) = cls at hnum hunsat
  generalize hnames : (number cls).2 = names at hnum hunsat
  let a : ℕ → Bool := fun n =>
    match names[n]? with
    | some x => decide (val μ I wd x)
    | none => decide (n = names.size + i)
  obtain ⟨dc, hdc, hfalse⟩ := hunsat a
  rcases List.mem_append.mp hdc with hdc | hdc
  · obtain ⟨c, hc, hf⟩ := false_clause_of_dimacs hnum (val μ I wd) a
      (fun n x hx => by simp [a, hx]) hdc hfalse
    have hsat : Sat μ I wd c := by
      rw [← hcls] at hc
      simp only [clauseSet, List.mem_append, List.mem_filterMap, List.mem_map] at hc
      rcases hc with ⟨desc, -, hb⟩ | ⟨x, ⟨cut, -, rfl⟩, hx⟩
      · exact build_sound C hleg desc hb
      · exact cut_sound C hleg cut hx
    obtain ⟨lit, hlit, hv⟩ := hsat
    exact hf lit hlit hv
  · have hat : ∀ j, a (names.size + j) = decide (j = i) := by
      intro j
      have hnone : names[names.size + j]? = none := Array.getElem?_eq_none (by omega)
      simp only [a, hnone]
      congr 1
      exact propext ⟨fun h => by omega, fun h => by omega⟩
    have haq : ∀ (q : ℕ) (s : Col × Col), names[q]? = some (Var.Q 0 1 s.1 s.2) →
        a q = decide (0 < table μ u v s.1 s.2) := by
      intro q s hq
      simp [a, hq, val, C.w0, C.w1]
    simp only [cubeClauses, List.mem_cons, List.mem_flatMap, List.mem_append,
      List.mem_filterMap] at hdc
    rcases hdc with rfl | ⟨ci, hci, hlit | hlit⟩
    · have hilt : i < cubes.length := by
        by_contra hcon
        rw [List.getElem?_eq_none (by omega)] at hi
        cases hi
      have hf := hfalse ((names.size + 1 + i : ℕ) : ℤ)
        (List.mem_map.mpr ⟨i, List.mem_range.mpr hilt, rfl⟩)
      have e : ((names.size + 1 + i : ℕ) : ℤ).natAbs - 1 = names.size + i := by omega
      have e2 : decide (0 < ((names.size + 1 + i : ℕ) : ℤ)) = true := by
        simp only [decide_eq_true_eq]
        omega
      rw [litTrue, e, hat, e2] at hf
      simp at hf
    all_goals
      obtain ⟨s, hs, hsome⟩ := hlit
      obtain ⟨q, hq, rfl⟩ := cubeLit_spec hsome
      have hci' : cubes[ci.2]? = some ci.1 := by
        have := List.mem_zipIdx_iff_getElem?.mp (show (ci.1, ci.2) ∈ cubes.zipIdx from hci)
        simpa using this
      have hf1 := hfalse (-((names.size + 1 + ci.2 : ℕ) : ℤ)) (by simp)
      have e : (-((names.size + 1 + ci.2 : ℕ) : ℤ)).natAbs - 1 = names.size + ci.2 := by omega
      have e2 : decide (0 < -((names.size + 1 + ci.2 : ℕ) : ℤ)) = false := by
        simp only [decide_eq_false_iff_not]
        omega
      rw [litTrue, e, hat, e2] at hf1
      have hji : ci.2 = i := by simpa using hf1
      rw [hji, hi] at hci'
      have hcb : ci.1 = cb := (Option.some.inj hci').symm
      rw [hcb] at hs
    · have hf2 := hfalse ((q + 1 : ℕ) : ℤ) (by simp)
      have e3 : ((q + 1 : ℕ) : ℤ).natAbs - 1 = q := by omega
      have e4 : decide (0 < ((q + 1 : ℕ) : ℤ)) = true := by
        simp only [decide_eq_true_eq]
        omega
      rw [litTrue, e3, haq q s hq, e4] at hf2
      have := hpos s hs
      simp [this] at hf2
    · have hf2 := hfalse (-((q + 1 : ℕ) : ℤ)) (by simp)
      have e3 : (-((q + 1 : ℕ) : ℤ)).natAbs - 1 = q := by omega
      have e4 : decide (0 < -((q + 1 : ℕ) : ℤ)) = false := by
        simp only [decide_eq_false_iff_not]
        omega
      rw [litTrue, e3, haq q s hq, e4] at hf2
      have := hneg s hs
      simp [this] at hf2

/-- **Cubes** (paper Theorem 5.10): if the checker accepts an instance that leaves the support
free, with a batch of cubes, for coverage depth `d`, then no rainbow-free `d`-covering family of
balanced words on a probability space has a pair of record whose table has a support matching
one of the cubes (all cells of `cb.1` present, all cells of `cb.2` absent). -/
theorem no_record_of_checkBatch {d : ℕ} {ds : List (List (Lit k)) → List (Desc k)}
    {cuts : List (Cut k)} {cubes : List Cube} {lrat : String}
    (h : checkBatch I d ds cuts cubes lrat = true)
    (hS : ∀ a b : Col, (a, b) ∈ I.S) (hP : I.pos.isEmpty = true) (hh : I.hyps.isEmpty = true)
    (hm : I.mrows.isEmpty = true)
    (hbal : ∀ w ∈ J, IsBalancedWord μ w) (hrf : RainbowFree μ J) (hcov : Covering μ d J)
    (hrec : IsRecord μ J u v) (cb : Cube) (hcb : cb ∈ cubes)
    (hpos : ∀ s ∈ cb.1, 0 < table μ u v s.1 s.2)
    (hneg : ∀ s ∈ cb.2, ¬0 < table μ u v s.1 s.2) : False := by
  have hleg : I.legal d = true := by
    simp only [checkBatch, Bool.and_eq_true] at h
    exact h.1.1.1
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hcb
  obtain ⟨wd, h1, h2, h3, h4⟩ := exists_config (μ := μ) hleg hcov hrec.1 hrec.2.1
  have hempty : ∀ {α : Type} (A : Array α), A.isEmpty = true → ∀ (j : ℕ) (r : α),
      A[j]? = some r → False := by
    intro α A hA j r hr
    have hz : A.size = 0 := by simpa using hA
    have hj : j < A.size := by
      by_contra hcon
      rw [Array.getElem?_eq_none (by omega)] at hr
      cases hr
    omega
  refine batch_sound_ctx h (wd := wd)
    { bal := hbal, rf := hrf, record := hrec, supp := fun a b _ => hS a b,
      pos := fun a b hab => (by
        have : I.pos = [] := by simpa using hP
        rw [this] at hab
        cases hab),
      mem := h1, w0 := h2, w1 := h3, cover := h4,
      hyp := fun j r hr => (hempty _ hh j r hr).elim,
      mrow := fun j r hr => (hempty _ hm j r hr).elim } i cb hi hpos hneg

end Erdos811.Engine
