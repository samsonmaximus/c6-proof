# Blueprint for the Lean 4 formalization of the C6 case of Erdős Problem 811

Lane L-LEAN, round 1, 28 Nov 2026. Written against `paper/rainbow_c6.tex` (draft of 28 Nov) and the lane
documents it cites. Mathlib declarations were found by searching the source in `lean/.lake/packages/mathlib`
(tag `v4.37.0-rc1`, commit `31ce06ea`); paths below are relative to that directory. Lean core paths are
relative to `~/.elan/toolchains/leanprover--lean4---v4.37.0-rc1/src/lean`.

Conventions. "Have" means: the declaration exists in this Mathlib and I read its statement. "Absent" means:
a search of the Mathlib source for the name and for the obvious keywords found nothing. Signatures marked
*proposed* are not compiled. Line estimates are for Lean source including statements, and are rough: read
each as a factor of two either way. Everything said about the mathematics of other lanes is my reading of
their documents, not a referee verdict.

Contents: 1. What exists now. 2. The dependency graph. 3. Nodes. 4. Question (a): the top of the chain.
5. Question (b): certificates. 6. Question (c): order of work. 7. Three observations for the lead.

---

## 1. What exists now (compiled)

| Node | Lean | State |
|---|---|---|
| T0 target statement | `Erdos811.erdos811_C6` in `Erdos811/Statement.lean` | stated, `sorry` |
| T0 sanity | `Balanced.even`, `not_balanced_of_odd`, `vacuous_of_odd`, `Balanced.card_eq`, `balanced_iff_card`, `hasRainbowC6_iff`, `χ13_balanced`, `χ13_hasRainbowC6`, `χ13_hex13'_not_rainbow` | proved |
| E2 cut rule | `Erdos811.CutSystem.cut_rule`, `sum_mul_g`, `pos_parent_of_pos_child`, `sum_agrRow` in `Erdos811/CutRule.lean` | proved |
| S2 coverage has mass | `Erdos811.coverage_has_mass` in `Erdos811/Kernel.lean` | proved |
| S4 (i) averaging, mean | `Erdos811.integral_Gstat`, `lintegral_measure_colour` | proved |
| U1 LRAT bridge | `Erdos811.dimacsUnsat_of_verifyCert` in `Erdos811/Lrat.lean` | proved |
| U2 one certificate CNF | `Erdos811.Cert.c2867_AW_s00c0_unsat` (`native_decide`), `c2867_AW_s00c0_kernel` (kernel only) | proved |

---

## 2. The dependency graph

```
T0  erdos811_C6
 └─ M   Core ⇒ T0                                   (finite → limit)
 │   ├─ M1  colour-graphons, (B1)–(B3), split
 │   ├─ M2  weak regularity for 6 colour classes + cut norm
 │   ├─ M3  limit object of a sequence of colourings (Theorem TC, or the variant of §7 O3)
 │   ├─ M4  counting: rainbow closed 6-walk density is cut-norm continuous
 │   ├─ M5  transfer back: limit split ⇒ colourings near a 3+3 split
 │   └─ M6  exact step L5: near 3+3 split, d ≥ 1000 ⇒ rainbow C6
 │   (as written the paper also uses RL = multicolour Szemerédi, Lemma 3.2 and L2–L4; see §4 and §7 O2)
 └─ Core
     ├─ R   Sing ⇒ Core                              (general → 0/1; avoidable if §7 O1 holds)
     └─ Sing
         ├─ S1  words, tables, sc, split family, rainbow-free, d-covering, pair of record
         ├─ S2  Lemma B (coverage has mass)            [done]
         ├─ S3  Lemma A, Lemma C (samples are balanced, rainbow-free, d-covering a.s.)
         ├─ S4  Lemma D (averaging): (i) [done], (ii)
         ├─ S5  Theorem F (closing step)
         ├─ P   P′: all pairs sc ⇒ split
         │    ├─ P1 case analysis of sc supports
         │    ├─ P2 171 universal refutations           (uses E1–E5, U)
         │    └─ P3 Lemma K
         └─ Q   Q′ for sample families (paper Theorem 6.2)
              ├─ Q1 Birkhoff: support of a balanced table has total support
              ├─ Q2 Γ-invariance (colour permutations × swap, order 1440)
              ├─ Q3 census: every non-sc total-support support is covered
              └─ Q4 each cover element is excluded
                   ├─ E1 instances, configuration (paper Lemma 5.1)
                   ├─ E2 cut rule                        [done, abstract form]
                   ├─ E3 encoding and soundness (Theorem 5.3 = T1)
                   ├─ E4 mixed rows (T2), universal instances and cubes (T3), row dichotomy (T4)
                   ├─ E5 averaging certificates (Theorem 6.2)
                   ├─ C  certificate checker in Lean, proved to produce the clause set of E3
                   └─ U  unsatisfiability of each clause set
                        ├─ U1 LRAT bridge                 [done]
                        └─ U2 the data: 218 + ~3,000 + 261 + 171 + ... proofs   [1 done]
```

---

## 3. Nodes

### T0. Target statement (done)

- Informal: paper Theorem 1.1. Source: `paper/rainbow_c6.tex` §1.1; `prover/proofs/REDUCTION_v1_1.md` §1.1.
- Lean (compiled): `Colouring V := SimpleGraph.TopEdgeLabeling V (Fin 6)`;
  `Balanced d χ := ∀ c, (χ.labelGraph c).IsRegularOfDegree d`;
  `HasRainbowC6 χ := ∃ f : Fin 6 ↪ V, Function.Injective (cycleColour χ f)`;
  `theorem erdos811_C6 : ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ χ : Colouring (Fin (6 * d + 1)), Balanced d χ → HasRainbowC6 χ`.
- Why this form. `SimpleGraph.TopEdgeLabeling` (`Mathlib/Combinatorics/SimpleGraph/Coloring/EdgeLabeling.lean`)
  is Mathlib's own type for labellings of the edges of a complete graph; it is a function on the edge set, so
  there are no values on the diagonal and no symmetry hypothesis. `IsRegularOfDegree`
  (`Mathlib/Combinatorics/SimpleGraph/Finite.lean`) and `labelGraph` make "balanced" a one-line statement in
  existing vocabulary. A function `Fin n → Fin n → Fin 6` would need a symmetry hypothesis and a convention
  on the diagonal; `Sym2 V → Fin 6` would have junk values on the diagonal. The cycle is an injective map
  `Fin 6 ↪ V` with indices mod 6; `hasRainbowC6_iff` and `balanced_iff_card` unfold both definitions to
  elementary statements.
- Not done: the equivalence of `HasRainbowC6` with "there is a `SimpleGraph.Copy (cycleGraph 6) ⊤` on which
  the pulled-back labelling is injective" (`SimpleGraph.Copy`, `SimpleGraph.cycleGraph` exist). About 60
  lines; cosmetic.
- Risk: low. The statement quantifies over all `d ≥ d₀`; odd `d` is vacuous (`not_balanced_of_odd`).

### M. Finite to limit: `Core ⇒ T0`

- Informal: paper Theorem 2.1. Source: `prover/proofs/REDUCTION_v1_1.md` (48 KB).
- *Proposed*:
  ```lean
  structure ColourGraphon where
    W : Fin 6 → unitInterval × unitInterval → ℝ
    meas : ∀ c, Measurable (W c)
    symm : ∀ c x y, W c (x, y) = W c (y, x)
    nonneg : ∀ c p, 0 ≤ W c p
    le_one : ∀ c p, W c p ≤ 1
  def ColourGraphon.B1 (G : ColourGraphon) : Prop := ∀ᵐ p ∂(volume.prod volume), ∑ c, G.W c p = 1
  def ColourGraphon.B2 (G : ColourGraphon) : Prop := ∀ c, ∀ᵐ x, ∫ y, G.W c (x, y) = 1 / 6
  def ColourGraphon.B3 (G : ColourGraphon) : Prop :=
    ∀ e : Fin 6 ≃ Fin 6, ∫ x : Fin 6 → unitInterval, ∏ t, G.W (e t) (x t, x (t + 1)) = 0
  def ColourGraphon.IsSplit (G : ColourGraphon) : Prop :=
    ∃ (X : Set unitInterval) (A : Finset (Fin 6)), MeasurableSet X ∧ A.card = 3 ∧
      ∀ c, ∀ᵐ p ∂(volume.prod volume), (if c ∈ A then (p.1 ∈ X ↔ p.2 ∉ X) else (p.1 ∈ X ↔ p.2 ∈ X)) → G.W c p = 0
  def Core : Prop := ∀ G : ColourGraphon, G.B1 → G.B2 → G.B3 → G.IsSplit
  theorem erdos811_of_core (h : Core) :
      ∃ d₀, ∀ d ≥ d₀, ∀ χ : Colouring (Fin (6 * d + 1)), Balanced d χ → HasRainbowC6 χ
  ```
- Mathlib. Have: `szemeredi_regularity` (`Mathlib/Combinatorics/SimpleGraph/Regularity/Lemma.lean:76`),
  statement `(hε : 0 < ε) (hl : l ≤ card α) : ∃ P : Finpartition univ, P.IsEquipartition ∧ l ≤ #P.parts ∧
  #P.parts ≤ bound ε l ∧ P.IsUniform G ε`, for one `G : SimpleGraph α` with `[Fintype α] [DecidableEq α]
  [DecidableRel G.Adj]`, `ε : ℝ`; `SimpleGraph.IsUniform` and `Finpartition.IsUniform`
  (`.../Regularity/Uniform.lean:62, 238`), `SzemerediRegularity.bound` (`.../Regularity/Bound.lean:190`);
  the triangle counting lemma `SimpleGraph.triangle_counting` (`.../Triangle/Counting.lean:152`) and triangle
  removal (`.../Triangle/Removal.lean`). The file header of `Lemma.lean` lists as to-do the diagonal and the
  degree versions. Absent: a version for several graphs at once, the form with an exceptional class `V₀`,
  any counting lemma beyond triangles, graphons, cut norm, cut distance, weak (Frieze–Kannan) regularity,
  compactness of graph limits (no file mentions "graphon"). Have, for the limit: martingale convergence
  (`MeasureTheory.Submartingale.ae_tendsto_limitProcess`, `MeasureTheory.Integrable.tendsto_ae_condExp`,
  `MeasureTheory.Integrable.tendsto_eLpNorm_condExp`, all in `Mathlib/Probability/Martingale/Convergence.lean`),
  Fubini and Tonelli (below, S), `MeasureTheory.Measure.pi`.
- Sub-nodes and sizes: M1 definitions 300. M2 weak regularity for a 6-tuple of graphs on a finite vertex
  set, cut norm, "stepping does not increase the cut norm" 1,200. M3 limit object 2,000 (nested partitions,
  diagonal subsequence, martingale on `[0,1]²`; plus 1,200 if the measure-preserving maps of (W4) are kept,
  see §7 O3). M4 counting 600. M5 transfer back 600. M6 exact step L5 (`REDUCTION_v1_1.md` §3.6: local
  minimality, Lemmas 5.2–5.4 including Sidorenko for `P₄` by AM–GM, the construction of the hexagon through a
  bad edge) 2,500. If the proof is formalized as written, add: RL from Mathlib's proof generalised to the sum
  of six energies 1,500; cluster counting Lemma 3.2 1,200; L2–L4 (stability of reduced structures) 2,500.
- Risk: M3 is the largest piece of new library-style mathematics in the project. M6 is long finite
  combinatorics with explicit constants (`d ≥ 1000`, `10⁻⁵ n²`); risk of arithmetic slips in the text
  surfacing only in Lean. RL "as cited" is a risk the paper itself lists (statement confirmed only from a
  secondary source); §7 O2 removes it.

### R. General to 0/1: `Sing ⇒ Core`

- Informal: paper Theorem 2.2. Source: `prover/proofs/CSM_alt_v1_3.md` (100 KB): Lemma P, Lemma K (compactness of
  the balanced support class), Lemma ZM, Theorem EXT (extreme points are 0/1-valued), Lemma UNQ, Lemma L3,
  Prop. CL5, Prop. MIX, Theorem R.
- *Proposed*: `def Sing : Prop := ∀ G : ColourGraphon, (∀ c p, G.W c p = 0 ∨ G.W c p = 1) → G.B1 → G.B2 → G.B3 → G.IsSplit`;
  `theorem core_of_sing : Sing → Core`.
- Mathlib. Have: Krein–Milman `IsCompact.extremePoints_nonempty` and `closure_convexHull_extremePoints`
  (`Mathlib/Analysis/Convex/KreinMilman.lean:63, 95`; needs a compact set in a locally convex Hausdorff
  space); Banach–Alaoglu `WeakDual.isCompact_closedBall` and `WeakDual.isSeqCompact_closedBall`
  (`Mathlib/Analysis/Normed/Module/WeakDual.lean:269, 369`). Absent: the identification of `L∞` with the dual
  of `L¹` (there is `MeasureTheory.Lp` Hölder pairing in `Mathlib/MeasureTheory/Function/Holder.lean`, no
  duality theorem), so the weak-* topology on bounded measurable kernels and the compactness of the balanced
  support class have to be built; Dunford–Pettis is absent (uniform integrability and Vitali's theorem are
  there: `Mathlib/MeasureTheory/Function/UniformIntegrable.lean`, `UnifTight.lean`).
- Size: 8,000–12,000. Risk: high (functional analysis that Mathlib does not have, plus 30 pages of measure
  theory). **§7 O1 claims this node is not needed.** Decide that before anyone starts on it.

### S1. Words, tables, families

- Informal: paper Definitions 3.1–3.3. Source: `paper/rainbow_c6.tex` §3.1; `prover/lanes/LBR/BRIDGE.md` §1.
- *Proposed* (for a probability space `(Ω, μ)`; a word is a measurable `w : Ω → Fin 6`):
  ```lean
  def table (μ : Measure Ω) (p q : Ω → Fin 6) (a b : Fin 6) : ℝ := μ.real {x | p x = a ∧ q x = b}
  def agr (μ : Measure Ω) (p q : Ω → Fin 6) : ℝ := μ.real {x | p x = q x}
  def IsBalancedWord (μ : Measure Ω) (w : Ω → Fin 6) : Prop := ∀ a, μ.real (w ⁻¹' {a}) = 1 / 6
  def maskSame (B : Finset (Fin 6)) (a b : Fin 6) : Prop := (a ∈ B ↔ b ∈ B)
  def IsSC (μ) (p q) : Prop := ∃ B : Finset (Fin 6), B.card = 3 ∧
    ((∀ a b, 0 < table μ p q a b → maskSame B a b) ∨ (∀ a b, 0 < table μ p q a b → ¬ maskSame B a b))
  def typeMass (μ) (P : ι → Ω → Fin 6) (σ : ι → Fin 6) : ℝ := μ.real {x | ∀ i, P i x = σ i}
  def RainbowFree (μ) (J : Set (Ω → Fin 6)) : Prop := ∀ p ∈ J, ∀ q ∈ J, ∀ s ∈ J, ∀ e : Fin 6 ≃ Fin 6,
    ¬ (0 < table μ p s (e 0) (e 5) ∧ 0 < table μ p q (e 1) (e 2) ∧ 0 < table μ q s (e 3) (e 4))
  def Covering (μ) (d : ℕ) (J : Set (Ω → Fin 6)) : Prop := ∀ k ≤ d, ∀ P : Fin k → Ω → Fin 6, (∀ i, P i ∈ J) →
    ∀ σ, 0 < typeMass μ P σ → ∀ a, ∃ w ∈ J, 0 < μ.real {x | (∀ i, P i x = σ i) ∧ w x = a}
  def IsSplitFamily (μ) (J : Set (Ω → Fin 6)) : Prop := ∃ (R : Set Ω) (B : Finset (Fin 6)), MeasurableSet R ∧
    B.card = 3 ∧ ∀ w ∈ J, (w ⁻¹' B =ᵐ[μ] R) ∨ (w ⁻¹' B =ᵐ[μ] Rᶜ)
  def IsRecord (μ) (J : Finset (Ω → Fin 6)) (u v : Ω → Fin 6) : Prop := u ∈ J ∧ v ∈ J ∧ ¬ IsSC μ u v ∧
    ∀ p ∈ J, ∀ q ∈ J, IsSC μ p q ∨ agr μ u v ≤ agr μ p q
  ```
- Mathlib: `MeasureTheory.Measure.real`, `Filter.EventuallyEq` for "up to null sets". Size 600 with the basic
  lemmas (marginals of tables, row and column sums `1/6`, the equivalent form of sc). Risk: low; the choices
  here are used by every later node, so they should be reviewed by the engine lane before use.

### S2–S5. Sample families of a kernel

- Informal: paper Lemmas 3.4–3.6, 6.1, Theorem 4.1. Source: `paper/rainbow_c6.tex` §3.3, §4, §6.1;
  `prover/lanes/LBR/BRIDGE.md` §2, §7.
- Lean. Done (`Erdos811/Kernel.lean`): `RowBalanced μ c`, `coverage_has_mass`, `lintegral_measure_colour`,
  `integral_Gstat`. *Proposed* for the rest: the sample space is `ℕ → Ω` with
  `MeasureTheory.Measure.infinitePi (fun _ => μ)`;
  ```lean
  structure IsKernel (μ : Measure Ω) (c : Ω × Ω → Fin 6) : Prop where
    meas : Measurable c
    row : ∀ᵐ x ∂μ, ∀ a, μ {y | c (x, y) = a} = 1 / 6
    col : ∀ᵐ y ∂μ, ∀ a, μ {x | c (x, y) = a} = 1 / 6
    rf : (Measure.pi fun _ : Fin 6 => μ) {z | Function.Injective ![c (z 0, z 3), c (z 1, z 3), c (z 1, z 4),
           c (z 2, z 4), c (z 2, z 5), c (z 0, z 5)]} = 0
  def sample (c : Ω × Ω → Fin 6) (y : ℕ → Ω) (m : ℕ) : Finset (Ω → Fin 6) :=
    (Finset.range m).image fun i x => c (x, y i)
  theorem sample_ae (hc : IsKernel μ c) (d : ℕ) : ∀ᵐ y ∂(Measure.infinitePi fun _ => μ), ∀ᶠ m in atTop,
    (∀ w ∈ sample c y m, IsBalancedWord μ w) ∧ RainbowFree μ (sample c y m) ∧ Covering μ d (sample c y m)
  ```
  and the same shape for Lemma D (ii) and Theorem F.
- Mathlib. Have: `MeasureTheory.Measure.prod_apply`, `prod_apply_symm`, `measurable_measure_prodMk_left/right`,
  `MeasureTheory.lintegral_prod`, `MeasureTheory.integral_prod`, `integral_integral_swap`
  (`Mathlib/MeasureTheory/Measure/Prod.lean`, `Mathlib/MeasureTheory/Integral/Prod.lean`);
  `MeasureTheory.Measure.infinitePi` and `infinitePi_map_restrict`, `infinitePi_pi`
  (`Mathlib/Probability/ProductMeasure.lean:354`); `ProbabilityTheory.iIndepFun_infinitePi`
  (`Mathlib/Probability/Independence/InfinitePi.lean:124`); `ProbabilityTheory.iIndepFun`,
  `ProbabilityTheory.IdentDistrib`; first Borel–Cantelli `MeasureTheory.measure_limsup_atTop_eq_zero` and
  `MeasureTheory.ae_eventually_notMem` (`Mathlib/MeasureTheory/OuterMeasure/BorelCantelli.lean:62, 92`);
  Markov `MeasureTheory.mul_meas_ge_le_lintegral`, `meas_ge_le_lintegral_div`
  (`Mathlib/MeasureTheory/Integral/Lebesgue/Markov.lean`), `mul_meas_ge_le_integral_of_nonneg`
  (`Mathlib/MeasureTheory/Integral/Bochner/Basic.lean:1180`). Nothing is missing.
- Size: S3 1,200 (Lemma A needs the measurability of `y ↦ table μ (c(·,y_i)) (c(·,y_j)) a b`; Lemma C needs
  conditioning on a finite set of coordinates of `infinitePi`, done by Fubini on `infinitePi_map_curry`);
  S4 (ii) 700; S5 1,200 (Theorem F: the sets `A_B(y₁)` and their measurability are the delicate point).
- Risk: medium. The mathematics is short; the cost is in measurability of sets defined through "up to null
  sets" and in conditioning on finitely many coordinates of an infinite product. Proof of concept C took two
  short lemmas with no obstacle, which is evidence that the Fubini part is cheap.

### P. The statement P′

- Informal: paper Theorem 4.2, §8. Source: `prover/lanes/LPH/PPROOF.md`; `prover/lanes/LBR/BRIDGE.md` §6 (T5).
- *Proposed*: `theorem pprime (J : Finset (Ω → Fin 6)) (hb : ∀ w ∈ J, IsBalancedWord μ w) (hrf : RainbowFree μ J)
  (hcov : Covering μ 6 J) (hsc : ∀ p ∈ J, ∀ q ∈ J, IsSC μ p q) : IsSplitFamily μ J`.
- Size: P1 1,000 (the enumeration of supports of sc pairs, by `decide`/`native_decide` over a finite type),
  P3 800 (Lemma K by hand), P2 through the engine. Certificates: 165 + 6 universal refutations; the largest
  CNF has 10,734,935 clauses (`LPH/PPROOF.md` l.167); median of the list `LPH/certlist.tsv` about 2.1 million.
- Risk: medium. These are the largest clause sets of the project (§5).

### Q1. Birkhoff

- Informal: `6D` is doubly stochastic, so every cell of the support lies on a permutation inside the support.
- Mathlib. Have: `doublyStochastic` (`Mathlib/Analysis/Convex/DoublyStochasticMatrix.lean`),
  `exists_eq_sum_perm_of_mem_doublyStochastic` (`Mathlib/Analysis/Convex/Birkhoff.lean:146`: a doubly
  stochastic matrix is a convex combination of permutation matrices), `doublyStochastic_eq_convexHull_permMatrix`
  (`:164`), `extremePoints_doublyStochastic` (`:177`).
- *Proposed*: `theorem total_support (hp : IsBalancedWord μ p) (hq : IsBalancedWord μ q) (h : 0 < table μ p q a b) :
  ∃ π : Equiv.Perm (Fin 6), π a = b ∧ ∀ i, 0 < table μ p q i (π i)`. Size 150. Risk: low.

### Q2–Q3. Symmetry and census

- Informal: paper §4 (end), §7.1. Source: `prover/lanes/LQC/CPROOF.md` (census), `prover/lanes/LAUD/REPORT.md`,
  `prover/lanes/REF_43/REPORT.md` (GAP 3).
- The statement to prove in Lean is a statement about all `2³⁶` subsets of the grid: *every `S` with total
  support that lies in none of the 20 masks is, up to `Γ`, in a certified cube or equal to a listed single
  support.* The lanes proved this by enumerating orbits (532,556 classes of class (b), 737,157 non-forcing and
  about 12.6 million forcing classes of class (a)) with C programs.
- Proposal: do not port the enumeration. Encode the statement itself as a propositional formula in the 36
  cell variables (plus Tseitin variables for "this cell lies on a permutation inside `S`"): `S` has total
  support, `S` is in no mask, `S` is in no `Γ`-image of a certified cube, `S` is not a `Γ`-image of a listed
  support. Its unsatisfiability is one more LRAT-checked CNF, and the Lean side is a soundness proof of that
  encoding (about 600 lines) with no enumeration at all. The cube lists (10,706 cubes for class (b), 355 for
  class (a) forcing, the tables for class (a) non-forcing) times 1,440 images give a CNF of the order of 10⁷
  clauses before deduplication; this has not been tried.
- Size: Q2 500 (the action of `Γ` on families, tables, supports, and invariance of "pair of record",
  rainbow-freeness, covering, the averaging property), Q3 600 plus the data. Risk: medium-high: the cover
  check has never been run in this form, and the cube semantics (pos/neg cells, the designs L1/L2/RG) must be
  matched exactly with what T3 proves.

### E1–E5. The engine

- Informal: paper §5, Theorem 6.2. Source: `prover/lanes/LQD/DPROOF.md` §1–3, `prover/lanes/LBR/BRIDGE.md`
  §3–5 (T1–T4, real masses), `prover/lanes/LQC/CPROOF.md` (universal instances),
  `prover/lanes/LQT/TPROOF.md` (mixed rows, dichotomy), `prover/lanes/LEAD_PM/NOTE9_…` and paper Theorem 6.2.
- E2 done: `CutSystem.cut_rule` covers coverage nodes (one parent link), join nodes (one link per parent),
  the multipliers `α, β, γ, y, ζ, z, ω, η, θ` (the last three as "linear rows"), conditional nodes (facts are
  assumed only where a multiplier is nonzero). Not covered there: everything else in this list.
- *Proposed* core signatures:
  ```lean
  structure Node where (words : List ℕ) (parents : List ℕ) (req : Option (List (Fin 6))) (trig : Option (List (Fin 6))) (new : Option ℕ)
  structure Instance where (S : Finset (Fin 6 × Fin 6)) (minagr : Bool) (hyps : List Hyp) (nodes : Array Node) (mrows : List MRow)
  def Instance.clauses (I : Instance) (cuts : List Cut) : Option (List (List Int))   -- none if a side condition fails
  def Instance.depth (I : Instance) : ℕ
  theorem soundness (I : Instance) (cuts) (cls) (h : I.clauses cuts = some cls) (hu : DimacsUnsat cls)
      (J : Finset (Ω → Fin 6)) (hb : ∀ w ∈ J, IsBalancedWord μ w) (hrf : RainbowFree μ J)
      (hcov : Covering μ I.depth J) (u v) (hrec : IsRecord μ J u v)
      (hS : ∀ a b, 0 < table μ u v a b ↔ (a, b) ∈ I.S) (hH : I.hypsHold (table μ u v)) : I.SomeMixedRowFails μ J u v
  ```
  (with no mixed rows the conclusion is `False`). `Instance.clauses` is at the same time the certificate
  checker (node C): it recomputes every `g_n` from the integer multipliers, tests the side conditions and
  emits the clauses in a fixed order. Proving `soundness` for this function is paper Theorem 5.3 together
  with Lemma 5.1, with the cut rule applied to the `CutSystem` built from the configuration.
- Size: E1 1,500 (configuration, existence of nodes, F1–F5 from words; F1/F2 are marginalisation lemmas for
  `typeMass`), E3 2,500 (truth assignment, six clause families), E4 2,500 (T2 800, T3 1,200, T4 500), E5 600,
  C included in E3 if the checker is the specification. Images of cuts under automorphisms need no proof (the
  verifier re-derives each image as an ordinary cut; the Lean checker does the same).
- Risk: high, for one reason: the clause set must be *bit-for-bit* the one the stored proofs refute, or the
  proofs must be regenerated from the Lean checker's output. The second is the right choice (§5). The lanes
  have at least three certificate formats (L-QD/L-QT instances with mixed rows; L-QC universal batches;
  L-PH/L-QH encodings, of which the L-TL encoding of 179 supports was already re-certified in the engine
  format by REF_43). Each format the Lean checker does not read is a format whose certificates must be
  re-exported.

### U. Unsatisfiability (U1 done, U2 one instance)

See §5.

### Size summary

| Block | Lines (rough) |
|---|---|
| T0, S1, Q1, Q2 | 1,500 |
| S2–S5 | 3,500 |
| E1–E5, C, U1 | 8,000 |
| P1, P3, Q3 soundness | 2,400 |
| M (variant of §7 O2+O3) | 7,200 |
| M additional, as written (RL, Lemma 3.2, L2–L4, W4) | 6,400 |
| R (if needed) | 8,000–12,000 |
| Total, short route | about 23,000 |
| Total, as written | about 40,000 |

---

## 4. Question (a): the top of the chain

**What Mathlib has of Theorem M's machinery.** The regularity lemma for one graph in the equipartition form
(`szemeredi_regularity`, hypotheses and conclusion quoted under node M); the triangle counting and removal
lemmas. It has no multicolour regularity lemma, no exceptional-set form, no counting lemma for cycles, and
nothing on graphons, the cut norm or the compactness of graph limits. Theorem TC as written needs: weak
regularity (W1, absent), the contraction property of stepping in cut norm (W2, absent), martingale convergence
(W3, have), and measure-preserving bijections between sets of equal measure (W4, absent: Mathlib has the
Borel isomorphism `PolishSpace.measurableEquivOfNotCountable`
(`Mathlib/MeasureTheory/Constructions/Polish/Basic.lean:1204`), not a measure-preserving one). The multicolour
regularity lemma does not follow from `szemeredi_regularity` as a black box: a refinement of a uniform
partition need not be uniform, so the energy increment has to be rerun for the sum of the six energies, which
means generalising about 1,800 lines of Mathlib (`Regularity/*.lean`) or reproving them.

**What the sample-family argument needs.** A probability space `(Ω, μ)` and a measurable `c : Ω × Ω → Fin 6`
with (Br), (Bc), (RF), and a way back: if `c` is split then the colourings are near a 3+3 split.

**Route 1: graphons, as written.** RL (multicolour) → reduced structure → TC → colour-graphon with (B1)–(B3)
→ `Core` → stability (L2–L4) → L5; and Theorem R to reach a 0/1 kernel. Mathlib has: one-graph RL,
martingales, Fubini, Krein–Milman, Banach–Alaoglu. To build: everything listed under M and R. About 13,000
lines for M and 8,000–12,000 for R.

**Route 1′: graphons, compactness only.** Same limit object, but TC is applied to the step functions of the
colourings themselves (§7 O2), the limit is built from step statistics without relabelling maps (§7 O3), and
Theorem R is replaced by an enlarged row space (§7 O1). To build: finite weak regularity for six colour
classes, the limit on `[0,1]` by nested interval partitions and `MeasureTheory.Integrable.tendsto_ae_condExp`,
the counting lemma for closed 6-walks by telescoping, the transfer back by randomised rounding, L5. About
7,200 lines. Every step uses only Fubini, conditional expectation on finite partitions and martingale
convergence, all of which Mathlib has. This route depends on three unrefereed observations.

**Route 2: exchangeable arrays (sampling limit).** Limit object: a probability measure on
`Sym2 ℕ → Fin 6`, the limit in distribution of the colouring restricted to a uniformly random injection
`ℕ ⊇ [k] → V_n`. Mathlib has the compactness for free: the space is compact metrisable and
`instance [CompactSpace E] : CompactSpace (ProbabilityMeasure E)`
(`Mathlib/MeasureTheory/Measure/Prokhorov.lean:176`). Exact balance in the limit holds (the variance of a row
frequency tends to 0), and rainbow hexagons have probability 0. Absent in Mathlib: de Finetti, exchangeable
sequences, Aldous–Hoover (no file mentions them). To reach a kernel `c(x,y)` one needs Aldous–Hoover, which
is a major theorem and gives a kernel with extra randomness per cell (a fractional graphon), so nothing is
saved on Theorem R. Working with the array directly (rows = even indices, columns = odd indices, type
measures = limiting frequencies) needs de Finetti for the columns and a rewrite of Lemmas A–D and Theorem F
in conditional form; and the way back to finite colourings needs a new sampling argument (a sample that is
split forces the colouring to be near split), which no lane has written. Estimate: 3,000 lines of
exchangeability theory that Mathlib lacks, plus new mathematics. Not recommended.

**Route 3: ultraproduct with Loeb measure.** Limit object: the ultraproduct colouring on `∏ V_n / U` with
Loeb measure. Mathlib has `Ultrafilter`, `Filter.Germ` (`Mathlib/Order/Filter/Germ/Basic.lean`),
`FirstOrder.Language.Ultraproduct` with Łoś's theorem `FirstOrder.Language.Ultraproduct.sentence_realize`
(`Mathlib/ModelTheory/Ultraproducts.lean:154`), `Hyperreal` (`Mathlib/Analysis/Real/Hyperreal.lean`), and
Carathéodory extension from an additive content (`Mathlib/MeasureTheory/Constructions/ProjectiveFamilyContent.lean`
uses it). Absent: Loeb measure (the only hits for "loeb" are a different author in the Besicovitch files),
countable saturation of ultraproducts in a usable form, Keisler's Fubini theorem. Attractions: the kernel is
0/1-valued, balance is exact, the set of rainbow hexagons is empty, and the way back is Łoś. The obstacle is
the one the sample-family argument lives on: internal subsets of `V × V` are measurable for the Loeb measure
of the product but not for the product σ-algebra, so Mathlib's Fubini does not apply to `c`, and "independent
random columns" has no direct meaning. The standard repair (conditional expectation onto a separable
sub-σ-algebra, Elek–Szegedy) returns a fractional graphon on a standard space, i.e. Route 1′ after about
4,000 lines of nonstandard measure theory. Not recommended.

**Recommendation.** Route 1′, after a referee has checked O1–O3. If O1 fails, Theorem R has to be
formalized and the estimate for the top of the chain doubles. If O2 fails, Route 1.

---

## 5. Question (b): certificates

### The data (read from the lanes' record files on 28 Nov)

| Family | Records | Variables: median / max | Clauses: median / max | DRAT bytes: median / max / total | Source |
|---|---|---|---|---|---|
| Universal batches, class (b) | 219 (218 certified) | 49,570 / 736,603 | 333,182 / 3,677,287 | 21 MB / 398 MB / 8.1 GB | `LQC/results_cert.jsonl` |
| Single supports and sample-family files | 3,577 | 216 / 7,214 | 1,222 / 76,586 | 3.3 KB / 50 MB / 675 MB | `LQT/results_qt.jsonl` |
| Single supports, L-QD | 196 | 17,316 / 156,912 | 97,608 / 1,575,960 | 61 KB / 223 MB / 1.0 GB | `LQD/results_dq.jsonl` |
| Class (a) batches | 265 | 3,367 / 20,367 | 113,447 / 734,681 | recorded for 4 only: up to 215 MB | `LQH/results_uni.jsonl` |
| Class (a), other | 231 | 312 / 437,508 | 1,397 / 9,330,152 | recorded for 13: up to 236 MB | `LQH/results.jsonl` |
| P′ and related | 480 listed, 171 of record | not recorded | 2,123,425 / 10,734,935 | not recorded | `LPH/certlist.tsv`, `LPH/PPROOF.md` l.167 |

Solver and checker times of record: universal batches 4,858 s CaDiCaL and 5,754 s drat-trim in total;
everything else is smaller. The proofs are not stored in the repository (`*.drat` is git-ignored); they are
regenerated from the certificate files.

### Measurements made here (this machine, shared, `nice -n 10`)

| Case | CNF | Proof | Mathlib `lrat_proof` (kernel) | core checker, `native_decide` in Lean | core checker, compiled |
|---|---|---|---|---|---|
| `LQT/certs_sf/c2867_thi_AW_s00c0_none` | 198 vars, 1,028 clauses | DRAT 2.5 KB, LRAT 36 KB, 253 lines | 2.5 s | 2.1 s (file with 1,028-clause list literal) | 3 ms |
| `LQT/certs/S4c_sub_n60_65_bal_i3_22` (largest proof in L-QT) | 7,214 vars, 66,452 clauses | DRAT 22 MB, LRAT 32 MB, 89,817 lines | fails: process killed at 7 GB of memory after 121 s | 2.8 s (`include_str`) | 1.3 s |
| `LQD/certs/classb_21_L2g` | 131,266 vars, 1,369,526 clauses | DRAT 2.7 MB, LRAT 9.9 MB | not tried | 6.9 s (`include_str`) | 2.0 s |

Times in the Lean columns are wall time for the whole file, including about 1 s of start-up. CaDiCaL took
4.3 s and drat-trim 3.7 s on the second case, so the verified checker is not the bottleneck. No universal
batch was measured (their certificates are not kept on disk; regenerating one needs the L-QC pipeline, which
writes into that lane's record file).

### The two Lean checkers

- **Lean core**: `Std.Tactic.BVDecide.LRAT.check : Array IntAction → CNF Nat → Bool` and
  `Std.Tactic.BVDecide.LRAT.check_sound : check lratProof cnf → cnf.Unsat`
  (`Std/Tactic/BVDecide/LRAT/Checker.lean`); `Std.Tactic.BVDecide.Reflect.verifyCert`, `verifyCert_correct`
  (`Std/Tactic/BVDecide/Reflect.lean:174–179`), which include the parser of text and binary LRAT. This is
  the checker behind `bv_decide`. Limits found: (1) it ignores clause identifiers and stores each added
  clause at the next index, so a `drat-trim -L` proof must be renumbered (`lean/scripts/lrat_renumber.py`;
  `bv_decide` does the same in its trimming pass, function `mapping` in
  `Lean/Meta/Tactic/BVDecide/LRAT/Trim.lean`, which could be called instead of the script); (2) it does not reduce in the kernel
  (`decide +kernel` fails on `verifyCert`), so it can only be used through `native_decide` or as compiled
  code; (3) no size limit was met up to 1.4 million clauses.
- **Mathlib**: `Mathlib/Tactic/Sat/FromLRAT.lean` (688 lines): the command `lrat_proof` and the term
  `from_lrat` replay an LRAT proof as a proof term that the kernel checks. No `native_decide`. The theorem is
  a statement about `Prop` variables, not about a clause list, so connecting it to an encoder needs a
  reflection step that does not exist yet. Size limit: fine at 1,028 clauses and 253 proof lines; out of
  memory at 66,452 clauses and 89,817 proof lines.

### Architectures and what each trusts

**A. Everything inside Lean, `native_decide` for the computations.** (i) `soundness` (node E3) proved once.
(ii) For each certificate file, a Lean term for the instance and the cuts (generated file, or parsed from the
JSON text by a Lean function that is part of the statement). (iii) One Boolean per file:
`checkAll := (I.clauses cuts).isSome && verifyCert (cnfOfDimacs cls) proof`, closed by `native_decide`.
Trusted: the Lean kernel; the Lean compiler and runtime for the evaluation of `checkAll` (one axiom per
certificate, `…_native.native_decide.ax_…`, which is what `#print axioms` shows here); the statement of the
final theorem. Not trusted: CaDiCaL, drat-trim, every Python program, the searching engines, the JSON files.
Cost: the LRAT proofs must be available at build time; for the universal batches that is of the order of
10 GB in total, to be regenerated by a script and not stored in git.

**B. A checker written in Lean and compiled, run outside the elaborator.** The same functions as in A,
executed by `lake exe` (as `lratcheck` here) with a log; the Lean development contains
`theorem main (h : ∀ file ∈ list, checkAll file = true) : erdos811_C6-statement` and the hypothesis is
discharged by the run. Trusted in addition to A: that the executable is the compiled form of the functions in
the theorem, the file reading code, and the person who reads the log. The final theorem is conditional. This
is the fallback if `native_decide` on the largest files exceeds memory inside the elaborator.

**C. External verified checker.** `cake_lpr` (verified in HOL4, compiled by the verified CakeML compiler)
checks each LRAT proof; Lean gets the unsatisfiability of each CNF as a hypothesis or axiom, tied to the file
by a hash. Trusted: HOL4 and the CakeML proofs, the correspondence between the CNF file on disk and the
clause list in the Lean statement (a printer or a parser in Lean, plus the hash), and one hypothesis per CNF.
It gives the strongest guarantee for the SAT step alone and the weakest link to the Lean theorem. `cake_lpr`
is not installed here; I did not test it.

**D. Kernel only.** Mathlib's `lrat_proof` or a reflection proof checked by the kernel. Trusted: the kernel
only. Works for the small files (most of the 3,577 single-support files are under 1,500 clauses, at about
2.5 s each); impossible for the universal batches and P′ with the present tools.

### Precedent

To my knowledge (from memory, not checked against the sources in this session):
- *Formal verification of the empty hexagon number* (Subercaseaux, Nawrocki, Gallicchio, Codel, Carneiro,
  Heule, ITP 2024), Lean 4: the reduction from the geometric statement to a CNF is proved in Lean; the
  unsatisfiability of the CNF is established outside Lean by a SAT solver with proofs checked by `cake_lpr`,
  and enters the Lean theorem as an assumption about the CNF produced by the Lean-defined encoder. That is
  architecture C.
- *A formalized reduction of Keller's conjecture* (Clune, CPP 2023), Lean 3: the reduction to finite graphs
  is formalized, the SAT part is external.
- `bv_decide` in Lean core: architecture A as a tactic (verified LRAT checker in Lean, run through
  `ofReduceBool`).
- Mathlib's `lrat_proof` (Carneiro): architecture D.
- Outside Lean: the Boolean Pythagorean triples proof was rechecked with a Coq-extracted checker
  (Cruz-Filipe, Marques-Silva, Schneider-Kamp), and by ACL2 and CakeML LRAT checkers (Heule, Hunt, Kaufmann,
  Wetzler; Tan, Heule, Myreen).
I know of no published Lean development that checks thousands of LRAT proofs of this total size inside Lean.

### Recommendation

Architecture A, with these rules.
1. The Lean checker `Instance.clauses` is the specification of the clause set. Proofs are regenerated for
   the clause sets that Lean emits: Lean writes the DIMACS file, CaDiCaL solves it (preferably writing LRAT
   directly; else DRAT and `drat-trim -L`), a script renumbers, Lean checks. Then nothing depends on the
   clause order or the deduplication of any Python verifier, and the md5 values of record are not needed.
2. One certificate format. The engine instance format of L-QD/L-QT (fields `S, minagr, hyps, ghyps, gcl,
   nodes, cuts, mrows, auts`) plus the universal format of L-QC. Certificates in other encodings are
   re-exported, as REF_43 did for the 179 supports.
3. Small files by the kernel where it is cheap (D), so that the `native_decide` axioms are confined to the
   large batches; this needs a kernel-checkable variant of `lrat_proof` that proves `DimacsUnsat` (about
   400 lines), and is optional.
4. The census as one more CNF (node Q3).
5. Keep architecture B as the fallback for the files where `native_decide` runs out of memory, and say so in
   the final statement if it is used.

Cost: the engine and checker 8,000 lines (node E/C); the data pipeline 500 lines of scripts; build time of
the order of the present CaDiCaL plus drat-trim time (about 3 hours of CPU for everything) plus the Lean
checks (seconds per file by the measurements above; the universal batches are untested).

---

## 6. Question (c): order of work

**First milestone (M1).** A complete, sorry-free Lean theorem for one support, end to end:

> for every probability space and every finite rainbow-free 6-covering family of balanced words on it, no
> pair of record has a table with the matching support `2+2+2` (class 47637, certificate
> `LQD/certs/t3_c21_00_11.json`, no hypothesis on the table, valid for every covering family).

It needs S1, Q1 (not strictly), E1, E2 (done), E3, C, U1 (done), and one certificate. The file is a plain
instance: 12 cells, 31 nodes of at most 4 words, 1,078 base cuts and 7 automorphisms, no hypotheses, no mixed
rows; the CNF of record has 8,668 variables and 91,977 clauses (`LQD/results_dq.jsonl`), well inside what the
core checker did in 3 s above. It is the first
statement of the project that is a theorem about words and not about a clause set; it has independent
interest (a named support, excluded for all covering families, with a proof whose only unverified component
is the compiled evaluation of two Lean functions); and it exercises every interface of the certificate
architecture before any bulk data is touched. If the matching support turns out to need T4 or a region
cover, take the smallest instance of `LQD/certs` that is a plain T1 instance instead. Estimated 5,000 lines.

**Second milestone (M2).** The probabilistic layer, sorry-free: for every kernel, almost surely the sample
families are eventually balanced, rainbow-free, `d`-covering and satisfy Lemma D (ii); Theorem F. Then
"`P′` and `Q′` for families of words imply that every kernel is split" is a theorem with two named
hypotheses. 3,500 lines; no dependence on M1.

**Then, in parallel:**

| Lane | Nodes | Depends on |
|---|---|---|
| L-LEAN-E (engine) | E4, E5, the universal format, re-export of certificates, then the bulk runs | M1 |
| L-LEAN-S (samples) | S3–S5, main conditional theorem (paper Theorem 4.4) | S1 |
| L-LEAN-M (limit) | M1–M6 | T0 only; start with M6 (L5), which is finite and self-contained |
| L-LEAN-Q (census) | Q1–Q3 | S1, E4 (cube semantics) |
| L-LEAN-P (P′) | P1–P3 | S1, E4 |
| L-LEAN-R (Theorem R) | R | only if O1 is rejected |

Order inside the engine lane: T1 (M1) → mixed rows T2 → averaging certificates (Theorem 6.2; the smallest
files, 2 nodes) → universal instances T3 (the bulk) → dichotomy T4.

Before any of this: a referee for O1–O3 (§7), because they decide whether nodes R, RL, L2–L4 exist at all;
and a review of the definitions of S1 by the lanes that own the mathematics.

---

## 7. Three observations for the lead (unrefereed; I did not find them in the documents I read)

These came up while matching the limit object to what the sample-family argument uses. Each would remove a
large node. I checked them only as far as written here.

**O1. The sample-family argument seems to apply to fractional colour-graphons, which would make Theorem R
unnecessary.** Let `W` satisfy (B1)–(B3), not necessarily 0/1-valued. Take rows in
`Ω′ = [0,1] × [0,1]^ℕ ∋ (ξ, (ζ_j))` with the product measure, columns `y₁, y₂, …` i.i.d. uniform, and the
word of the `j`-th column `w_j(ξ, ζ) = col(ξ, y_j, ζ_j)`, where `col(x, y, z)` is the colour `a` with
`z ∈ [∑_{b<a} W_b(x,y), ∑_{b≤a} W_b(x,y))`. Then: each `w_j` is balanced for almost every `y_j` by (B2);
the family is rainbow-free at type level almost surely, because the expectation of the product of the three
table entries is the density of a rainbow closed 6-walk, which is 0 by (B3); Lemma B holds with the same
proof, because a type class of columns `P` does not depend on `ζ_j` for `j ∉ P`, so
`∫ μ′(E ∩ {w_j = a}) dy_j = ∫_E ∫ W_a(ξ, y) dy dμ′ = μ′(E)/6`; Lemmas C and D follow as in the paper. `P′`
and `Q′` are statements about families of words on an arbitrary probability space, so the samples are split:
`w_j⁻¹(B) ∈ {R, Rᶜ}` for all `j`. A set that is measurable both for `(ξ, ζ₁)` and for `(ξ, ζ₂)` depends on
`ξ` only, so `∑_{a∈B} W_a(ξ, y_j) = 1_{R₀}(ξ) ⊕ τ_j`, and the end of Theorem F gives that `W` is split.
If this is right, `Core` follows from `P′` and `Q′` directly, and node R (100 KB of text, 8,000–12,000 lines
of Lean, the only place that needs weak-* compactness and extreme points) disappears.

**O2. Theorem M does not seem to need the regularity lemma.** For a sequence of balanced colourings of
`K_{n}`, `n = 6d+1 → ∞`, *without* rainbow `C₆`, apply the compactness theorem to the step functions of the
colourings themselves (blocks = vertices). (B1) holds off the diagonal blocks, of measure `1/n`; (B2) holds
with `d/n ≥ 1/6 − 1/n`; the rainbow closed 6-walk density is at most `15/n`, because a rainbow closed 6-walk
on six distinct vertices is a rainbow `C₆`. The limit satisfies (B1)–(B3), `Core` makes it split, and step 5
of the proof of Prop. T (`REDUCTION_v1_1.md` §3.3, randomised rounding of the pulled-back set), with vertices
in place of clusters, gives a 3+3 split of the colouring with `o(n²)` bad edges. Then L5 applies. This uses
neither Theorem RL (the cited multicolour regularity lemma, weakness 5 of the paper) nor Lemma 3.2 nor
L2–L4. The regularity route proves more (few rainbow `C₆` suffice), which the main theorem does not use.

**O3. The measure-preserving maps of Theorem TC (W4) can be avoided.** (B1)–(B3) for the limit and the
transfer back can both be read off the step statistics `α(I), β_q(I, J)`: the closed-walk density of the
stepping at level `k` is a finite sum in `α, β`, it differs from that of `W^n` by at most `6/k` by the
counting lemma, and it converges with `k` by the martingale; for the way back, the set `X` of the split is
replaced by its conditional expectations on the interval partitions, which give fractional sets of vertices
through the partition classes. No bijection between `[0,1]` and itself is constructed. This matters in Lean
because Mathlib has no measure-isomorphism theorem.

---

## 8. Addendum after round 2 (29 Nov 2026)

**Done.** Nodes S1 (`Erdos811/Words.lean`), E1–E3 and C (`Erdos811/Engine/`), U for four certificates, and
the zero-row part of E4. Milestone M1 is `Erdos811.Cert.no_record_matching`. About 2,700 lines, against the
5,000 estimated. Details and the design decisions are in `prover/lanes/LLEAN/OWN.md`, round 2.

**What changed in the plan.**
1. The engine does not use `CutSystem` of `CutRule.lean`. A cut is a list of multipliers, each with a
   coefficient function and a one-line value lemma; the multipliers of the marginal relations are arbitrary
   functions. This is what made the checker both fast and provable; keep it for T3 and for averaging rows.
2. "Existence of nodes" is gone from the semantics (every word index carries a word of `J`); guards are per
   word. The clause set is therefore Lean's own, slightly stronger than the lanes', and proofs are always
   regenerated. Rule 1 of §5 (the Lean function is the specification) is now a fact, and it worked on four
   shapes of certificate without change to the engine.
3. One certificate reader serves the L-QD and L-QT formats (`Engine/Cert.lean`). It is untrusted code; the
   statement of each theorem fixes the support, the hypotheses and (for zero rows) the shape of the instance.
4. Sizes measured: 7,364 cuts with images checked in 7 s compiled, 90 s under `native_decide`. For the bulk
   (universal batches with 10⁴–10⁵ cut images and 3×10⁵ clauses) the interpreter is the limit: precompile the
   engine modules (they import no Mathlib for this reason) or accept minutes per batch.
5. After the lead's decisions of 29 Nov (TOP_v2 adopted): nodes R, RL, L2–L4, W4 are off the route; M6 (L5)
   and the finite top are in `lean_l5/`; Q3 is prototyped in `lean_q/`; S2–S5 are to be restated for
   W-samples, and `Erdos811/Kernel.lean` is superseded (nothing imports it).

**What `Q′_det` can be built from.** Directly from `Words.lean`: `IsBalancedWord`, `table`, `agr`, `IsSC`,
`RainbowFree`, `Covering`, `IsRecord`, `typeMass`, and `exists_record` (a finite family with a non-sc pair has
a pair of record). Missing: the definition of a `𝒢*`-averaging family (for each `(k, g, κ)` of a finite list
and each `k`-tuple `P` of members there is a member `w` with `G_P(w) ≤ Ḡ_P + κ λ`; `typeMass` gives `G_P`).
With it, `Q′_det` is `∀ J finite, balanced, rainbow-free, 6- or 7-covering, 𝒢*-averaging: ∀ p q ∈ J, IsSC μ p q`,
and it follows from: `exists_record`; Birkhoff (total support of the table); the census (node Q3); and, for
each cover element, a theorem of the form of `no_record_of_checkCertH` (any covering family) or its
averaging counterpart (Theorem 6.2, not yet written), which conclude `False` from `IsRecord`, the exact
support and the region.

**Next for the engine lane, in order.** (i) The averaging property and the Theorem 6.2 wrapper on one
six-file set (the smallest files of the project). (ii) Γ-invariance of the hypotheses of the engine theorems
(node Q2), so that one certificate serves its orbit. (iii) Universal instances (changes listed in OWN.md).
(iv) Proposition 5.4 and region covers. (v) A driver that produces the `Cert/*.lean` files and LRAT proofs
for a list of certificates, with the engine precompiled.

---

## 9. Addendum after round 3 (29 Nov 2026)

**Done (milestone M2).**
- *Averaging.* `Averaging μ 𝒢 J` (TOP_v2 §1.3) in `Erdos811/Words.lean`; the step of paper Theorem 6.2 /
  TOP_v2 Proposition A.8 that uses the six instances is `Engine.no_record_of_checkCertAvg`
  (`Erdos811/Engine/Avg.lean`); run on the classes 3043 and 10125 of lane L-QT
  (`Cert/AvgC3043.lean`, `Cert/AvgC10125.lean`).
- *Universal instances.* The engine handles the support left free (paper Lemma 5.9, Theorem 5.10) and
  batches of cubes: `Engine.no_record_of_checkBatch`, `Engine.no_record_of_checkCubes`; run on the batches
  `epD_3 0..24` (design L1) and `rg3 0..1` (design RG) of lane L-QC. No design is built into the engine: a
  design is a set of nodes of an ordinary instance, chosen by an untrusted reader (`Engine/Cube.lean`).
- *Speed.* The computable part of the engine is a precompiled library; `native_decide` runs it as native
  code. The checker run of a certificate goes into a module without Mathlib.

**What changed in the plan.**
1. Node T3 (universal instances) needed no separate soundness theorem: `cut_sound` is one proof for fixed
   supports and for cubes, because the root is now a node like the others (`A 0 [a,b]`), and a cube is a set
   of assumptions outside the instance. The only cube-specific proof is the bookkeeping of the selector
   variables (`batch_sound_ctx`, 90 lines).
2. The node set of a universal instance must be the whole design, not the nodes its cuts use: the base
   clauses of unused joins and keys take part in the refutations (found on the S batch, see OWN.md).
3. Node E4 (averaging rows): the row is rebuilt by Lean from `g` (`avgRow`) and only compared with the
   file's; the constant `κλ` is handled by multipliers of the line sums of the table. The average word and
   general functionals go through the same checker (`checkCertAvg`); only `g` and the multipliers differ.
4. The certificates of lane L-QC are not files of the repository: they are exported from the stored pools
   (`scripts/make_cube_cert.sh`), byte-identical with the lane's certificates of record (md5 compared).
5. Module layout for the bulk: one Mathlib-free module per certificate (or per group of small
   certificates) with the `native_decide`, and few Mathlib modules that state the theorems.

**Still missing for `Q′_det`, in the order I would do it.**
(i) Γ-invariance (paper Lemma 4.5) for the hypotheses of the engine theorems, with `g∘ρ` and the exchange of
`u, v` for averaging (TOP_v2 A.8 steps (c), (f)); (ii) standard instances (paper Theorem 5.11: the switch `m`,
i.e. a variant of `Ctx` without the rule of record) for class (a); (iii) Proposition 5.4 and the covers by
regions; (iv) the driver that generates the Lean modules for the certificates of record (about 1,500
`native_decide`), and (v) the cover statement (census, node Q3, other lane). P′ needs its own encoder
(paper §8.3): named rows, witnesses of non-splitness, the Hall-type clauses, no cuts.
