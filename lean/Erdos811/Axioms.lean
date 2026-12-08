/-
Axiom audit.  `lake build` prints, for every main theorem of the project, the axioms it depends
on.  Expected: only `propext`, `Classical.choice`, `Quot.sound`, except
* `erdos811_C6` (the target, `sorryAx`),
* `c2867_AW_s00c0_unsat` (one `native_decide` axiom: the compiled LRAT checker of Lean core).
The kernel-checked variant `c2867_AW_s00c0_kernel` has the three standard axioms only.
* Round 2 (the certificate engine): `no_record_matching`, `no_record_star12`, `no_record_full`,
  `c5103_C2` each depend on one `native_decide` axiom (`t3_check`, `star12_check`,
  `full36_check`, `c5103C2_check`: the evaluation of the checker `Engine.checkCert…`).  The
  engine theorems themselves (`Engine.check_sound_ctx`, `Engine.no_record_of_check`,
  `Engine.exists_config`, `Engine.cut_sound`, …) have the three standard axioms only.
* Round 3: `no_record_c3043`, `no_avg_word_c3043` (one `native_decide` axiom, `c3043_check`:
  the six average-word instances in one evaluation), `no_record_c10125` (`c10125_check`),
  `no_record_c43443_low` (`c43443_check`) and `no_record_cubeEpD3`,
  `no_record_cubeRg3` (one `native_decide` axiom each: `cubeEpD3_check`, `cubeRg3_check`).  The new engine theorems (`Engine.ext_sound`,
  `Engine.exists_config_from`, `Engine.batch_sound_ctx`, `Engine.no_record_of_checkBatch`,
  `Engine.no_record_of_checkCubes`, `Engine.avgRow_holds`, `Engine.no_avg_word_of_checkCertAvg`,
  `Engine.no_record_of_checkCertAvg`) have the three standard axioms only.
* Merge of the project `lean_l5` (Theorem L5, the top of the chain, Theorem LIM): all the theorems
  listed in the three blocks after the certificate theorems have the three standard axioms only.
* Theorem A (`Erdos811/ThmA/`, TOP_v2 Part A): `core_of_Pprime_Qdet`, `erdos811_C6_of_Pprime_Qdet`
  and the lemmas they use have the three standard axioms only.
* Lane L-LEAN-G (merge of `lean_q` as `Erdos811/Census/`, symmetries, assembly):
  `Census.classB_complete`, `Census.qdet_of_parts`, `Census.erdos811_C6_of_parts` depend on the two
  `native_decide` axioms of the census (`genClauses_unsat`: the LRAT check of Φ_b;
  `maskImageOk_eq`: Γ permutes the 20 masks); `no_record_c10125_full` on `c10125_check`; the
  lemmas of `Sym.lean`, `Census/Bridge.lean` and the transport lemmas of `Census/Excluded.lean`
  have the three standard axioms only.  `Census.excludedFor_of_checkAvgClass` and
  `Census.ExcludedFor.orderRegion_nil` have the three standard axioms only;
  `Cert.Singles.aw0_excluded` (70 classes closed by the average word alone) depends on 70
  `native_decide` axioms (`check_c<cls>`, one per class) and `aw0_mem_singlesSample` on one
  (`aw0Masks_sample`); `Cert.Singles.avg_excluded` (5 classes) and `Cert.Singles.hi_excluded`
  (high regions of 282 classes) on one `native_decide` per certificate (`check_hi<cls>`,
  `check_lo<cls>`; 287 in all).  The cube batches (`Erdos811/Cert/Cubes/`) are not part of the default
  target; see `lean/README.md`.
-/
import Erdos811.Statement
import Erdos811.CutRule
import Erdos811.Kernel
import Erdos811.Lrat
import Erdos811.Cert.C2867AWs00c0
import Erdos811.Cert.C2867AWs00c0Kernel
import Erdos811.Cert.Matching
import Erdos811.Cert.Star
import Erdos811.Cert.Full
import Erdos811.Cert.RowDich
import Erdos811.Cert.AvgC3043
import Erdos811.Cert.AvgC10125
import Erdos811.Cert.AvgC43443
import Erdos811.Cert.CubeEpD3
import Erdos811.Cert.CubeRg3
import Erdos811.L5.Main
import Erdos811.Top.Main
import Erdos811.Top.Sanity
import Erdos811.Top.DegenerateWalks
import Erdos811.Lim.Main
import Erdos811.ThmA.Main
import Erdos811.Census.Assembly
import Erdos811.Cert.Singles.AW0
import Erdos811.Cert.Singles.Thr
import Erdos811.Cert.AvgC10125Full

open Erdos811

#print axioms erdos811_C6
#print axioms Balanced.even
#print axioms Balanced.card_eq
#print axioms not_balanced_of_odd
#print axioms vacuous_of_odd
#print axioms balanced_iff_card
#print axioms hasRainbowC6_iff
#print axioms χ13_balanced
#print axioms χ13_hasRainbowC6
#print axioms χ13_hex13'_not_rainbow
#print axioms CutSystem.cut_rule
#print axioms CutSystem.sum_mul_g
#print axioms CutSystem.pos_parent_of_pos_child
#print axioms sum_agrRow
#print axioms lintegral_measure_colour
#print axioms coverage_has_mass
#print axioms integral_Gstat
#print axioms dimacsUnsat_of_unsat
#print axioms dimacsUnsat_of_verifyCert
#print axioms Erdos811.Cert.c2867_AW_s00c0_unsat
#print axioms Erdos811.Cert.c2867_AW_s00c0_kernel
#print axioms Erdos811.exists_inB
#print axioms Erdos811.isSC_iff_mask
#print axioms Erdos811.exists_record
#print axioms Erdos811.sum_table_row_balanced
#print axioms Erdos811.Engine.guard_sound
#print axioms Erdos811.Engine.build_sound
#print axioms Erdos811.Engine.cut_sound
#print axioms Erdos811.Engine.exists_config
#print axioms Erdos811.Engine.exists_false_clause
#print axioms Erdos811.Engine.check_sound_ctx
#print axioms Erdos811.Engine.no_record_of_check
#print axioms Erdos811.Engine.no_record_of_checkCert
#print axioms Erdos811.Engine.no_record_of_checkCertH
#print axioms Erdos811.Engine.zero_row_of_checkCertZ
#print axioms Erdos811.Cert.no_record_matching
#print axioms Erdos811.Cert.no_record_star12
#print axioms Erdos811.Cert.no_record_full
#print axioms Erdos811.Cert.c5103_C2
#print axioms Erdos811.Engine.ext_sound
#print axioms Erdos811.Engine.exists_config_from
#print axioms Erdos811.Engine.false_clause_of_dimacs
#print axioms Erdos811.Engine.batch_sound_ctx
#print axioms Erdos811.Engine.no_record_of_checkBatch
#print axioms Erdos811.Engine.no_record_of_checkCubes
#print axioms Erdos811.Engine.avgG_two
#print axioms Erdos811.Engine.avgGBar_two
#print axioms Erdos811.Engine.avgRow_holds
#print axioms Erdos811.Engine.no_avg_word_of_checkCertAvg
#print axioms Erdos811.Engine.no_record_of_checkCertAvg
#print axioms Erdos811.Cert.no_record_c3043
#print axioms Erdos811.Cert.no_avg_word_c3043
#print axioms Erdos811.Cert.no_record_c10125
#print axioms Erdos811.Cert.no_record_c43443_low
#print axioms Erdos811.Cert.no_record_cubeEpD3
#print axioms Erdos811.Cert.no_record_cubeRg3

-- Theorem L5 (`Erdos811/L5/`, merged from the project `lean_l5`).
#print axioms Erdos811.L5.sidorenko_P4
#print axioms Erdos811.L5.exists_good_walk
#print axioms Erdos811.L5.exists_stable
#print axioms Erdos811.L5.core
#print axioms Erdos811.L5_general
#print axioms Erdos811.L5
#print axioms Erdos811.L5_real
#print axioms Erdos811.L5_contrapositive

-- The top of the chain (`Erdos811/Top/`): Lemma B.3, Theorem B1, Theorem B2 of TOP_v2.
#print axioms Erdos811.cost_indVec
#print axioms Erdos811.exists_cost_indVec_le
#print axioms Erdos811.near_split_of_Core_LIM
#print axioms Erdos811.erdos811_C6_of_Core_LIM

-- Sanity lemmas for the definitions (`Top/Sanity.lean`) and Lemma B.1 (`Top/DegenerateWalks.lean`).
#print axioms Erdos811.ColourGraphon.cost_eq_iterated
#print axioms Erdos811.ColourGraphon.isSplitWrt_iff_ae
#print axioms Erdos811.ColourGraphon.isSplit_iff_ae
#print axioms Erdos811.exists_B1_B2_B3_isSplit
#print axioms Erdos811.constExample_not_B3
#print axioms Erdos811.constExample_not_isSplit
#print axioms Erdos811.card_walks_le
#print axioms Erdos811.tdens_le

-- Theorem LIM (`Erdos811/Lim/`, TOP_v2 Part C): Lemma C.1, Lemma C.3, the finite side (C.2),
-- the limit side (C.3–C.5), Theorem LIM, and `Core → erdos811_C6`.
#print axioms Erdos811.Lim.weak_regularity
#print axioms Erdos811.Lim.counting
#print axioms Erdos811.Lim.finite_side
#print axioms Erdos811.Lim.exists_symm_limit
#print axioms Erdos811.Lim.analytic_side
#print axioms Erdos811.lim
#print axioms Erdos811.erdos811_C6_of_Core

-- Theorem A (`Erdos811/ThmA/`, TOP_v2 Part A): Core from the two finite inputs P′ and Q′_det(𝒢).
#print axioms Erdos811.pq_of_Pprime_Qdet
#print axioms Erdos811.IsSplitFamily.isSC
#print axioms Erdos811.Qdet.mono
#print axioms Erdos811.qdet_of_no_record
#print axioms Erdos811.IsBalancedWord.isProbabilityMeasure
#print axioms Erdos811.ThmA.measurePreserving_comp_injective
#print axioms Erdos811.ThmA.trials
#print axioms Erdos811.ThmA.normalize_B2
#print axioms Erdos811.ThmA.normalize_B3
#print axioms Erdos811.ThmA.isSplit_of_normalize
#print axioms Erdos811.ThmA.volume_col_eq
#print axioms Erdos811.ThmA.volume_box
#print axioms Erdos811.ThmA.table_word
#print axioms Erdos811.ThmA.typeMass_word
#print axioms Erdos811.ThmA.measureReal_class_inter
#print axioms Erdos811.ThmA.ae_balanced
#print axioms Erdos811.ThmA.ae_rainbowFree
#print axioms Erdos811.ThmA.lemmaB
#print axioms Erdos811.ThmA.volume_not_covering_le
#print axioms Erdos811.ThmA.integral_Gfun
#print axioms Erdos811.ThmA.volume_not_averaging_le
#print axioms Erdos811.ThmA.dSame_add_dOpp
#print axioms Erdos811.ThmA.lemma_A9_same
#print axioms Erdos811.ThmA.lemma_A9_opp
#print axioms Erdos811.ThmA.mem_AB_of_split
#print axioms Erdos811.ThmA.exists_full_section
#print axioms Erdos811.ThmA.isSplit_of_full_section
#print axioms Erdos811.ThmA.isSplit_of_samples
#print axioms Erdos811.ThmA.volume_not_good_le
#print axioms Erdos811.ThmA.volume_not_split_le
#print axioms Erdos811.ThmA.exists_admissible_family
#print axioms Erdos811.core_of_PQ
#print axioms Erdos811.core_of_Pprime_Qdet
#print axioms Erdos811.erdos811_C6_of_Pprime_Qdet

-- lane L-LEAN-G
#print axioms Erdos811.Covering.mono
#print axioms Erdos811.isRecord_perm
#print axioms Erdos811.covering_perm
#print axioms Erdos811.rainbowFree_perm
#print axioms Erdos811.averaging_image
#print axioms Erdos811.averaging_perm
#print axioms Erdos811.Gstar_finite
#print axioms Erdos811.Gstar_pos
#print axioms Erdos811.Gstar_stable
#print axioms Erdos811.Engine.kappa_pos_of_checkCertAvg
#print axioms Erdos811.Census.supp_actPair
#print axioms Erdos811.Census.totalSupport_supp
#print axioms Erdos811.Census.not_isSC_iff
#print axioms Erdos811.Census.matches_iff
#print axioms Erdos811.Census.avgBase_pos
#print axioms Erdos811.Census.Excluded.gimg
#print axioms Erdos811.Census.ExcludedFor.gimg
#print axioms Erdos811.Census.cubeExcluded_of_batch
#print axioms Erdos811.Census.classB_complete
#print axioms Erdos811.Census.no_record_of_parts
#print axioms Erdos811.Census.qdet_of_parts
#print axioms Erdos811.Census.erdos811_C6_of_parts
#print axioms Erdos811.Cert.no_record_c10125_full
#print axioms Erdos811.Census.excludedFor_of_checkAvgClass
#print axioms Erdos811.Cert.Singles.excluded_c3043
#print axioms Erdos811.Cert.Singles.aw0_excluded
#print axioms Erdos811.Cert.Singles.aw0_mem_singlesSample
#print axioms Erdos811.Census.excludedFor_of_checkAvgRegion
#print axioms Erdos811.Census.ExcludedFor.of_thr_split
#print axioms Erdos811.Cert.Singles.excluded_c43443
#print axioms Erdos811.Cert.Singles.avg_excluded

/-! Lane L-LEAN-RD (row dichotomy, `Erdos811/RowDich/`, `Erdos811/Cert/RowDichSingles/`): the axiom
audit of its theorems is `Erdos811/RowDich/Axioms.lean` (an import line cannot be appended here).
The engine theorems have the three standard axioms only; the class theorems one `native_decide`
per checker run (`check_s<cls>`, `check_f<cls>`: 340 runs) plus the two data checks
`singlesSample_split`, `singlesFinite_split`. -/
