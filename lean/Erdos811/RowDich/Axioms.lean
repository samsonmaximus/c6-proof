/-
Axiom audit of lane L-LEAN-RD (the row dichotomy, `Erdos811/RowDich/`, and the single supports of
`Erdos811/Cert/RowDichSingles/`).  Expected: the engine theorems (`no_record_of_checkDich`,
`exists_type_of_checkCertC1`, `excluded_thrRegion_of_core`, `excluded_of_checkDichRegion`,
`excluded_of_checkSingleRegion`, …) have the three standard axioms only; a class theorem depends on
the `native_decide` axiom of its checker run (`check_s<cls>`, `check_f<cls>`) and, for a sample
class, on the one of its high region (`Cert.Singles.check_hi<cls>`); the aggregates on all of
them and on the two data checks `singlesSample_split`, `singlesFinite_split`.
-/
import Erdos811.Cert.RowDichSingles.All

#print axioms Erdos811.RowDich.exists_type_of_checkCertC1
#print axioms Erdos811.RowDich.no_record_of_checkDich
#print axioms Erdos811.RowDich.leaf_table
#print axioms Erdos811.RowDich.excluded_thrRegion_of_core
#print axioms Erdos811.RowDich.excluded_of_checkDichRegion
#print axioms Erdos811.RowDich.excluded_supp_of_checkDichRegion
#print axioms Erdos811.RowDich.excluded_of_checkSingleRegion
#print axioms Erdos811.RowDich.excluded_supp_of_checkSingleRegion
#print axioms Erdos811.Cert.RowDichSingles.rdLo_s4275
#print axioms Erdos811.Cert.RowDichSingles.rdSample_s4275
#print axioms Erdos811.Cert.RowDichSingles.rdFinite_f62
#print axioms Erdos811.Cert.RowDichSingles.other_f0
#print axioms Erdos811.Cert.RowDichSingles.other_f10
#print axioms Erdos811.Cert.RowDichSingles.other_f2839
#print axioms Erdos811.Cert.RowDichSingles.other_f61
#print axioms Erdos811.Cert.RowDichSingles.other_f47637
#print axioms Erdos811.Cert.RowDichSingles.other_excluded
#print axioms Erdos811.Cert.RowDichSingles.singlesFinite_excluded_of_rest
#print axioms Erdos811.Cert.RowDichSingles.classBSinglesExcluded_of_rest
