/-
The axioms of the class (a) theorems of lane L-LEAN-STD.  Expected: `propext`, `Classical.choice`,
`Quot.sound`, and the auxiliary axioms of the `native_decide` runs (one per batch checker run,
`Erdos811.Cert.ClassA.check_sNNN`; the three star checks `check_qd*`; the coverage checks
`recs_all`, `cubes_all`, `listed_all`, `namedQD_masks`), together with those of the theorems of the
project that are used (`Census.Excluded` and the engine: standard axioms only).
-/
import Erdos811.Cert.ClassA.Final
import Erdos811.Std.Test

#print axioms Erdos811.Std.batch3_of_check
#print axioms Erdos811.Std.batch4_of_check
#print axioms Erdos811.Std.excluded_supp_of_batch
#print axioms Erdos811.Std.classAExcluded_of_complete
#print axioms Erdos811.Cert.ClassA.stdBatches_sound
#print axioms Erdos811.Cert.ClassA.nfRecords_excluded
#print axioms Erdos811.Cert.ClassA.nfRecords_S1diag_excluded
#print axioms Erdos811.Cert.ClassA.nfRecords_S1off_excluded
#print axioms Erdos811.Cert.ClassA.nfRecords_M1_excluded
#print axioms Erdos811.Cert.ClassA.nfRecords_M2diag_excluded
#print axioms Erdos811.Cert.ClassA.nfRecords_M2off_excluded
#print axioms Erdos811.Cert.ClassA.cubesA_excluded
#print axioms Erdos811.Cert.ClassA.listedA_excluded
#print axioms Erdos811.Cert.ClassA.namedQD_excluded
#print axioms Erdos811.Cert.ClassA.classAExcluded_of_named
#print axioms Erdos811.Cert.ClassA.classAExcluded_of_QR
