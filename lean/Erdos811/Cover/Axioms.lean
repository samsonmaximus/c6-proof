/-
Axiom audit of lane L-LEAN-COV (covers by regions).  The soundness theorems of
`Erdos811/Cover/Sound.lean` use the three standard axioms only; the class theorems add the
`native_decide` axioms of their checker runs (`Erdos811/Cert/CoverSingles/C<cls>.lean`) and of
the theorems they build on (lanes L-LEAN-G, L-LEAN-RD).
-/
import Erdos811.Cover.Sound
import Erdos811.Cover.Test
import Erdos811.Cert.CoverSingles.All

#print axioms Erdos811.Cover.cover_table
#print axioms Erdos811.Cover.transport
#print axioms Erdos811.Cover.Excluded.of_coverOk
#print axioms Erdos811.Cover.ExcludedFor.of_coverOk
#print axioms Erdos811.Cover.Excluded.split
#print axioms Erdos811.Cover.ExcludedFor.split
#print axioms Erdos811.Cover.excludedReg_of_checkDich
#print axioms Erdos811.Cover.excludedReg_of_checkCertH
#print axioms Erdos811.Cover.excludedForReg_of_checkAvgAll
#print axioms Erdos811.Cover.thrRegion_subset
#print axioms Erdos811.Cert.CoverSingles.cov_f1
#print axioms Erdos811.Cert.CoverSingles.cov_f8494
#print axioms Erdos811.Cert.CoverSingles.cov_s47639
#print axioms Erdos811.Cert.CoverSingles.coverFinite_excluded
#print axioms Erdos811.Cert.CoverSingles.coverSample_excluded
#print axioms Erdos811.Cert.CoverSingles.classBSinglesExcluded
