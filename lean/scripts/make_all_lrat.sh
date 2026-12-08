#!/bin/bash
# Regenerates the LRAT proofs that the files in Erdos811/Cert/ include (into lean/.lake/m1/).
# Run after `lake build engine` and before `lake build`.
set -e
HERE="$(cd "$(dirname "$0")/.." && pwd)"
LANES="$HERE/../prover/lanes"
"$HERE/scripts/make_lrat.sh" "$LANES/LQD/certs/t3_c21_00_11.json" t3_c21_00_11
"$HERE/scripts/make_lrat.sh" "$LANES/LQD/certs/starlem_12_123c_both_hand_vcol.json" starlem_12_123c_both_hand_vcol
"$HERE/scripts/make_lrat.sh" "$LANES/LQD/certs/full36_pairs.json" full36_pairs
"$HERE/scripts/make_lrat.sh" "$LANES/LQT/certs/c5103_act02s_C2_t44c5_z00r0.json" c5103_act02s_C2_t44c5_z00r0
