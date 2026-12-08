#!/bin/bash
# Regenerates, into lean/.lake/m2/, the data that the round-3 files in Erdos811/Cert/ include:
#   * the LRAT proofs of the six average-word instances of the classes 3043 and 10125 and of the
#     six instances with an averaging functional of class 43443, region t <= 1.02 lambda
#     (certificate files: prover/lanes/LQT/certs_sf/, read in place);
#   * the certificates of the batches `epD_3 cubes 0..24` (design L1) and `rg3 cubes 0..1`
#     (design RG) of lane L-QC, exported from the stored pools of cuts, and their LRAT proofs.
# Run after `lake build engine` and `./scripts/make_all_lrat.sh`, before `lake build`.
# Needs python3 with numpy, scipy and python-sat (only for the lane's exporter).
set -e
HERE="$(cd "$(dirname "$0")/.." && pwd)"
LANES="$HERE/../prover/lanes"
export OUT="$HERE/.lake/m2"
mkdir -p "$OUT"
for cls in c3043 c10125; do
  for a in 0 1 2 3 4 5; do
    "$HERE/scripts/make_lrat.sh" "$LANES/LQT/certs_sf/${cls}_tfree_AW_s00c${a}_none.json" "${cls}_tfree_AW_s00c${a}_none"
  done
done
for a in 0 1 2 3 4 5; do
  "$HERE/scripts/make_lrat.sh" "$LANES/LQT/certs_sf/c43443_free_t1los_AVG_c${a}.json" "c43443_free_t1los_AVG_c${a}"
done
"$HERE/scripts/make_cube_cert.sh" epD_3 0 24 cq
"$HERE/scripts/make_cube_lrat.sh" "$OUT/cert_epD_3_0_24.json" cert_epD_3_0_24
CONDS=0 "$HERE/scripts/make_cube_cert.sh" rg3 0 1 cq3
"$HERE/scripts/make_cube_lrat.sh" "$OUT/cert_rg3_0_1.json" cert_rg3_0_1
