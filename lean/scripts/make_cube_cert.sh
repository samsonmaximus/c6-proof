#!/bin/bash
# make_cube_cert.sh TAG FIRST LAST [ENGINE]
#
# Regenerates a certificate of lane L-QC for the cubes FIRST..LAST of the run TAG from the stored
# pool of cuts (prover/lanes/LQC/state_TAG/pool.pkl, cubes_TAG.jsonl), as lane L-QC's certify.py
# does, into lean/.lake/m2/cert_TAG_FIRST_LAST.json.  The lane's engine (cq.py, cq2.py, cq3.py)
# is copied to lean/.lake/m2/lqc_copy and run there, so that nothing is written in the lane's
# directory; only its exporter is used (no verifier of the lane is run).
# ENGINE: cq (design L1, default), cq2 or cq3 (see prover/lanes/LQC/REPORT2.md for the settings
# KEYS, JOINS, CONDS of the runs with joins and conditional words).
set -e
HERE="$(cd "$(dirname "$0")/.." && pwd)"
LQC="$HERE/../prover/lanes/LQC"
W="$HERE/.lake/m2/lqc_copy"
TAG="$1"; A="$2"; B="$3"; export ENGINE="${4:-cq}"
# further settings of the lane engine are taken from the environment (KEYS, JOINS, CONDS)
mkdir -p "$W/state_$TAG"
cp "$LQC/cq.py" "$LQC/cq2.py" "$LQC/cq3.py" "$HERE/scripts/lqc_export.py" "$W/"
if [ -f "$LQC/state_$TAG/pool.pkl" ]; then
  cp "$LQC/state_$TAG/pool.pkl" "$W/state_$TAG/"
else
  # runs of the PC job (ep[C-NZ]_*): only the packed state is in git (pc_jobs/LQC_cover_pc/README.md)
  gunzip -c "$HERE/../pc_jobs/LQC_cover_pc/results/packed/$TAG/pool.pkl.gz" > "$W/state_$TAG/pool.pkl"
fi
cp "$LQC/cubes_$TAG.jsonl" "$W/"
(cd "$W" && nice -n 10 python3 lqc_export.py "$TAG" "$HERE/.lake/m2/cert_${TAG}_${A}_${B}.json" "$A" "$B")
