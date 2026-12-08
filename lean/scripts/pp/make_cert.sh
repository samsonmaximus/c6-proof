#!/bin/bash
# (Moved from lean_p/scripts/ by lane L-LEAN-MERGE; paths now relative to lean/, scripts in lean/scripts/pp/.)
# make_cert.sh K : certificate of record K of `reps` (lean/Erdos811/Pprime/Reps.lean) for the P' checker.
# Writes lean/data/pp/rK.desc and rK.lrat (the .desc files are tracked in git; the .lrat files only if .gitignore allows them, see lean/README.md) and one JSON line of measurements to
# lean/data/pp/measure.jsonl.  Transient files (full CNF, DRAT, full LRAT) go to $PPTMP and are deleted.
set -e
K=$1
LP="$(cd "$(dirname "$0")/../.." && pwd)"     # lean/ (repo-relative; was a fixed path of the first container)
R="$(dirname "$LP")"
S="${SOLVERS:-$R/solvers}"
TMP="${PPTMP:-$LP/.lake/pp_tmp}"
OUT=${PPOUT:-$LP/data/pp}     # PPOUT: write elsewhere (to compare a regenerated certificate with the one in git)
mkdir -p $TMP $OUT
T="python3 -I $LP/scripts/pp/timemem.py"
B=$TMP/r$K
e=$( { $T $LP/.lake/build/bin/ppcube emit $K $B.body $B.fdesc; } 2>&1 )
nv=$(echo "$e" | head -1 | cut -d' ' -f1); nc=$(echo "$e" | head -1 | cut -d' ' -f2)
{ echo "p cnf $nv $nc"; cat $B.body; } > $B.cnf; rm -f $B.body
c=$( { $T timeout 3600 $S/cadical/build/cadical -q $B.cnf $B.drat || true; } 2>&1 | tr '\n' ' ')
d=$( { $T timeout 3600 $S/drat-trim/drat-trim $B.cnf $B.drat -L $B.lrat; } 2>&1 | grep -E '^s |TIMEMEM' | tr '\n' ' ')
rm -f $B.drat $B.cnf
lsz=$(stat -c %s $B.lrat)
k=$( { $T python3 -I $LP/scripts/pp/lrat_core.py $nc $B.lrat $B.fdesc $OUT/r$K.desc $OUT/r$K.lrat; } 2>&1 | tr '\n' ' ')
rm -f $B.lrat $B.fdesc
echo "{\"rec\": $K, \"vars\": $nv, \"clauses\": $nc, \"emit\": \"$(echo "$e" | tail -1)\", \"cadical\": \"$c\", \"drat_trim\": \"$d\", \"full_lrat_bytes\": $lsz, \"core\": \"$k\", \"desc_bytes\": $(stat -c %s $OUT/r$K.desc), \"lrat_bytes\": $(stat -c %s $OUT/r$K.lrat)}" | tee -a $OUT/measure.jsonl
