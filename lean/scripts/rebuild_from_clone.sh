#!/bin/bash
# rebuild_from_clone.sh [STAGE ...]                       (lane L-REBUILD, 1 Dec 2026)
#
# Rebuilds the Lean proof of `Erdos811.erdos811_C6_proved` from a clone of the repository alone:
# builds the SAT tools, regenerates every proof file that the Lean sources include and that is
# not in git (3,883 files under lean/.lake/{m1,m2,census,avg,rd,cov,std,qr,cubes}), builds the
# default target, `Erdos811.Remaining.Final` and `Erdos811.General.C6`, and prints the axioms of
# the final theorem.  The record of the run of 1 Dec 2026 (times, memory, checksums, deviations)
# is lean/REBUILD.md.
#
#   lean/scripts/rebuild_from_clone.sh all          # everything; resumable (finished stages are skipped)
#   lean/scripts/rebuild_from_clone.sh STAGE ...    # the given stages, in the given order
#   lean/scripts/rebuild_from_clone.sh status       # which stages are done, which include files are missing
#
# Stages, in the order of `all`, with the wall time, CPU time and largest single-process RSS measured
# in the run of record (1 Dec 2026; 4 cores Xeon 2.1 GHz, 15 GB RAM; `cubes` next to m1 … qr; wall
# times include waiting for the build lock):
#   solvers   CaDiCaL, drat-trim, kissat at pinned commits into REPO/solvers (git-ignored)
#                                                                     53 s wall   161 s CPU   0.3 GB
#   lean      toolchain (elan, file lean-toolchain), Mathlib and its dependencies at the commits of
#             lake-manifest.json with the prebuilt cache; checks that Lake takes Mathlib as built
#                                                                     80 s          17 s      0.8 GB
#   tools     `lake build engine stdengine lratcheck`, the modules the batch drivers build on, lratz
#                                                                    282 s          87 s      4.0 GB
#   census    .lake/census/phi_gen.r.lrat (make_census_lrat.sh)       48 s          48 s      1.5 GB
#   cubes     the 216 class (b) cube batches (cube_driver.py; each batch: certificate from the stored
#             pool with md5 check, LRAT, `lake build` of its two modules, proof deleted)   [background]
#                                                           9,567 s (2.66 h)  20,586 s (5.72 h)  4.8 GB
#             (drat-trim up to 3.5 GB, the lane exporter up to 2.4 GB, each `lake build` 4.0-4.9 GB)
#   m1 m2     rounds 2 and 3 (make_all_lrat.sh, make_m2_lrat.sh)   50 s + 60 s     108 s      0.8 GB
#   avg       2,142 proofs of the average-word files (make_singles_aw0.py, make_singles_thr.py)
#                                                                    348 s         406 s      0.1 GB
#   rd        678 proofs of the row-dichotomy pairs and the 4 "others" (rd_make.py, rd_lrat_kissat.sh)
#                                                                    204 s         286 s      0.6 GB
#   cov       223 proofs of the region covers (cov_make.py)           71 s         132 s      0.5 GB
#   default   `lake build` (the default target)                      546 s       1,606 s      6.6 GB
#   std       class (a): 3 stars and the 38 standard-instance batches (std_driver.py)
#                                                                    790 s         983 s      4.3 GB
#   qr        class (a): the 170 pruned files and proofs of the named L-QR supports (qr_make.py),
#             12 of them solved again with kissat                  3,380 s       5,332 s      4.1 GB
#   final     `lake build Erdos811.Remaining.Final Erdos811.General.C6`   70 s      82 s      4.5 GB
#   axioms    `#print axioms Erdos811.erdos811_C6_proved`, checked: the three standard axioms and
#             `native_decide` axioms only, no `sorryAx`; the type is that of `erdos811_C6`      4 s
#   extras    (not in `all`, not needed for the theorem) the 21 other modules that the build of record
#             had, `ppcube`, `qadump`                                 432 s         756 s      7.7 GB
# In all: 2 h 50 min of wall time from the first stage to the axiom print, 8.3 h of CPU time; the
# least MemAvailable seen was 8.6 GB.  Disk: the build directory lean/.lake/build ends at 13 GB
# (Mathlib in .lake/packages is 7.9 GB more), the generated proof files that stay on disk at 1.4 GB;
# a cube batch needs up to 3 GB of scratch space.  See lean/REBUILD.md.
#
# `all` runs `cubes` in the background next to the stages m1 … qr (about 4 cores busy; set
# E811_SERIAL=1 to run everything in sequence on a small machine), then `final` and `axioms`.
#
# Environment: CUBE_JOBS (default 2; the run of record used 3: the 16 `ab20` batches always run two
# at a time, their drat-trim needs up to 3.5 GB, and the serialized `lake build` up to 5 GB),
# QR_JOBS (default 2), E811_SERIAL, E811_MIN_FREE_GB (the cube driver skips batches, and the stage
# fails and can be resumed, when less disk than this is free; default 2).
#
# Everything is relative to the clone; nothing outside it is read except the Lean toolchain
# (~/.elan), the system compiler and python3 with numpy, scipy and python-sat (the exporter of lane
# L-QC).  Records of the run go to lean/.lake/rebuild/ (git-ignored): NAME.log, NAME.done and the
# drivers' jsonl files; the tracked records of the lanes (prover/lanes/LLEAN*/…) are not touched
# (E811_LOGDIR), and the generated Lean modules in git are compared with their regenerated text but
# never overwritten (E811_KEEP_MODULES=1).  All `lake build` calls take the lock
# lean/.lake/cubes/build.lock, so stages may run side by side.
set -euo pipefail
L="$(cd "$(dirname "$0")/.." && pwd)"          # lean/
REPO="$(dirname "$L")"
R="$L/.lake/rebuild"
LOCK="$L/.lake/cubes/build.lock"
export PATH="$HOME/.elan/bin:$PATH"
export SOLVERS="$REPO/solvers"
export E811_LOGDIR="$R" E811_KEEP_MODULES=1
CUBE_JOBS="${CUBE_JOBS:-2}"
export QR_JOBS="${QR_JOBS:-2}"
mkdir -p "$R" "$L/.lake/cubes"

# Pinned tool versions (the commits used for the build of record, 25-29 Nov 2026).
CADICAL_URL=https://github.com/arminbiere/cadical.git;     CADICAL_REV=e4d9bd93af444c6575a908a24da2c4130cb2a1c7   # 3.1.0
DRATTRIM_URL=https://github.com/marijnheule/drat-trim.git; DRATTRIM_REV=2e3b2dc0ecf938addbd779d42877b6ed69d9a985
KISSAT_URL=https://github.com/arminbiere/kissat.git;       KISSAT_REV=8af8e56f174b778aef3aa45af9f739b2a5f492c2

lakebuild() {   # every Lake build under the shared lock
  # Lake prints, for every import of a Mathlib module by a file without `module`, a warning "… which
  # is designed for use with the module system …": 4.6 million lines (0.8 GB) for the default target,
  # 3.6 GB for `final`.  They are dropped from the logs here.
  (cd "$L" && flock "$LOCK" nice -n 10 lake build "$@" 2>&1 | { grep -v 'designed for use with the module system' || true; })
}

# ------------------------------------------------------------------ stages

st_solvers() {
  mkdir -p "$SOLVERS"; cd "$SOLVERS"
  fetch() {   # DIR URL REV: a shallow checkout of exactly REV
    [ -d "$1/.git" ] || { git init -q "$1"; git -C "$1" remote add origin "$2"; }
    if [ "$(git -C "$1" rev-parse -q --verify HEAD || true)" != "$3" ]; then
      git -C "$1" fetch -q --depth 1 origin "$3"
      git -C "$1" checkout -q -f FETCH_HEAD
      # a checkout at another commit (e.g. made by setup_container.sh, which does not pin) may have left
      # binaries of that commit: remove them, so that the pinned version is built below
      git -C "$1" clean -q -f -d -x
    fi
  }
  fetch cadical "$CADICAL_URL" "$CADICAL_REV"
  [ -x cadical/build/cadical ] || (cd cadical && ./configure && make -j"$(nproc)")
  fetch drat-trim "$DRATTRIM_URL" "$DRATTRIM_REV"
  [ -x drat-trim/drat-trim ] || (cd drat-trim && make)
  fetch kissat "$KISSAT_URL" "$KISSAT_REV"
  [ -x kissat/build/kissat ] || (cd kissat && ./configure && make -j"$(nproc)")
  cadical/build/cadical --version; kissat/build/kissat --version
  md5sum cadical/build/cadical drat-trim/drat-trim kissat/build/kissat
  gcc --version | head -1; python3 --version
  python3 -c "import numpy, scipy, pysat; print('numpy', numpy.__version__, 'scipy', scipy.__version__, 'python-sat', pysat.__version__)"
}

st_lean() {
  cd "$L"
  command -v lake >/dev/null || { echo "no lake on PATH: install elan (lean/README.md, 'Set-up from nothing')"; exit 1; }
  lake --version          # installs the toolchain of the file lean-toolchain on first use
  if [ ! -d .lake/packages/mathlib ]; then
    # Clones the 9 packages at the commits of lake-manifest.json and downloads the prebuilt Mathlib
    # (470 MB, 7 GB unpacked).  NOT exercised in the run of record, where .lake/packages was a
    # hard-link copy of an existing checkout of the same commits (REBUILD.md, deviations).
    lake exe cache get
  fi
  python3 - <<'EOF'
import json, subprocess, sys
bad = 0
for p in json.load(open('lake-manifest.json'))['packages']:
    d = '.lake/packages/' + p['name']
    h = subprocess.run(['git', '-C', d, 'rev-parse', 'HEAD'], capture_output=True, text=True).stdout.strip()
    dirty = subprocess.run(['git', '-C', d, '--no-optional-locks', 'status', '--porcelain'], capture_output=True, text=True).stdout.strip()
    ok = h == p['rev'] and not dirty
    bad += not ok
    print('%-18s %s %s' % (p['name'], h, 'ok (manifest revision, clean tree)' if ok else 'MISMATCH with lake-manifest.json or modified'))
sys.exit(1 if bad else 0)
EOF
  # Lake must take the prebuilt Mathlib as up to date; if this fails, do not let it compile Mathlib.
  (cd "$L" && flock "$LOCK" lake build --no-build Mathlib) && echo "Mathlib: prebuilt, up to date"
}

st_tools() {
  cd "$L"
  lakebuild engine stdengine lratcheck
  # what the batch drivers build on (their own modules then build in seconds), and the census generator
  lakebuild Erdos811.Census.Gen Erdos811.Census.Batch Erdos811.Census.Excluded Erdos811.Std.Sound Erdos811.Std.Pools \
            Erdos811.RowDich.Check Erdos811.Cover.QCheck Erdos811.LratZ
  gcc -O2 -o .lake/lratz scripts/lratz.c
}

st_census() {
  cd "$L"
  ./scripts/make_census_lrat.sh
  echo "39591a6ce9140b133c5178f5c659f9db  .lake/census/phi_gen.cnf" | md5sum -c -
  # the proof file's md5 of record is 6217c72b4d08743e5a140355b124770b; it depends on the solver
  # version, the Lean checker does not care
  md5sum .lake/census/phi_gen.r.lrat
  python3 scripts/list_includes.py --check .lake/census
}

st_m1() { cd "$L"; ./scripts/make_all_lrat.sh; python3 scripts/list_includes.py --check .lake/m1; }

st_m2() { cd "$L"; ./scripts/make_m2_lrat.sh; python3 scripts/list_includes.py --check .lake/m2; }

st_avg() {
  cd "$L"
  python3 scripts/make_singles_aw0.py --lrat & local p1=$!
  python3 scripts/make_singles_thr.py --lrat & local p2=$!
  wait $p1; wait $p2
  python3 scripts/list_includes.py --check .lake/avg
}

st_rd() {
  cd "$L"
  python3 scripts/rd_make.py --lrat
  # the "others" of prover/lanes/LLEANRD/others.json that are not in .lake/m1
  local c
  for c in LQT/certs/s8_small_32_none LQT/certs/star_g1_12_ac LQT/certs/star_am_34; do
    [ -s ".lake/rd/$(basename $c).lrat" ] || OUT="$L/.lake/rd" ./scripts/make_lrat.sh "$REPO/prover/lanes/$c.json" "$(basename $c)"
    rm -f ".lake/rd/$(basename $c).cnf"
  done
  [ -s .lake/rd/starlem_12_12345c_both_hand_vcol.lrat ] || \
    ./scripts/rd_lrat_kissat.sh "$REPO/prover/lanes/LQD/certs/starlem_12_12345c_both_hand_vcol.json" starlem_12_12345c_both_hand_vcol
  python3 scripts/list_includes.py --check .lake/rd
}

st_cov() { cd "$L"; python3 scripts/cov_make.py --lrat; python3 scripts/list_includes.py --check .lake/cov; }

st_default() {
  cd "$L"
  python3 scripts/list_includes.py --closure Erdos811 --check ''     # everything the default target includes is there
  lakebuild
}

st_std() {
  cd "$L"
  mkdir -p .lake/std/stars
  local n
  for n in starlem_12_123_both_hand_vcol starlem_51_1234_c2_hand_vcol starlem_12_12345_both_hand_vcol; do
    if [ ! -s ".lake/std/stars/$n.lratz" ]; then
      OUT="$L/.lake/std/stars" ./scripts/make_lrat.sh "$REPO/prover/lanes/LQD/certs/$n.json" "$n"
      .lake/lratz ".lake/std/stars/$n.lrat" ".lake/std/stars/$n.lratz"
      rm -f ".lake/std/stars/$n.lrat" ".lake/std/stars/$n.cnf"
    fi
  done
  python3 scripts/std_driver.py run -j 2
  python3 - "$R/std_batches.jsonl" 38 <<'EOF'
import json, sys
ok = {}
for l in open(sys.argv[1]):
    r = json.loads(l)
    if r.get('ok'): ok[r['idx']] = r
    elif r.get('invalidated'): ok.pop(r['idx'], None)
print('std batches ok:', len(ok), 'of', sys.argv[2], '; modules differing from git:', sum('differs' in r.get('modules', []) for r in ok.values()))
sys.exit(0 if len(ok) == int(sys.argv[2]) else 1)
EOF
  lakebuild Erdos811.Cert.ClassA.Final
}

st_qr() {
  cd "$L"
  python3 scripts/qr_make.py --lrat
  # the 12 large proofs that the lane re-solved with kissat (prover/lanes/LLEANQR/lrat.jsonl)
  local k
  for k in r4_reg12_T13 r24_diag_12_hand r46_diag_13_hand r51_sum_12_hand r43_diag_12_hand r46_diag_12_hand \
           r25_diag_15_hand r51_sum_31_hand r28_diag_12_hand r40_diag_12_hand r23_diag_12_hand r4_diag_13_hand; do
    grep -q "\"file\": \"LQR/certs/$k.json.gz\", \"solver\": \"kissat\", .*\"ok\": true" "$R/qr_lrat.jsonl" || \
      python3 scripts/qr_make.py --kissat "LQR/certs/$k.json.gz"
  done
  python3 scripts/list_includes.py --check .lake/qr
  lakebuild Erdos811.Cert.ClassAQR.All
}

st_cubes() {
  cd "$L"
  # the 16 ab20 batches first, two at a time (their drat-trim runs need up to 3.5 GB each)
  python3 scripts/cube_driver.py run -j 2 $(seq 0 15)
  python3 scripts/cube_driver.py run -j "$CUBE_JOBS"
  python3 - "$R/cube_batches.jsonl" 216 <<'EOF'
import json, sys
ok = {}
for l in open(sys.argv[1]):
    r = json.loads(l)
    if r.get('ok'): ok[r['idx']] = r
print('cube batches ok:', len(ok), 'of', sys.argv[2], '; modules differing from git:', sum('differs' in r.get('modules', []) for r in ok.values()))
sys.exit(0 if len(ok) == int(sys.argv[2]) else 1)
EOF
  lakebuild Erdos811.Cert.Cubes.All
}

st_final() {
  cd "$L"
  lakebuild Erdos811.Remaining.Final Erdos811.General.C6
  lakebuild     # the default target once more: must be up to date
}

st_extras() {
  # Not needed for the theorem: the modules outside the three targets that the build of record also
  # had (negative tests and `classAExcluded` of lane L-LEAN-QR, the axiom print of lane L-LEAN-STD,
  # the other files of Erdos811/General) and the two executables of the P′ and class (a) pipelines.
  # Needs the files of .lake/qr (stage qr).
  cd "$L"
  lakebuild Erdos811.Cert.ClassAQR.Final Erdos811.Cert.ClassAQR.Test Erdos811.Cert.ClassAQR.Drops Erdos811.Std.Axioms \
            Erdos811.General.C5 Erdos811.General.Examples Erdos811.General.Families Erdos811.General.Forest \
            Erdos811.General.K4 Erdos811.General.K5 Erdos811.General.K6 Erdos811.General.LexPower \
            Erdos811.General.NotMonotone Erdos811.General.Pendant Erdos811.General.RainbowTriangle \
            Erdos811.General.TriangleCore Erdos811.General.UnionBound ppcube qadump
}

st_axioms() {
  cd "$L"
  cat > "$R/axioms_check.lean" <<'EOF'
import Erdos811.Remaining.Final
import Erdos811.General.C6
open Erdos811 in
example : type_of% @erdos811_C6 := erdos811_C6_proved
#check @Erdos811.erdos811_C6_proved
#print axioms Erdos811.erdos811_C6_proved
EOF
  lake env lean "$R/axioms_check.lean" > "$R/axioms.txt"
  python3 - "$R/axioms.txt" <<'EOF'
import re, sys, collections
t = open(sys.argv[1]).read()
m = re.search(r"'Erdos811\.erdos811_C6_proved' depends on axioms: \[(.*?)\]", t, re.S)
assert m, 'no axiom list in the output'
ax = [a.strip() for a in m.group(1).split(',')]
std = [a for a in ax if a in ('propext', 'Classical.choice', 'Quot.sound')]
nd = [a for a in ax if re.fullmatch(r'[\w.]+\._native\.native_decide\.ax_\d+_\d+', a)]
other = [a for a in ax if a not in std and a not in nd]
print(t[:t.index("'Erdos811.erdos811_C6_proved' depends")].strip())
print('axioms: %d in all; standard: %s; native_decide: %d; other: %s' % (len(ax), ', '.join(std), len(nd), other or 'none'))
kind = collections.Counter()
for a in nd:
    a = a.split('._native')[0].split('.')
    kind['.'.join(a[:-1] + [re.sub(r'\d+', 'N', a[-1])])] += 1
for k, v in sorted(kind.items()):
    print('  %5d  %s' % (v, k))
ok = len(std) == 3 and not other and 'sorryAx' not in t and 'error' not in t
print('RESULT:', 'OK (standard axioms and native_decide only, no sorryAx)' if ok else 'FAILED')
sys.exit(0 if ok else 1)
EOF
}

# ------------------------------------------------------------------ driver

run_stage() {   # run_stage NAME: once; output in $R/NAME.log, time and peak memory in $R/NAME.done
  local n="$1"
  declare -F "st_$n" >/dev/null || { echo "unknown stage: $n"; exit 2; }
  if [ -f "$R/$n.done" ]; then echo "== $n: done before ($(cat "$R/$n.done"))"; return 0; fi
  echo "== $n: start $(date -u +%FT%TZ)"
  if python3 "$L/scripts/timemem.py" bash "$0" --run "$n" >> "$R/$n.log" 2>&1; then
    echo "$(date -u +%FT%TZ) $(tail -1 "$R/$n.log")" > "$R/$n.done"
    echo "== $n: ok   $(cat "$R/$n.done")"
  else
    echo "== $n: FAILED $(date -u +%FT%TZ); see $R/$n.log"; tail -15 "$R/$n.log"; return 1
  fi
}

status() {
  local n
  for n in solvers lean tools census cubes m1 m2 avg rd cov default std qr final axioms extras; do
    if [ -f "$R/$n.done" ]; then echo "$n: $(cat "$R/$n.done")"; else echo "$n: not done"; fi
  done
  python3 "$L/scripts/list_includes.py" --summary
  df -h "$L" | tail -1
}

case "${1:-}" in
  --run) set -x; "st_$2" ;;
  status) status ;;
  all)
    for n in solvers lean tools census; do run_stage $n; done
    if [ "${E811_SERIAL:-0}" = 1 ]; then
      for n in cubes m1 m2 avg rd cov default std qr; do run_stage $n; done
    else
      run_stage cubes & cubes_pid=$!
      rc=0
      for n in m1 m2 avg rd cov default std qr; do run_stage $n || { rc=1; break; }; done
      wait $cubes_pid || rc=1
      [ $rc = 0 ] || { echo "a stage failed; fix and run again (finished stages are skipped)"; exit 1; }
    fi
    run_stage final; run_stage axioms ;;
  "") sed -n '2,45p' "$0" ;;
  *) for n in "$@"; do run_stage "$n"; done ;;
esac
