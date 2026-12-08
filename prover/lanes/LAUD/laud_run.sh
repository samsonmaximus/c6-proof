#!/bin/sh
# laud_run.sh (L-AUD): regenerates every output of the audit from the snapshot.
#   sh laud_run.sh [SCRATCH [noxcheck]]      (noxcheck: skip the sampled second cover method, which takes about 15 min)
# SCRATCH (default: a directory under /tmp) receives the unpacked snapshot and the big intermediates (pairs.bin, about 420 MB).
# The certificate files of the lanes (LQD/certs, LQR/certs, LQT/certs, LQT/certs_sf, LEAD_PM/aw_sweep/certs) and the referee
# record files (REF_29, REF_35, REF_36, REF_37, REF_41) are read in place; they are not part of the snapshot.
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
SC=${1:-/tmp/laud_scratch}
mkdir -p "$SC/work" "$SC/out"
tar -xzf "$HERE/snapshot.tar.gz" -C "$SC"                      # -> $SC/snap
gcc -O2 -o "$SC/laud_enum" "$HERE/laud_enum.c"
gcc -O3 -march=native -o "$SC/laud_cover" "$HERE/laud_cover.c"
nice -n 10 "$SC/laud_enum" "$SC/laud_classb.bin" > "$SC/out/enum_out.txt"                 # task 1: own census (about 45 s)
cmp "$SC/laud_classb.bin" "$SC/snap/classb_all.bin" && echo "census: byte-identical to classb_all.bin" >> "$SC/out/enum_out.txt"
nice -n 10 python3 "$HERE/laud_cubes.py" "$SC/snap" "$SC/work" > "$SC/out/cubes_out.txt"  # cube table with referee status
nice -n 10 "$SC/laud_cover" "$SC/laud_classb.bin" "$SC/work/cubes.txt" "$SC/work/pairs.bin" > "$SC/out/cover_out.txt" 2>/dev/null   # task 2 (about 80 s)
nice -n 10 python3 "$HERE/laud_cover_table.py" "$SC/work" "$SC/laud_classb.bin" > "$SC/out/cover_table_out.txt"
nice -n 10 python3 "$HERE/laud_certindex.py" "$SC/laud_classb.bin" "$SC/work/certindex.json" > "$SC/out/certindex_out.txt"   # field S of every certificate file (about 4 min)
nice -n 10 python3 "$HERE/laud_named.py" "$SC/snap" "$SC/work" "$SC/out" > "$SC/out/named_out.txt"                     # tasks 3, 4, 5
nice -n 10 python3 "$HERE/laud_sfcheck.py" "$SC/snap" "$SC/out/sf_structure_check.json" > "$SC/out/sfcheck_out.txt"
if [ "$2" != "noxcheck" ]; then
nice -n 10 python3 "$HERE/laud_cover_xcheck.py" "$SC/work" "$SC/laud_classb.bin" "$SC/out/cover_xcheck.json" 40 > "$SC/out/xcheck_out.txt"   # second cover method on a sample (about 10 min)
fi
nice -n 10 python3 "$HERE/laud_extra.py" "$SC/snap" "$SC/work" "$SC/out/extra_checks.json" > "$SC/out/extra_out.txt"
cp "$SC/work/cover_counts.json" "$SC/work/cube_table.json" "$SC/out/"
echo "outputs in $SC/out"
