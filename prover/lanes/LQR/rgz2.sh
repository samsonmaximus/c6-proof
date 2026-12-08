#!/bin/sh
# rgz2.sh: compress every certificate above 150 kB (byte-identical check of the decompressed content before the original is removed)
for f in $(find certs -name '*.json' -size +150k | sort); do
  m0=$(md5sum < $f | cut -d' ' -f1); gzip -6 -c $f > $f.gz || exit 1
  m1=$(gzip -dc $f.gz | md5sum | cut -d' ' -f1)
  if [ "$m0" = "$m1" ]; then rm $f; else echo "MISMATCH $f"; rm -f $f.gz; fi
done
