#!/usr/bin/env python3
"""deflate.py IN OUT: raw DEFLATE (zlib level 9, wbits -15) of IN.  Untrusted (Lean's checker reads the inflated bytes)."""
import sys, zlib
c = zlib.compressobj(9, zlib.DEFLATED, -15, 9)
open(sys.argv[2], 'wb').write(c.compress(open(sys.argv[1], 'rb').read()) + c.flush())
