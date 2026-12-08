#!/usr/bin/env python3
"""lat1.py IN OUT: a binary file as UTF-8 text with one character per byte (byte b -> U+00b), for include_str.
Untrusted: Lean's `latin1Bytes` maps it back, and the core checker checks the result."""
import sys
open(sys.argv[2], 'wb').write(open(sys.argv[1], 'rb').read().decode('latin-1').encode('utf-8'))
