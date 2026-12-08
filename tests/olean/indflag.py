#!/usr/bin/env python3
"""Flip one scalar byte of every `InductiveVal` in .olean files (task #655).

An `inductInfo` (`ConstantInfo` tag 5, one field) points at its
`InductiveVal`: a constructor of six pointer fields, then its scalar bytes
(`isRec isUnsafe`, then `isReflexive` in Lean's old layout, or
`isImpredicative isK hasProjections hasEta hasLargeElim` in the new one).

  indflag.py K FILE...    byte K of every InductiveVal's scalar area, flipped
"""
import struct, sys

k = int(sys.argv[1])
for p in sys.argv[2:]:
    b = bytearray(open(p, 'rb').read())
    base = struct.unpack_from('<Q', b, 80)[0]
    n = 0
    for o in range(0, len(b) - 16, 8):
        if b[o + 7] == 5 and b[o + 6] == 1:
            v = struct.unpack_from('<Q', b, o + 8)[0] - base
            if 0 <= v < o and v + 64 <= len(b) and b[v + 7] == 0 and b[v + 6] == 6:
                b[v + 56 + k] ^= 1
                n += 1
    open(p, 'wb').write(b)
    print(f'{p}: {n} flipped', file=sys.stderr)
