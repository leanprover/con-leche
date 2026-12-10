#!/usr/bin/env python3
"""Rewrite the big numbers of format-5 .olean files (task #665).

From format 5 (lean4 #16240) a big `Nat` is a scalar array of one-byte
elements (tag 248, `m_other` 1): the header, `m_size`, `m_capacity`, then
the number's bytes, little-endian; 32-bit digits up to lean4 #17053, 64-bit
ones since.  `object_compactor::alloc` rounds every object up to a word, so a
number of an odd count of 32-bit digits has four zero bytes of padding after
it: the 64-bit form of the same number fits in its place.

  bignum.py widen FILE...
      every big number of an odd count of 32-bit digits grown by its padding
      into its 64-bit form: the file as a toolchain with lean4 #17053 writes
      it (a number of an even count has the same bytes in both)
  bignum.py edit FILE VALUE size=N|byte=I:X|elem=N
      the big number of value VALUE (exactly one in the file): its size (and
      capacity) set to N, its data byte I set to X, or its element size set to N
"""
import struct, sys


def bignums(b):
    """The big numbers' locations and values: scalar arrays of one-byte elements."""
    for o in range(104, len(b) - 24, 8):
        if b[o + 7] == 248 and b[o + 6] == 1:
            sz = struct.unpack_from('<Q', b, o + 8)[0]
            if o + 24 + sz <= len(b):
                yield o, sz, int.from_bytes(b[o + 24:o + 24 + sz], 'little')


def setsize(b, o, n):
    struct.pack_into('<QQ', b, o + 8, n, n)


def main():
    cmd = sys.argv[1]
    if cmd == 'widen':
        for p in sys.argv[2:]:
            b = bytearray(open(p, 'rb').read())
            n = 0
            for o, sz, _ in list(bignums(b)):
                if sz % 8 == 4:
                    assert b[o + 24 + sz:o + 28 + sz] == b'\0\0\0\0', (p, o)
                    setsize(b, o, sz + 4)
                    n += 1
            open(p, 'wb').write(b)
            print(f'{p}: {n} widened', file=sys.stderr)
    elif cmd == 'edit':
        p, value, action = sys.argv[2], int(sys.argv[3]), sys.argv[4]
        b = bytearray(open(p, 'rb').read())
        hits = [o for o, _, v in bignums(b) if v == value]
        assert len(hits) == 1, (p, value, hits)
        o = hits[0]
        key, arg = action.split('=')
        if key == 'size':
            setsize(b, o, int(arg))
        elif key == 'byte':
            i, x = arg.split(':')
            b[o + 24 + int(i)] = int(x, 0)
        elif key == 'elem':
            b[o + 6] = int(arg)
        else:
            sys.exit(f'unknown edit {action}')
        open(p, 'wb').write(b)
    else:
        sys.exit(__doc__)


main()
