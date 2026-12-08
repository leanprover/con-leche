#!/usr/bin/env python3
"""A format-2 .olean file rewritten as Lean v4.37 writes format 4 (tasks #654, #655).

Format 4 (lean4 #16214) puts the data's size between the 88-byte header and
the data, and closure tables after it: `u32 num_closure_offsets`, the
offsets, `u32 num_libs`, the libraries.  A file without closures ends in
eight zero bytes.  Byte 0 of a file still stands for the header's base
address, so the copy's base address is the original's minus 8: the data
moves 8 bytes into the file, and every object keeps its address.  The base
addresses of a module's three files are 64 KiB apart, so the bytes added
keep them apart.

Lean's `ModuleData` of format 4 has seven pointer fields, the last two the
prefix trees over the constant names (lean4 #14362).  The root is the
file's last object, so the copy grows it in place by two fields, both
`none` (the scalar 1); the reader does not read them.  (A part holding
nothing of its own points its root slot at an earlier part's root.)

  reframe4.py SRC DST [--version V] [--format F] [--root-fields N]

Every *.olean* file below SRC, to DST: in format F (4, the default; 2 keeps
the framing), with a root of N pointer fields (7, the default for format 4;
5 for format 2), and, with --version, the header's Lean version string V.
"""
import struct, sys
from pathlib import Path

args = sys.argv[1:]
src, dst = Path(args[0]), Path(args[1])
opts = dict(zip(args[2::2], args[3::2]))
fmt = int(opts.get('--format', '4'))
fields = int(opts.get('--root-fields', '7' if fmt == 4 else '5'))
version = opts.get('--version')

for p in sorted(src.rglob('*.olean*')):
    b = bytearray(p.read_bytes())
    assert b[5] == 2, p
    base = struct.unpack_from('<Q', b, 80)[0]
    ro = struct.unpack_from('<Q', b, 88)[0] - base
    # a part with nothing of its own points its root slot at an earlier file's root
    own = 0 <= ro < len(b)
    assert not own or (b[ro + 6] == 5 and b[ro + 7] == 0 and ro + 56 == len(b)), p
    if fields != 5 and own:
        extra = fields - 5
        scalars = bytes(b[ro + 48:ro + 56])
        del b[ro + 48:]
        b += struct.pack('<Q', 1) * extra + scalars
        b[ro + 6] = fields
        struct.pack_into('<H', b, ro + 4, 56 + 8 * extra)
    if version is not None:
        v = version.encode()
        assert len(v) <= 32
        b[7:40] = v + bytes(33 - len(v))
    if fmt == 4:
        out = bytearray(b[:88])
        out[5] = 4
        struct.pack_into('<Q', out, 80, base - 8)
        out += struct.pack('<Q', len(b) - 88)
        out += b[88:]
        out += struct.pack('<II', 0, 0)
        b = out
    q = dst / p.relative_to(src)
    q.parent.mkdir(parents=True, exist_ok=True)
    q.write_bytes(bytes(b))
