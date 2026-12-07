#!/usr/bin/env python3
"""A format-2 .olean file written in format 4's framing (task #654).

Format 4 (lean4 #16214) puts the data's size between the 88-byte header and
the data, and closure tables after it: `u32 num_closure_offsets`, the
offsets, `u32 num_libs`, the libraries.  A file without closures ends in
eight zero bytes.  Byte 0 of a file still stands for the header's base
address, so the copy's base address is the original's minus 8: the data
moves 8 bytes into the file, and every object keeps its address (the
pointers in the data are unchanged).  The base addresses of a module's
three files are 64 KiB apart, so the 16 bytes more keep them apart.

  reframe4.py SRC DST    every *.olean* file below SRC, reframed, to DST

The files keep the five-field `ModuleData` of the toolchain that wrote them;
a real format-4 toolchain (v4.37) also writes a seven-field one
(tests/olean/lib-rc).
"""
import struct, sys
from pathlib import Path

src, dst = Path(sys.argv[1]), Path(sys.argv[2])
for p in sorted(src.rglob('*.olean*')):
    b = p.read_bytes()
    assert b[5] == 2, p
    base = struct.unpack_from('<Q', b, 80)[0]
    out = bytearray(b[:88])
    out[5] = 4
    struct.pack_into('<Q', out, 80, base - 8)
    out += struct.pack('<Q', len(b) - 88)
    out += b[88:]
    out += struct.pack('<II', 0, 0)
    q = dst / p.relative_to(src)
    q.parent.mkdir(parents=True, exist_ok=True)
    q.write_bytes(bytes(out))
