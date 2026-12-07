#!/usr/bin/env python3
"""Synthetic .olean files whose first array object is not the root's imports
(leanprover/con-leche#30, task #648).

Lean's import takes a module's imports from the root `ModuleData` the header
names (`CompactedRegion.read`, then `.imports`); where in the file the objects
lie is no part of the format.  Lean's compactor happens to write the imports
array first, and a reader that took "the first array" for the imports read a
crafted file differently from Lean.  These files put an empty decoy array first.

  decoy.py DIR issue   M's exported root imports Evil; its server and private
                       roots import the decoy (nothing): the parts disagree
  decoy.py DIR agree   every root of M imports Evil

Evil is a module of the module system holding `False`, `False.rec` and the
ill-typed `boom : False := False`; Main imports M; Sol is a module of one
theorem, `ok`, which M states too (a solution for `--compare M Sol`).
"""
import struct, sys
from pathlib import Path

TAG_ARRAY, TAG_STRING = 246, 249


def scalar(n): return (n << 1) | 1
def word_up(n): return (n + 7) // 8 * 8


class Part:
    """One compacted file: objects laid end to end from offset 96, each
    pointing below itself; base address `base`."""

    def __init__(self, base):
        self.base = base
        self.buf = bytearray(96)
        self.buf[0:5] = b"olean"
        self.buf[5] = 2            # format version
        self.buf[6] = 1            # GMP bignums
        self.buf[7:13] = b"4.36.0"
        struct.pack_into("<Q", self.buf, 80, base)

    def _obj(self, hdr, body):
        addr = self.base + len(self.buf)
        self.buf += hdr + body
        self.buf += b"\0" * (word_up(len(self.buf)) - len(self.buf))
        return addr

    def ctor(self, tag, ptrs, scalars=b""):
        sz = word_up(8 + 8 * len(ptrs) + len(scalars))
        return self._obj(struct.pack("<iHBB", 0, sz, len(ptrs), tag),
                         b"".join(struct.pack("<Q", p) for p in ptrs) + scalars)

    def string(self, s):
        raw = s.encode() + b"\0"
        return self._obj(struct.pack("<iHBB", 0, 0, 0, TAG_STRING),
                         struct.pack("<QQQ", len(raw), len(raw), len(s)) + raw)

    def array(self, elems):
        return self._obj(struct.pack("<iHBB", 0, 0, 0, TAG_ARRAY),
                         struct.pack("<QQ", len(elems), len(elems)) +
                         b"".join(struct.pack("<Q", e) for e in elems))

    def list(self, elems):
        cur = scalar(0)
        for e in reversed(elems):
            cur = self.ctor(1, [e, cur])
        return cur

    def name(self, dotted):
        cur = scalar(0)
        for p in dotted.split("."):
            cur = self.ctor(1, [cur, self.string(p)], b"\0" * 8)
        return cur

    def import_(self, mod):  # a public import
        return self.ctor(0, [self.name(mod)], bytes([0, 1, 0]))

    # expressions
    def sort(self, u): return self.ctor(3, [u], b"\0" * 8)
    def const(self, n): return self.ctor(4, [n, scalar(0)], b"\0" * 8)
    def bvar(self, i): return self.ctor(0, [scalar(i)], b"\0" * 8)
    def pi(self, d, b): return self.ctor(7, [scalar(0), d, b], b"\0" * 9)
    def lam(self, d, b): return self.ctor(6, [scalar(0), d, b], b"\0" * 9)
    def app(self, f, a): return self.ctor(5, [f, a], b"\0" * 8)

    def cval(self, n, lps, ty): return self.ctor(0, [n, self.list(lps), ty])

    def thm(self, dotted, ty, val):
        n = self.name(dotted)
        tv = self.ctor(0, [self.cval(n, [], ty), val, self.list([n])])
        return n, self.ctor(2, [tv])

    def false_(self):
        prop = self.sort(scalar(0))
        f = self.name("False")
        alls = self.list([f])
        ind = self.ctor(0, [self.cval(f, [], prop), scalar(0), scalar(0), alls,
                            self.list([]), scalar(0)], bytes([0, 0, 0]))
        u = self.name("u")
        sort_u = self.sort(self.ctor(4, [u], b"\0" * 8))
        fc = self.const(f)
        rec_ty = self.pi(self.pi(fc, sort_u), self.pi(fc, self.app(self.bvar(1), self.bvar(0))))
        r = self.name("False.rec")
        rec = self.ctor(0, [self.cval(r, [u], rec_ty), alls, scalar(0), scalar(0), scalar(1),
                            scalar(0), self.list([])], bytes([0, 0]))
        return [(f, self.ctor(5, [ind])), (r, self.ctor(7, [rec]))]

    def id_thm(self):  # ok : ∀ p : Prop, p → p := fun p h => h
        prop = self.sort(scalar(0))
        ty = self.pi(prop, self.pi(self.bvar(0), self.bvar(1)))
        val = self.lam(prop, self.lam(self.bvar(0), self.bvar(0)))
        return self.thm("ok", ty, val)

    def module_data(self, imports, consts):
        return self.ctor(0, [imports, self.array([n for n, _ in consts]),
                             self.array([c for _, c in consts]), self.array([]),
                             self.array([])], bytes([1]))

    def finish(self, root):
        struct.pack_into("<Q", self.buf, 88, root)
        return bytes(self.buf)


def write_module(d, m, base, exported, build_rest):
    """`exported` the bytes of M.olean; the server and private parts, each one
    root after it in the address space, by `build_rest(part)`."""
    (d / f"{m}.olean").write_bytes(exported)
    nxt = base + len(exported) + 0x1000
    for ext in ["olean.server", "olean.private"]:
        p = Part(nxt)
        b = p.finish(build_rest(p))
        (d / f"{m}.{ext}").write_bytes(b)
        nxt += len(b) + 0x1000


def main():
    d, variant = Path(sys.argv[1]), sys.argv[2]
    assert variant in ("issue", "agree")
    d.mkdir(parents=True, exist_ok=True)

    # Evil: False, False.rec and boom : False := False
    e = Part(0x300000)
    imps = e.array([])
    cs = e.false_()
    fc = e.const(e.name("False"))
    cs.append(e.thm("boom", fc, fc))
    root_e = e.module_data(imps, cs)
    write_module(d, "Evil", 0x300000, e.finish(root_e), lambda p: root_e)

    # M: the decoy first, then the imports its exported root names
    m = Part(0x100000)
    decoy = m.array([])
    real = m.array([m.import_("Evil")])
    cs = [m.id_thm()]
    root_m = m.module_data(real, cs)
    rest = root_m if variant == "agree" else None
    exported = m.finish(root_m)

    def m_rest(p):
        if rest is not None:
            return rest
        # the views below the exported one: M.olean's constants, the decoy's imports
        g = (root_m - 0x100000)
        cn, cc = struct.unpack_from("<QQ", exported, g + 16)
        return p.ctor(0, [decoy, cn, cc, p.array([]), p.array([])], bytes([1]))
    write_module(d, "M", 0x100000, exported, m_rest)

    # Main imports M
    u = Part(0x200000)
    root_u = u.module_data(u.array([u.import_("M")]), [])
    write_module(d, "Main", 0x200000, u.finish(root_u), lambda p: root_u)

    # Sol: ok, no imports
    s = Part(0x400000)
    cs = [s.id_thm()]
    root_s = s.module_data(s.array([]), cs)
    write_module(d, "Sol", 0x400000, s.finish(root_s), lambda p: root_s)


if __name__ == "__main__":
    main()
