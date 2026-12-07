#!/usr/bin/env python3
"""The fixtures of module names that are no paths (task #649, issue #31).

Writes `.olean` files of the classic format (no module system) into the directory given,
after the issue's reproducer: a minimal object writer, laid out as Lean's compactor lays
an `.olean` out (the imports first).  Usage: badnames.py <dir>; it makes

  trusted/FalseChal.olean        boom : False := sorry, with Bool, False and sorryAx
  trusted/TrustedRoot/           a root directory holding nothing
  trusted2/                      an empty second trusted directory
  outside/FakeChal.olean         ok : ∀ P : Prop, P → P, outside every search path
  untrusted/GoodSol.olean        the same, a solution
  untrusted/SolAlias.olean       derived_false : False := boom, importing «./FalseChal»
  trusted/ChalAbs.olean          ok, importing TrustedRoot.«<dir>/outside/FakeChal»
  untrusted/Imp<Shape>.olean     ok, importing a module name of each rejected shape
  untrusted/ImpGood.olean        ok, importing GoodSol
"""
import struct, sys
from pathlib import Path

BASE = 0x10000000


class Olean:
    def __init__(self):
        self.buf = bytearray(96)

    def _alloc(self, raw):
        self.buf.extend(b"\0" * (-len(self.buf) % 8))
        off = len(self.buf)
        self.buf.extend(raw)
        self.buf.extend(b"\0" * (-len(self.buf) % 8))
        return BASE + off

    @staticmethod
    def scalar(n):
        return (n << 1) | 1

    def ctor(self, tag, objs, scalars=b""):
        raw = 8 + 8 * len(objs) + len(scalars)
        size = (raw + 7) // 8 * 8
        body = b"".join(struct.pack("<Q", x) for x in objs) + scalars
        return self._alloc(struct.pack("<iHBB", 0, size, len(objs), tag) + body
                           + b"\0" * (size - raw))

    def string(self, s):
        b = s.encode() + b"\0"
        return self._alloc(struct.pack("<iHBBQQQ", 0, 0, 0, 249, len(b), len(b), len(s)) + b)

    def array(self, xs):
        return self._alloc(struct.pack("<iHBBQQ", 0, 0, 0, 246, len(xs), len(xs))
                           + b"".join(struct.pack("<Q", x) for x in xs))

    def lst(self, xs):
        cur = self.scalar(0)
        for x in reversed(xs):
            cur = self.ctor(1, [x, cur])
        return cur

    def name(self, comps):
        cur = self.scalar(0)
        for c in comps:
            if isinstance(c, str):
                cur = self.ctor(1, [cur, self.string(c)], struct.pack("<Q", 0))
            else:
                cur = self.ctor(2, [cur, self.scalar(c)], struct.pack("<Q", 0))
        return cur

    def nm(self, s):
        return self.name(s.split("."))

    # levels and expressions
    def zero(self): return self.scalar(0)
    def succ(self, u): return self.ctor(1, [u], struct.pack("<Q", 0))
    def param(self, n): return self.ctor(4, [n], struct.pack("<Q", 0))
    def bvar(self, i): return self.ctor(0, [self.scalar(i)], struct.pack("<Q", 0))
    def sort(self, u): return self.ctor(3, [u], struct.pack("<Q", 0))
    def const(self, n, us): return self.ctor(4, [n, self.lst(us)], struct.pack("<Q", 0))
    def app(self, f, a): return self.ctor(5, [f, a], struct.pack("<Q", 0))
    def lam(self, n, t, b): return self.ctor(6, [n, t, b], struct.pack("<QB", 0, 0))
    def pi(self, n, t, b): return self.ctor(7, [n, t, b], struct.pack("<QB", 0, 0))

    # constants
    def cval(self, n, lps, ty): return self.ctor(0, [n, self.lst(lps), ty])
    def axiom(self, n, lps, ty):
        return self.ctor(0, [self.ctor(0, [self.cval(n, lps, ty)], bytes([0]))])
    def thm(self, n, ty, val):
        return self.ctor(2, [self.ctor(0, [self.cval(n, [], ty), val, self.lst([n])])])
    def induct(self, n, ty, ctors):
        return self.ctor(5, [self.ctor(0, [self.cval(n, [], ty), self.scalar(0), self.scalar(0),
                                           self.lst([n]), self.lst(ctors), self.scalar(0)],
                                       bytes([0, 0, 0]))])
    def ctorc(self, n, ty, ind, i):
        return self.ctor(6, [self.ctor(0, [self.cval(n, [], ty), ind, self.scalar(i),
                                           self.scalar(0), self.scalar(0)], bytes([0]))])
    def rec(self, n, lps, ty, ind, nminors, rules):
        rs = [self.ctor(0, [c, self.scalar(0), rhs]) for c, rhs in rules]
        return self.ctor(7, [self.ctor(0, [self.cval(n, lps, ty), self.lst([ind]), self.scalar(0),
                                           self.scalar(0), self.scalar(1), self.scalar(nminors),
                                           self.lst(rs)], bytes([0, 0]))])

    def finish(self, imports, consts):
        imps = self.array([self.ctor(0, [self.name(c)], bytes([1, 1, 0])) for c in imports])
        cs = consts(self)
        root = self.ctor(0, [imps, self.array([n for n, _ in cs]), self.array([c for _, c in cs]),
                             self.array([]), self.array([])], bytes([0]))
        self.buf[0:5] = b"olean"
        self.buf[5] = 2
        self.buf[6] = 1
        struct.pack_into("<Q", self.buf, 80, BASE)
        struct.pack_into("<Q", self.buf, 88, root)
        return bytes(self.buf)


def false_sorry(b):
    """Bool, False, sorryAx, and boom : False := sorryAx False false."""
    Bool, bf, bt, brec = b.nm("Bool"), b.nm("Bool.false"), b.nm("Bool.true"), b.nm("Bool.rec")
    F, frec, sorry, boom = b.nm("False"), b.nm("False.rec"), b.nm("sorryAx"), b.nm("boom")
    u, a, syn, mo, t, mf, mt = (b.nm(x) for x in ["u", "α", "synthetic", "motive", "t", "f", "tr"])
    lu = b.param(u)
    cB, cf, ct, cF = b.const(Bool, []), b.const(bf, []), b.const(bt, []), b.const(F, [])
    mty = b.pi(t, cB, b.sort(lu))
    brec_ty = b.pi(mo, mty, b.pi(mf, b.app(b.bvar(0), cf), b.pi(mt, b.app(b.bvar(1), ct),
              b.pi(t, cB, b.app(b.bvar(3), b.bvar(0))))))
    def rhs(i):
        return b.lam(mo, mty, b.lam(mf, b.app(b.bvar(0), cf), b.lam(mt, b.app(b.bvar(1), ct),
                                                                    b.bvar(i))))
    fmty = b.pi(t, cF, b.sort(lu))
    frec_ty = b.pi(mo, fmty, b.pi(t, cF, b.app(b.bvar(1), b.bvar(0))))
    sorry_ty = b.pi(a, b.sort(lu), b.pi(syn, cB, b.bvar(1)))
    boom_val = b.app(b.app(b.const(sorry, [b.zero()]), cF), cf)
    return [
        (Bool, b.induct(Bool, b.sort(b.succ(b.zero())), [bf, bt])),
        (bf, b.ctorc(bf, cB, Bool, 0)),
        (bt, b.ctorc(bt, cB, Bool, 1)),
        (brec, b.rec(brec, [u], brec_ty, Bool, 2, [(bf, rhs(1)), (bt, rhs(0))])),
        (F, b.induct(F, b.sort(b.zero()), [])),
        (frec, b.rec(frec, [u], frec_ty, F, 0, [])),
        (sorry, b.axiom(sorry, [u], sorry_ty)),
        (boom, b.thm(boom, cF, boom_val)),
    ]


def from_boom(b):
    """derived_false : False := boom."""
    df = b.nm("derived_false")
    return [(df, b.thm(df, b.const(b.nm("False"), []), b.const(b.nm("boom"), [])))]


def valid_true(b):
    """ok : ∀ P : Prop, P → P := fun P h => h."""
    ok, p, h = b.nm("ok"), b.nm("P"), b.nm("h")
    prop = b.sort(b.zero())
    return [(ok, b.thm(ok, b.pi(p, prop, b.pi(h, b.bvar(0), b.bvar(1))),
                       b.lam(p, prop, b.lam(h, b.bvar(0), b.bvar(0)))))]


# the rejected shapes of an imported module name, each with its importer's name
SHAPES = {
    "ImpDotSlash": ["./FalseChal"],
    "ImpAbsolute": ["TrustedRoot", "/etc/FakeChal"],
    "ImpDotDot": ["TrustedRoot", "..", "FalseChal"],
    "ImpDot": ["TrustedRoot", ".", "FalseChal"],
    "ImpEmpty": ["TrustedRoot", ""],
    "ImpBackslash": ["TrustedRoot\\FalseChal"],
    "ImpNum": ["TrustedRoot", 1],
    "ImpDevice": ["TrustedRoot", "Lpt3"],
    "ImpDevExt": ["TrustedRoot", "nul.txt"],
    "ImpTrailingDot": ["TrustedRoot", "FalseChal."],
    "ImpLong": ["A" * 201],
    "ImpNonAscii": ["TrüstedRoot"],
}


def main():
    d = Path(sys.argv[1]).resolve()
    for sub in ["trusted/TrustedRoot", "trusted2", "untrusted", "outside"]:
        (d / sub).mkdir(parents=True, exist_ok=True)
    w = lambda p, imps, cs: (d / p).write_bytes(Olean().finish(imps, cs))
    w("trusted/FalseChal.olean", [], false_sorry)
    w("outside/FakeChal.olean", [], valid_true)
    w("untrusted/GoodSol.olean", [], valid_true)
    w("untrusted/SolAlias.olean", [["./FalseChal"]], from_boom)
    w("trusted/ChalAbs.olean", [["TrustedRoot", str(d / "outside/FakeChal")]], valid_true)
    for m, imp in SHAPES.items():
        w(f"untrusted/{m}.olean", [imp], valid_true)
    w("untrusted/ImpGood.olean", [["GoodSol"]], valid_true)


if __name__ == "__main__":
    main()
