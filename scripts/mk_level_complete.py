#!/usr/bin/env python3
"""Forge the streams of the complete level comparison (task #677).

Official Lean v4.37.0 (our toolchain) compares levels incompletely:
`is_equivalent` normalises and compares syntactically, `is_geq` is a
syntactic walk, and both miss

    U = max (imax (u+1) u) 1      V = max U (u+1)        U = V
    u+1 ≤ max 1 (imax (u+1) u)

(Zulip, lean4lean › Universes).  Official v4.38.0 (lean4#15198, the
canonical form of Lean4Lean) accepts both; so does con-leche since task
#677.  Official cannot elaborate either declaration at v4.37 (it rejects
it), so the streams are written here rather than exported.

  level_complete_equiv   `def s.{u} : Sort (V+1) := Sort U` — the defeq
      `Sort (U+1) =?= Sort (V+1)` of two sorts, `isEquiv (U+1) (V+1)`.
  level_complete_leq     `inductive A.{u} : Sort (max 1 (imax (u+1) u))
      | mk : Sort u → A` — the field's sort `u+1` against the type's,
      `leq (u+1) (max 1 (imax (u+1) u))`.

Usage: scripts/mk_level_complete.py   (writes under tests/e2e/)
"""
import json
import os

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
META = {"meta": {"exporter": {"name": "lean4export", "version": "3.1.0"},
                 "format": {"version": "3.1.0"},
                 "lean": {"githash": "f72c35b3f637c8c6571d353742168ab66cc22c00",
                          "version": "4.29.1"}}}


def dump(name, recs):
    p = os.path.join(ROOT, "tests/e2e", name)
    with open(p, "w") as f:
        for r in recs:
            f.write(json.dumps(r, separators=(",", ":"), ensure_ascii=False) + "\n")
    print("%s: %d lines" % (name, len(recs)))


class S:
    def __init__(self):
        self.recs = [META]
        self.n = 0
        self.l = 0
        self.e = -1

    def name(self, s, pre=0):
        self.n += 1
        self.recs.append({"in": self.n, "str": {"pre": pre, "str": s}})
        return self.n

    def lvl(self, **k):
        self.l += 1
        self.recs.append(dict({"il": self.l}, **k))
        return self.l

    def ex(self, **k):
        self.e += 1
        self.recs.append(dict(k, ie=self.e))
        return self.e

    def U(self, lu):
        """`max (imax (u+1) u) 1`"""
        su = self.lvl(succ=lu)
        im = self.lvl(imax=[su, lu])
        return su, self.lvl(max=[im, self.lvl(succ=0)])


def level_complete_equiv():
    s = S()
    d = s.name("s")
    u = s.name("u")
    lu = s.lvl(param=u)
    su, U = s.U(lu)
    V = s.lvl(max=[U, su])
    ty = s.ex(sort=s.lvl(succ=V))
    val = s.ex(sort=U)
    s.recs.append({"def": {"all": [d], "hints": {"regular": 1}, "levelParams": [u],
                           "name": d, "safety": "safe", "type": ty, "value": val}})
    dump("level_complete_equiv.ndjson", s.recs)


def level_complete_leq():
    s = S()
    A = s.name("A")
    mk = s.name("mk", A)
    rec = s.name("rec", A)
    u = s.name("u")
    v = s.name("v")
    motive = s.name("motive")
    t = s.name("t")
    a = s.name("a")
    lu = s.lvl(param=u)
    lv = s.lvl(param=v)
    su = s.lvl(succ=lu)
    im = s.lvl(imax=[su, lu])
    L = s.lvl(max=[s.lvl(succ=0), im])          # max 1 (imax (u+1) u)
    ty = s.ex(sort=L)
    Au = s.ex(const={"name": A, "us": [lu]})
    mku = s.ex(const={"name": mk, "us": [lu]})
    Su = s.ex(sort=lu)
    ctor_ty = s.ex(forallE={"binderInfo": "default", "name": a, "type": Su, "body": Au})
    sv = s.ex(sort=lv)
    mot_ty = s.ex(forallE={"binderInfo": "default", "name": t, "type": Au, "body": sv})
    b0 = s.ex(bvar=0)
    b1 = s.ex(bvar=1)
    b2 = s.ex(bvar=2)
    mk_a = s.ex(app={"fn": mku, "arg": b0})
    mot_mk_a = s.ex(app={"fn": b1, "arg": mk_a})
    minor_ty = s.ex(forallE={"binderInfo": "default", "name": a, "type": Su, "body": mot_mk_a})
    mot_t = s.ex(app={"fn": b2, "arg": b0})
    f_t = s.ex(forallE={"binderInfo": "default", "name": t, "type": Au, "body": mot_t})
    f_mk = s.ex(forallE={"binderInfo": "default", "name": mk, "type": minor_ty, "body": f_t})
    rec_ty = s.ex(forallE={"binderInfo": "implicit", "name": motive, "type": mot_ty,
                           "body": f_mk})
    app_mk = s.ex(app={"fn": b1, "arg": b0})
    l_a = s.ex(lam={"binderInfo": "default", "name": a, "type": Su, "body": app_mk})
    l_mk = s.ex(lam={"binderInfo": "default", "name": mk, "type": minor_ty, "body": l_a})
    rhs = s.ex(lam={"binderInfo": "default", "name": motive, "type": mot_ty, "body": l_mk})
    s.recs.append({"inductive": {
        "ctors": [{"cidx": 0, "induct": A, "isUnsafe": False, "levelParams": [u],
                   "name": mk, "numFields": 1, "numParams": 0, "type": ctor_ty}],
        "recs": [{"all": [A], "isUnsafe": False, "k": False, "levelParams": [v, u],
                  "name": rec, "numIndices": 0, "numMinors": 1, "numMotives": 1,
                  "numParams": 0, "rules": [{"ctor": mk, "nfields": 1, "rhs": rhs}],
                  "type": rec_ty}],
        "types": [{"all": [A], "ctors": [mk], "isRec": False, "isReflexive": False,
                   "isUnsafe": False, "levelParams": [u], "name": A, "numIndices": 0,
                   "numNested": 0, "numParams": 0, "type": ty}]}})
    dump("level_complete_leq.ndjson", s.recs)


if __name__ == "__main__":
    level_complete_equiv()
    level_complete_leq()
