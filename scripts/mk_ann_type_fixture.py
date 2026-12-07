#!/usr/bin/env python3
"""The annotation-type pin (task #646): `annIdent` consumes an annotation
only where its definition is stored at the type the prelude gives it,
`(α : Sort u) → α → Sort u` for `optParam`.

  stored_rec_optparam_type_redex   `stored_rec_outparam` with
      `optParam`'s stored type's codomain written as the β-redex
      `(fun T : Sort (u+1) => T) (Sort u)`: definitionally the prelude's
      type, so the definition is accepted, but `annIdent` no longer
      consumes `optParam`, the `WithOpt` recursor's rule does not read,
      and the block is rejected: 1.  Official consumes the annotation by
      name: 0.  (A deliberate departure, crafted preludes only: no
      prelude Lean writes stores another type.)

Usage: scripts/mk_ann_type_fixture.py   (reads and writes under tests/e2e/)
"""
import os

HERE = os.path.dirname(os.path.abspath(__file__))
_src = open(os.path.join(HERE, "mk_rec_corner.py")).read()
exec(_src[:_src.index("\n# --- corner_rec_extra_binder")])

t = Twin("stored_rec_outparam")
opt = t.names["optParam"]
di, d = next((i, r) for i, r in enumerate(t.recs)
             if "def" in r and r["def"]["name"] == opt)
ty = t.E[d["def"]["type"]]["forallE"]              # `(α : Sort u) → …`
inner = t.E[ty["body"]]["forallE"]                 # `(default : α) → Sort u`
sort_u = inner["body"]
lvl_u = t.E[sort_u]["sort"]
il = max(r["il"] for r in t.recs if "il" in r) + 1
t.ins.append({"il": il, "succ": lvl_u})
sort_u1 = t.ex({"sort": il})
idf = t.ex({"lam": {"binderInfo": "default", "name": t.name("T"), "type": sort_u1,
                    "body": t.ex({"bvar": 0})}})
redex = t.ex({"app": {"fn": idf, "arg": sort_u}})
body = t.ex({"forallE": dict(inner, body=redex)})
d["def"]["type"] = t.ex({"forallE": dict(ty, body=body)})
dump("stored_rec_optparam_type_redex.ndjson", t.recs[:di] + t.ins + t.recs[di:])
