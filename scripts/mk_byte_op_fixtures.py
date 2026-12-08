#!/usr/bin/env python3
"""Build the certified byte array operations' decline and reject fixtures (task #656) from
`tests/e2e/byte_lits.ndjson` (lean4#16917's exporter, `tests/e2e/src-bytelits/`):

* `byte_size_nonstandard.ndjson`: `ByteArray.size`'s value replaced by `fun _ => Nat.zero`;
  its install's recurrence check must positively decline (exit 2), never accept: the fast
  path would compute sizes the stored definition does not.
* `byte_get_nonstandard.ndjson`: `ByteArray.getAsNat!`'s value replaced by
  `fun _ _ => Nat.zero` (its head-byte recurrences fail at every byte but `0`; exit 2).
* `byte_get_wrong.ndjson`: `bl_big_get`'s stated byte perturbed by one; the certified
  computation rejects it (exit 1).
* `byte_get_before_ofnat.ndjson`: `UInt8.ofNat`'s declaration moved after
  `ByteArray.getAsNat!`'s; neither install reads the other (task #661): accepted, as official.
* `uint8_ofnat_nonstandard.ndjson` (task #661): `UInt8.ofNat`'s argument replaced by
  `Nat.zero` in its value (`fun n => UInt8.ofBitVec (BitVec.ofNat 8 Nat.zero)`); its install's
  recurrence check (`(UInt8.ofNat i).toBitVec.toFin.val ≡ Nat.mod i 256`) declines (exit 2).
* `byte_table_other.ndjson` (task #660): `ByteArray`'s constructor renamed `ByteArray.mk2`,
  and `ByteArray.mk` a definition of it (the pinned type): `ByteArray` is not the structure a
  byte array literal is a value of (`byteTableOk`), so the first literal is declined (exit 2;
  official accepts the stream).

Usage: mk_byte_op_fixtures.py <byte_lits.ndjson> <out dir>
"""
import json
import os
import sys


def dump(o: dict) -> str:
    return json.dumps(o, separators=(",", ":"), ensure_ascii=False)


def main() -> None:
    src, outdir = sys.argv[1:3]
    lines = open(src, encoding="utf-8").read().splitlines()
    recs = [json.loads(l) for l in lines]
    names: dict[int, str] = {0: ""}
    for o in recs:
        if "in" in o:
            part = o.get("str") or o.get("num")
            pre = names[part["pre"]]
            last = part["str"] if "str" in o else str(part["i"])
            names[o["in"]] = (pre + "." if pre else "") + last
    idx = {v: k for k, v in names.items()}
    max_ie = max(o["ie"] for o in recs if "ie" in o)
    exprs = {o["ie"]: o for o in recs if "ie" in o}

    def const_ie(n: str) -> int:
        for k, o in exprs.items():
            if "const" in o and o["const"]["name"] == idx[n] and o["const"]["us"] == []:
                return k
        raise SystemExit(f"no level-free constant {n}")

    def decl_line(kind: str, n: str) -> int:
        for i, o in enumerate(recs):
            if kind in o and o[kind]["name"] == idx[n]:
                return i
        raise SystemExit(f"no {kind} {n}")

    def write(name: str, out: list[str]) -> None:
        with open(os.path.join(outdir, name), "w", encoding="utf-8") as f:
            f.write("\n".join(out) + "\n")

    def replace_value(op: str, arity: int, fname: str) -> None:
        nonlocal max_ie
        i = decl_line("def", op)
        e_ba, e_nat, e_zero = const_ie("ByteArray"), const_ie("Nat"), const_ie("Nat.zero")
        pre = []
        body = e_zero
        doms = [e_ba] + [e_nat] * (arity - 1)
        for dom in reversed(doms):
            max_ie += 1
            pre.append(dump({"ie": max_ie, "lam": {"binderInfo": "default", "body": body,
                                                     "name": idx[""], "type": dom}}))
            body = max_ie
        rec = dict(recs[i])
        rec["def"] = dict(rec["def"], value=body)
        write(fname, lines[:i] + pre + [dump(rec)] + lines[i + 1:])

    base_ie = max_ie
    replace_value("ByteArray.size", 1, "byte_size_nonstandard.ndjson")
    max_ie = base_ie
    replace_value("ByteArray.getAsNat!", 2, "byte_get_nonstandard.ndjson")

    # the stated byte of `bl_big_get` (the numeral under the right-hand side's `OfNat.ofNat`),
    # plus one: every node on the path to it rebuilt
    max_ie = base_ie
    i = decl_line("thm", "bl_big_get")
    pre: list[str] = []

    def bump(e: int) -> int | None:
        nonlocal max_ie
        o = exprs[e]
        if "natVal" in o:
            max_ie += 1
            pre.append(dump({"ie": max_ie, "natVal": str(int(o["natVal"]) + 1)}))
            return max_ie
        if "app" in o:
            for side in ("arg", "fn"):
                r = bump(o["app"][side])
                if r is not None:
                    max_ie += 1
                    pre.append(dump({"ie": max_ie, "app": dict(o["app"], **{side: r})}))
                    return max_ie
        return None

    ty = exprs[recs[i]["thm"]["type"]]
    new_rhs = bump(ty["app"]["arg"])
    assert new_rhs is not None
    max_ie += 1
    pre.append(dump({"ie": max_ie, "app": {"fn": ty["app"]["fn"], "arg": new_rhs}}))
    rec = dict(recs[i])
    rec["thm"] = dict(rec["thm"], type=max_ie)
    write("byte_get_wrong.ndjson", lines[:i] + pre + [dump(rec)] + lines[i + 1:])

    # `UInt8.ofNat`'s argument replaced by `Nat.zero` in its value (no binder below its own)
    max_ie = base_ie
    i = decl_line("def", "UInt8.ofNat")
    e_zero = const_ie("Nat.zero")
    pre = []

    def zero_arg(e: int) -> int:
        nonlocal max_ie
        o = exprs[e]
        if o.get("bvar") == 0:
            return e_zero
        if "app" in o:
            fn, arg = zero_arg(o["app"]["fn"]), zero_arg(o["app"]["arg"])
            if (fn, arg) == (o["app"]["fn"], o["app"]["arg"]):
                return e
            max_ie += 1
            pre.append(dump({"ie": max_ie, "app": {"fn": fn, "arg": arg}}))
            return max_ie
        assert not any(k in o for k in ("lam", "forallE", "letE", "proj")), o
        return e

    lam = exprs[recs[i]["def"]["value"]]["lam"]
    body = zero_arg(lam["body"])
    assert body != lam["body"]
    max_ie += 1
    pre.append(dump({"ie": max_ie, "lam": dict(lam, body=body)}))
    rec = dict(recs[i])
    rec["def"] = dict(rec["def"], value=max_ie)
    write("uint8_ofnat_nonstandard.ndjson", lines[:i] + pre + [dump(rec)] + lines[i + 1:])

    # `UInt8.ofNat` after `ByteArray.getAsNat!`
    j = decl_line("def", "UInt8.ofNat")
    g = decl_line("def", "ByteArray.getAsNat!")
    assert j < g
    out = lines[:j] + lines[j + 1:g + 1] + [lines[j]] + lines[g + 1:]
    write("byte_get_before_ofnat.ndjson", out)

    # `ByteArray`'s constructor renamed `ByteArray.mk2`; `ByteArray.mk` a definition of it,
    # stored right after the block
    mk = idx["ByteArray.mk"]
    e_mk2 = const_ie("ByteArray.mk")
    b = next(i for i, o in enumerate(recs)
             if "inductive" in o and any(t["name"] == idx["ByteArray"]
                                         for t in o["inductive"]["types"]))
    ctor = next(c for c in recs[b]["inductive"]["ctors"] if c["name"] == mk)
    new_name = max(names) + 1
    out = []
    for k, line in enumerate(lines):
        o = recs[k]
        if o.get("in") == mk:
            line = dump({"in": mk, "str": dict(o["str"], str="mk2")})
        out.append(line)
        if k == b:
            out.append(dump({"in": new_name, "str": {"pre": idx["ByteArray"], "str": "mk"}}))
            out.append(dump({"def": {"all": [new_name], "hints": {"regular": 1},
                                     "levelParams": [], "name": new_name, "safety": "safe",
                                     "type": ctor["type"], "value": e_mk2}}))
    write("byte_table_other.ndjson", out)


if __name__ == "__main__":
    main()
