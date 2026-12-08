#!/usr/bin/env python3
"""Build the old string-literal rule's decline fixtures (task #662) from
`tests/e2e/oflist_lits.ndjson` (v4.36.0's exporter, `tests/e2e/src-oflist/`):

* `oflist_nonstandard.ndjson`: `String.ofList`'s value `v` replaced by
  `fun data => v (List.nil.{0} Char)` (well typed, every list's bytes the empty string's); its
  install's certificates fail and it is declined (exit 2), never accepted: the rule would give a
  literal a meaning the stored definition does not.
* `charofnat_nonstandard.ndjson`: `Char.ofNat`'s value `v` replaced by `fun n => v Nat.zero`;
  declined at its install (exit 2).

Usage: mk_oflist_fixtures.py <oflist_lits.ndjson> <out dir>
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
            comp = str(part["str"] if "str" in o else part["i"])
            names[o["in"]] = f"{pre}.{comp}" if pre else comp
    nid = {v: k for k, v in names.items()}
    top = max(o["ie"] for o in recs if "ie" in o)
    lvl0 = 0  # the level `zero` is index 0 in lean4export

    def build(target: str, arg: list[dict]) -> list[str]:
        """`fun x => v arg` for the definition `target` (`arg` the new exprs, the last the argument)."""
        out = []
        for o in recs:
            d = o.get("def")
            if d is not None and names[d["name"]] == target:
                v = d["value"]
                lam = next(r["lam"] for r in recs if r.get("ie") == v)
                exprs = list(arg)
                a = exprs[-1]["ie"]
                body = {"ie": a + 1, "app": {"fn": v, "arg": a}}
                new = {"ie": a + 2, "lam": {**lam, "body": body["ie"]}}
                for e in exprs + [body, new]:
                    out.append(dump(e))
                out.append(dump({"def": {**d, "value": new["ie"]}}))
            else:
                out.append(dump(o))
        return out

    nil = [{"ie": top + 1, "const": {"name": nid["List.nil"], "us": [lvl0]}},
           {"ie": top + 2, "const": {"name": nid["Char"], "us": []}},
           {"ie": top + 3, "app": {"fn": top + 1, "arg": top + 2}}]
    zero = [{"ie": top + 1, "const": {"name": nid["Nat.zero"], "us": []}}]
    for name, target, arg in (("oflist_nonstandard", "String.ofList", nil),
                              ("charofnat_nonstandard", "Char.ofNat", zero)):
        with open(os.path.join(outdir, name + ".ndjson"), "w", encoding="utf-8") as f:
            f.write("\n".join(build(target, arg)) + "\n")


if __name__ == "__main__":
    main()
