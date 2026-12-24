#!/usr/bin/env python3
"""scripts/mk_cert_axiom_fixtures.py: declared axioms beside a certified operation (task #683).

Writes tests/e2e/cert_*.ndjson from tests/e2e/nat_divmod_ok.ndjson (Lean's `Init` up to `Nat.div`,
`Nat.mod` and a computation with each):

* cert_axiom: `Nat.le_of_ble_eq_true`, which the certificates of `Nat.div` use, proved by an axiom
  `cert` of its statement;
* cert_axiom_lemma: the lemma itself an axiom;
* cert_axiom_unrelated: an axiom `cert : Nat` after everything, and a definition by it;
* cert_axiom_sorry: `sorryAx`, declared and unused.

Run from the repository root.
"""
import json

LINES = [json.loads(l) for l in open("tests/e2e/nat_divmod_ok.ndjson")]
LEMMA = "Nat.le_of_ble_eq_true"
B = "default"

names, exprs = {0: ""}, {}
for r in LINES:
    if "in" in r and "str" in r:
        names[r["in"]] = (names[r["str"]["pre"]] + "." + r["str"]["str"]).strip(".")
    elif "in" in r:
        names[r["in"]] = f"{names[r['num']['pre']]}.{r['num']['i']}"
    elif "ie" in r:
        exprs[json.dumps({k: v for k, v in r.items() if k != "ie"}, sort_keys=True)] = r["ie"]
NAME = {v: k for k, v in names.items()}
N, E = max(names) + 1, max(exprs.values()) + 1
AT = next(i for i, r in enumerate(LINES) if "thm" in r and names[r["thm"]["name"]] == LEMMA)
THM = LINES[AT]["thm"]


def axiom(name, ty, levels=()):
    return {"axiom": {"isUnsafe": False, "levelParams": list(levels), "name": name, "type": ty}}


def write(name, rows):
    with open(f"tests/e2e/{name}.ndjson", "w") as f:
        for r in rows:
            f.write(json.dumps(r, separators=(",", ":")) + "\n")


CERT = {"in": N, "str": {"pre": 0, "str": "cert"}}
NAT = exprs[json.dumps({"const": {"name": NAME["Nat"], "us": []}}, sort_keys=True)]
write("cert_axiom", LINES[:AT] + [
    CERT, axiom(N, THM["type"]), {"const": {"name": N, "us": []}, "ie": E},
    {"thm": {**THM, "value": E}}] + LINES[AT + 1:])
write("cert_axiom_lemma", LINES[:AT] + [axiom(THM["name"], THM["type"])] + LINES[AT + 1:])
UNRELATED = LINES + [CERT, axiom(N, NAT)]
write("cert_axiom_unrelated", UNRELATED + [
    {"in": N + 1, "str": {"pre": N, "str": "use"}}, {"const": {"name": N, "us": []}, "ie": E},
    {"def": {"all": [N + 1], "hints": "abbrev", "levelParams": [], "name": N + 1,
             "safety": "safe", "type": NAT, "value": E}}])
SORRY = max(r["il"] for r in LINES if "il" in r) + 1
write("cert_axiom_sorry", LINES + [
    CERT, {"in": N + 1, "str": {"pre": 0, "str": "sorryAx"}},
    {"il": SORRY, "param": N}, {"ie": E, "sort": SORRY},
    {"ie": E + 1, "const": {"name": NAME["Bool"], "us": []}}, {"bvar": 1, "ie": E + 2},
    {"forallE": {"binderInfo": B, "body": E + 2, "name": 0, "type": E + 1}, "ie": E + 3},
    {"forallE": {"binderInfo": B, "body": E + 3, "name": 0, "type": E}, "ie": E + 4},
    axiom(N + 1, E + 4, [N])])
