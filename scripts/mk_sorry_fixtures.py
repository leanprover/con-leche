#!/usr/bin/env python3
"""scripts/mk_sorry_fixtures.py: where `sorryAx` is declared (task #683).

Writes tests/e2e/sorry_{value,type}_{undeclared,declared,late}.ndjson: a theorem that uses
`sorryAx` in its value (`t : forall (p : Prop), p -> p := sorryAx.{0} ...`) or in its type
(`t : sorryAx.{1} Prop -> sorryAx.{1} Prop := fun h => h`), with `sorryAx`'s record missing, before
the theorem, or after it; and tests/e2e/sorry_value_s.ndjson, a proof of the first statement, the
solution for `--compare`.  Run from the repository root.
"""
import json

META = {"meta": {"exporter": {"name": "lean4export", "version": "3.1.0"},
                 "format": {"version": "3.1.0"},
                 "lean": {"githash": "f72c35b3f637c8c6571d353742168ab66cc22c00",
                          "version": "4.29.1"}}}
B = "default"
TERMS = [
    {"in": 1, "str": {"pre": 0, "str": "sorryAx"}},
    {"in": 2, "str": {"pre": 0, "str": "t"}},
    {"in": 3, "str": {"pre": 0, "str": "p"}},
    {"in": 4, "str": {"pre": 0, "str": "h"}},
    {"in": 5, "str": {"pre": 0, "str": "u"}},
    {"il": 1, "succ": 0},
    {"il": 2, "param": 5},
    {"ie": 0, "sort": 0},
    {"ie": 1, "sort": 2},
    {"bvar": 0, "ie": 2},
    {"forallE": {"binderInfo": B, "body": 2, "name": 3, "type": 1}, "ie": 3},
    # forall (p : Prop), p -> p, and its proof
    {"bvar": 1, "ie": 4},
    {"forallE": {"binderInfo": B, "body": 4, "name": 4, "type": 2}, "ie": 5},
    {"forallE": {"binderInfo": B, "body": 5, "name": 3, "type": 0}, "ie": 6},
    {"ie": 7, "lam": {"binderInfo": B, "body": 2, "name": 4, "type": 2}},
    {"ie": 8, "lam": {"binderInfo": B, "body": 7, "name": 3, "type": 0}},
]
VALUE = [{"const": {"name": 1, "us": [0]}, "ie": 9}, {"app": {"arg": 6, "fn": 9}, "ie": 10}]
TYPE = [{"const": {"name": 1, "us": [1]}, "ie": 9}, {"app": {"arg": 0, "fn": 9}, "ie": 10},
        {"forallE": {"binderInfo": B, "body": 10, "name": 4, "type": 10}, "ie": 11},
        {"ie": 12, "lam": {"binderInfo": B, "body": 2, "name": 4, "type": 10}}]
AXIOM = [{"axiom": {"isUnsafe": False, "levelParams": [5], "name": 1, "type": 3}}]


def thm(ty, val):
    return [{"thm": {"all": [2], "levelParams": [], "name": 2, "type": ty, "value": val}}]


def write(name, rows):
    with open(f"tests/e2e/{name}.ndjson", "w") as f:
        for r in [META] + rows:
            f.write(json.dumps(r, separators=(",", ":")) + "\n")


for what, terms, t in [("value", VALUE, thm(6, 10)), ("type", TYPE, thm(11, 12))]:
    write(f"sorry_{what}_undeclared", TERMS + terms + t)
    write(f"sorry_{what}_declared", TERMS + AXIOM + terms + t)
    write(f"sorry_{what}_late", TERMS + terms + t + AXIOM)
write("sorry_value_s", TERMS + thm(6, 8))
