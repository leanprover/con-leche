/- The type annotation `autoParam`, over a `Lean.Syntax` whose constant `Lean.Syntax.missing` is a
definition, not a constructor (task #683).  The official kernel drops the annotation from the field
of `T.c` in `T.rec`'s minor premise, and con-leche takes the two types for the same: the annotation
is the identity on its type argument, whatever the type of its second argument is.
`ann_no_missing.ndjson` is this export without the definition of `Lean.Syntax.missing`. -/

--#export T.rec Lean.Syntax.missing

prelude

set_option genCtorIdx false

inductive N
  | z

inductive Lean.Syntax
  | mk

def Lean.Syntax.missing : Lean.Syntax := Lean.Syntax.mk

@[reducible] def autoParam.{u} (α : Sort u) (_ : Lean.Syntax) : Sort u := α

inductive T
  | c (n : autoParam N Lean.Syntax.mk)
