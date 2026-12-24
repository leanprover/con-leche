/- The type annotation `autoParam`, over a `Lean.Syntax` whose constant `Lean.Syntax.missing` is a
definition, not a constructor (task #683).  The official kernel drops the annotation from the field
of `T.c` in `T.rec`'s minor premise.  con-leche takes the two types for the same only where the
annotation is the identity on its type argument over a type it sees to be inhabited, which it reads
off the constructor `Lean.Syntax.missing`: a definition there is a constant no record of `T`
mentions, so the verdict on `T` does not depend on it.  Official accepts; con-leche rejects (1). -/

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
