module

public import ConLeche.Model.BasisCons
public import ConLeche.Semantics.BasisTypesEq

public section

/-!
# The `Eq` family's leaves and `EqLaw` (task NOTERM, L4)

`Model/EqTower.lean` on values.  The `Eq` block's three leaves are sets
(`SetModel/BasisTypesEq.lean`): `Eq.{u}` is `eqVal u`, `Eq.refl` the point, `Eq.rec.{w,u}`
`eqRecVal w u`.  A model whose `Eq` leaf is `eqVal` has `EqLaw` (`eqLawS_of_val`: three
`app_lamV`s and the application clauses off `eqValS_mem`), and `EqLaw` of a model storing a
pinned `Eq` gives the per-level `EqAt` the type evaluations read (`eqAt_of_eqLaw`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Name ConstantInfo eqName)

universe w

variable {V : Type w} [SetTheory V]

/-- `Eq`'s leaf, positional: `eqVal` at the one level value. -/
@[expose] noncomputable def eqLeaf (V : Type w) [SetTheory V] (vals : List Nat) : V :=
  eqVal V (vals.getD 0 0)

/-- `Eq.refl`'s leaf: the point (its body is the proof at every value). -/
@[expose] noncomputable def eqReflLeaf (V : Type w) [SetTheory V] (_vals : List Nat) : V := pt

/-- `Eq.rec`'s leaf, positional in `[u_1, u]`: the minor premise, returned. -/
@[expose] noncomputable def eqRecLeaf (V : Type w) [SetTheory V] (vals : List Nat) : V :=
  eqRecVal V (vals.getD 0 0) (vals.getD 1 0)

/-- **`EqLaw` from the leaf.** -/
theorem eqLawS_of_val {env : Env} {M : Name → List Nat → V}
    (h : ∀ u : Nat, M eqName [u] = eqVal V u) : EqLaw env M := by
  intro _ _ _ _ u A a b hA ha hb
  exact eqAt_of_val (h u) A a b hA ha hb

/-- **`EqAt` from `EqLaw`** at a stored `Eq` of one level parameter. -/
theorem eqAt_of_eqLaw {env : Env} {M : Name → List Nat → V} (h : EqLaw env M)
    {ci : ConstantInfo} {p : Name} (hf : env.find? eqName = some ci)
    (hp : ci.toConstantVal.levelParams = [p]) (u : Nat) : EqAt M u :=
  fun A a b hA ha hb => h ci p hf hp u A a b hA ha hb

/-- **`EqAt` at every level** in a model of an environment storing `Eq` (`basis_pinned` puts it at
one parameter). -/
theorem eqAt_of_laws {env : Env} {M : Name → List Nat → V} (hE : EqLaw env M)
    (hB : BasisPinned env M) (hs : (env.find? eqName).isSome = true) (u : Nat) : EqAt M u := by
  obtain ⟨ci, hf, hl⟩ := hB.eqStored hs
  exact eqAt_of_eqLaw hE hf hl u

end ConLeche.Model
