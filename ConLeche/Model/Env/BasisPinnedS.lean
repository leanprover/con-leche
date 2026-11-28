module

public import ConLeche.Verify.PinCopy
public import ConLeche.SetModel.Value

public section

/-!
# The pinned basis constants' values (task NOTERM, L4; RECIPE deviation 3)

`BasisPinnedTT` (`Verify/Denote/Pinned.lean`) says a stored reserved-basis constant is a copy of
its pin, links its constructors as the pin does, and has a pinned `Term` leaf.  On values the
first two halves are unchanged (`PinCopy`, `PinLinked`: model-free, `Verify/PinCopy.lean`); the
third is a SET: `pinnedValS n vals`, positional in the constant's level values, so a copy at
other level-parameter names reads its pin's value at the same positions.

`Eq`, `Eq.refl` and `Eq.rec` have no entry (as in `pinnedStructT`): their values are the `Eq`
block's own towers, and what a consumer reads of them is `EqLawS`.
-/

namespace ConLeche.Model
open SetTheory ConLeche.SetModel
open ConLeche (Env Name ConstantInfo natName natZeroName natSuccName emptyName falseName
  quotName quotMkName quotLiftName quotIndName quotSoundName eqName reservedBasisNames
  pinnedInfo)
open ConLeche.Verify (PinCopy PinLinked EqStored)

universe w

variable {V : Type w} [SetTheory V]

/-- **A reserved basis constant's value at its level values** (`pinnedStructT`'s value
transpose; `none` for the `Eq` family). -/
@[expose] noncomputable def pinnedValS (n : Name) (vals : List Nat) : Option V :=
  let u := vals.getD 0 0
  let v := vals.getD 1 0
  if n = natName then some omega
  else if n = natZeroName then some natzero
  else if n = natSuccName then some (natSuccV V)
  else if n = natName.str "rec" then some (natRecV V u)
  else if n = emptyName then some empty
  else if n = emptyName.str "rec" then some (emptyRecV V u)
  else if n = falseName then some empty
  else if n = falseName.str "rec" then some (emptyRecV V u)
  else if n = quotName then some (quotV V u)
  else if n = quotMkName then some (quotMkV V u)
  else if n = quotLiftName then some (quotLiftV V u v)
  else if n = quotIndName then some pt
  -- a proof: the canonical one
  else if n = quotSoundName then some pt
  else none

/-- **The pinned basis invariant on values**: every stored reserved-basis constant is a copy of
its pin, links its constructors as the pin does, and, where the table has an entry, is valued
by it at every level values of its arity. -/
@[expose] def BasisPinnedS (env : Env) (M : Name → List Nat → V) : Prop :=
  ∀ (n : Name) (ci : ConstantInfo), env.find? n = some ci →
    reservedBasisNames.contains n = true →
    PinCopy ci (pinnedInfo n) ∧ PinLinked env n ci ∧
    ∀ (vals : List Nat) (x : V), vals.length = ci.toConstantVal.levelParams.length →
      pinnedValS n vals = some x → M n vals = x

theorem BasisPinnedS.empty (M : Name → List Nat → V) : BasisPinnedS Env.empty M := by
  intro n ci h
  simp [Env.find?, Env.empty] at h

/-- A stored `Nat`, `Nat.zero`, `Nat.succ` is a copy of its pin, so of its pin's kind. -/
theorem BasisPinnedS.natKinds {env : Env} {M : Name → List Nat → V} (h : BasisPinnedS env M) :
    ConLeche.NatKinds env := by
  refine ⟨fun c hf => ?_, fun c hf => ?_, fun c hf => ?_⟩
  · rw [(h _ c hf (by decide)).1.1]; exact ⟨_, _, rfl⟩
  · rw [(h _ c hf (by decide)).1.1]; exact ⟨_, _, _, _, rfl⟩
  · rw [(h _ c hf (by decide)).1.1]; exact ⟨_, _, _, _, rfl⟩

/-- A reserved `Eq` is a copy of the pin, at one parameter. -/
theorem BasisPinnedS.eqStored {env : Env} {M : Name → List Nat → V} (h : BasisPinnedS env M)
    (hs : (env.find? eqName).isSome = true) : EqStored env := by
  obtain ⟨ci, hf⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨-, -, hl⟩ := (h eqName ci hf (by decide)).1
  refine ⟨ci, hf, ?_⟩
  have hl' : ci.toConstantVal.levelParams.length = 1 := hl
  simp only [ConLeche.Verify.eqLp, hf]
  match hq : ci.toConstantVal.levelParams, hl' with
  | [p], _ => rfl

/-- **A stored reserved leaf's value** (the read a consumer makes). -/
theorem BasisPinnedS.val {env : Env} {M : Name → List Nat → V} (h : BasisPinnedS env M)
    {n : Name} {ci : ConstantInfo} (hf : env.find? n = some ci)
    (hres : reservedBasisNames.contains n = true) {vals : List Nat} {x : V}
    (hl : vals.length = ci.toConstantVal.levelParams.length) (hp : pinnedValS n vals = some x) :
    M n vals = x :=
  (h n ci hf hres).2.2 vals x hl hp

end ConLeche.Model
