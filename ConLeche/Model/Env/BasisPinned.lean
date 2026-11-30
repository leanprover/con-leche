module

public import ConLeche.Verify.PinCopy
public import ConLeche.SetModel.Value

public section

/-!
# The pinned basis constants' values (task NOTERM, L4; RECIPE deviation 3)

A stored reserved-basis constant is a copy of its pin and links its constructors as the pin
does (`PinCopy`, `PinLinked`: model-free, `Verify/PinCopy.lean`), and where the table has an
entry it is valued by it: `pinnedValAt b n vals`, a SET positional in the constant's level
values, so a copy at other level-parameter names reads its pin's value at the same positions.
`Quot` and `Quot.sound` have two pinned forms (`b`: the released one, or the lifted one of
lean4#15023); `Quot`, `Quot.mk` and `Quot.lift` build the quotient at the stored `Quot`'s
construction level (`qcl b`), which `QuotForm` ties to that form.

`Eq`, `Eq.refl` and `Eq.rec` have no entry: their values are the `Eq` block's own towers, and
what a consumer reads of them is `EqLaw`.
-/

namespace ConLeche.Model
open SetTheory ConLeche.SetModel
open ConLeche (Env Name ConstantInfo natName natZeroName natSuccName emptyName falseName
  quotName quotMkName quotLiftName quotIndName quotSoundName eqName reservedBasisNames
  pinnedInfo)
open ConLeche.Verify (PinCopy PinLinked EqStored QuotForm quotFormNames pinnedInfoAt_of_ne
  pinnedInfoAt_lps)
open ConLeche (pinnedInfoAt)

universe w

variable {V : Type w} [SetTheory V]

/-- **A reserved basis constant's value at its level values**, in the quotient form `lifted`
(`pinnedStructT`'s value transpose; `none` for the `Eq` family).  The form changes the level
the quotient is built at (`qcl`), so it reaches `Quot`, `Quot.mk` and `Quot.lift` only. -/
@[expose] noncomputable def pinnedValAt (lifted : Bool) (n : Name) (vals : List Nat) : Option V :=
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
  else if n = quotName then some (quotV V u (qcl lifted u))
  else if n = quotMkName then some (quotMkV V u (qcl lifted u))
  else if n = quotLiftName then some (quotLiftV V u v (qcl lifted u))
  else if n = quotIndName then some pt
  -- a proof: the canonical one
  else if n = quotSoundName then some pt
  else none

/-- The values in the released kernel's quotient form. -/
@[expose] noncomputable def pinnedVal (n : Name) (vals : List Nat) : Option V :=
  pinnedValAt false n vals

/-- Away from `quotFormNames`, a pinned value does not read the form. -/
theorem pinnedValAt_of_not_mem {n : Name} (b : Bool) (vals : List Nat)
    (h : quotFormNames.contains n = false) :
    (pinnedValAt b n vals : Option V) = pinnedVal n vals := by
  have h1 : n ≠ quotName := by rintro rfl; exact absurd h (by decide)
  have h2 : n ≠ quotMkName := by rintro rfl; exact absurd h (by decide)
  have h3 : n ≠ quotLiftName := by rintro rfl; exact absurd h (by decide)
  cases b
  · rfl
  · simp only [pinnedVal, pinnedValAt, h1, h2, h3, ite_false]

/-- **The pinned basis invariant on values**: every stored reserved-basis constant is a copy of
its pin in one form (`Quot` and `Quot.sound` have two), the quotient package's type former,
constructor and eliminators are read in the stored `Quot`'s form (`QuotForm`), it links its
constructors as the pin does, and, where the table has an entry, it is valued by it at every
level values of its arity. -/
@[expose] def BasisPinned (env : Env) (M : Name → List Nat → V) : Prop :=
  ∀ (n : Name) (ci : ConstantInfo), env.find? n = some ci →
    reservedBasisNames.contains n = true →
    ∃ b, PinCopy ci (pinnedInfoAt b n) ∧ QuotForm env n b ∧ PinLinked env n ci ∧
    ∀ (vals : List Nat) (x : V), vals.length = ci.toConstantVal.levelParams.length →
      pinnedValAt b n vals = some x → M n vals = x

theorem BasisPinned.empty (M : Name → List Nat → V) : BasisPinned Env.empty M := by
  intro n ci h
  simp [Env.find?, Env.empty] at h

/-- **A stored basis constant other than `Quot` and `Quot.sound` is a copy of its one pin.** -/
theorem BasisPinned.copy {env : Env} {M : Name → List Nat → V} (h : BasisPinned env M)
    {n : Name} {ci : ConstantInfo} (hf : env.find? n = some ci)
    (hres : reservedBasisNames.contains n = true) (hq : n ≠ quotName)
    (hs : n ≠ quotSoundName) : PinCopy ci (pinnedInfo n) := by
  obtain ⟨b, hc, -⟩ := h n ci hf hres
  rwa [pinnedInfoAt_of_ne b hq hs] at hc

/-- A stored basis constant has its pin's level-parameter count. -/
theorem BasisPinned.lps_length {env : Env} {M : Name → List Nat → V} (h : BasisPinned env M)
    {n : Name} {ci : ConstantInfo} (hf : env.find? n = some ci)
    (hres : reservedBasisNames.contains n = true) :
    ci.toConstantVal.levelParams.length = (pinnedInfo n).toConstantVal.levelParams.length := by
  obtain ⟨b, ⟨-, -, hl⟩, -⟩ := h n ci hf hres
  rw [hl, pinnedInfoAt_lps]

/-- A stored `Nat`, `Nat.zero`, `Nat.succ` is a copy of its pin, so of its pin's kind. -/
theorem BasisPinned.natKinds {env : Env} {M : Name → List Nat → V} (h : BasisPinned env M) :
    ConLeche.NatKinds env := by
  refine ⟨fun c hf => ?_, fun c hf => ?_, fun c hf => ?_⟩
  · rw [(h.copy hf (by decide) (by decide) (by decide)).1]; exact ⟨_, _, rfl⟩
  · rw [(h.copy hf (by decide) (by decide) (by decide)).1]; exact ⟨_, _, _, _, rfl⟩
  · rw [(h.copy hf (by decide) (by decide) (by decide)).1]; exact ⟨_, _, _, _, rfl⟩

/-- A reserved `Eq` is a copy of the pin, at one parameter. -/
theorem BasisPinned.eqStored {env : Env} {M : Name → List Nat → V} (h : BasisPinned env M)
    (hs : (env.find? eqName).isSome = true) : EqStored env := by
  obtain ⟨ci, hf⟩ := Option.isSome_iff_exists.mp hs
  have hl := h.lps_length hf (by decide)
  refine ⟨ci, hf, ?_⟩
  have hl' : ci.toConstantVal.levelParams.length = 1 := hl
  simp only [ConLeche.Verify.eqLp, hf]
  match hq : ci.toConstantVal.levelParams, hl' with
  | [p], _ => rfl

/-- **A stored reserved leaf's value** away from the quotient's form-read constants (the read a
consumer makes). -/
theorem BasisPinned.val {env : Env} {M : Name → List Nat → V} (h : BasisPinned env M)
    {n : Name} {ci : ConstantInfo} (hf : env.find? n = some ci)
    (hres : reservedBasisNames.contains n = true) {vals : List Nat} {x : V}
    (hl : vals.length = ci.toConstantVal.levelParams.length) (hp : pinnedVal n vals = some x)
    (hnq : quotFormNames.contains n = false := by decide) :
    M n vals = x := by
  obtain ⟨b, -, -, -, hv⟩ := h n ci hf hres
  exact hv vals x hl (by rw [pinnedValAt_of_not_mem b vals hnq]; exact hp)

end ConLeche.Model
