module

public import ConLeche.Verify.EnvPreds
public import ConLeche.Verify.Level

public section

/-!
# Copies of the pinned basis declarations (model-free)

A stored reserved-basis constant is a copy of its pin (`PinCopy`), links its rules'
constructors as the pin does (`PinLinked`), and the stored `Eq` sits at one level parameter
(`EqStored`).  These are facts about `ConstantInfo`s and `Env`s only; the model's half of
the basis invariant — what a pinned leaf's value is — is `BasisPinnedS`
(`Model/Env/LawsS.lean`), and, for the Term reading, `BasisPinnedTT`
(`Verify/Denote/Pinned.lean`).  Moved out of `Verify/Denote/Pinned.lean` (task NOTERM, L4).
-/

namespace ConLeche.Verify

/-- **A constant is a copy of a pin**: the pin at the constant's own
level-parameter names, distinct and as many as the pin's. -/
@[expose] def PinCopy (ci pin : ConstantInfo) : Prop :=
  ci = pin.atLps ci.toConstantVal.levelParams ∧
  ci.toConstantVal.levelParams.Nodup ∧
  ci.toConstantVal.levelParams.length = pin.toConstantVal.levelParams.length

/-- **The assignment a copy's leaf reads the pin's parameters at**: the
pin's `i`-th parameter at the copy's `i`-th name. -/
@[expose] def pinVal (pin ps : List Name) (ψ : Name → Nat) : Name → Nat :=
  Level.substFn ψ pin (ps.map Level.param)

/-- **A stored recursor copy links its rules' constructors as its pin
does**: what a `.plain` rule reads of the constructor's parameters, by
name (`recFireComparands`), is the pin's, at every instantiation. -/
@[expose] def PinLinked (env : Env) (n : Name) (ci : ConstantInfo) : Prop :=
  ∀ cv mI rP isK rules, ci = .recInfo cv mI rP isK rules →
    ∀ rl ∈ rules, RecRule.fire rl = .plain → ∀ cvj cnP cnF T,
      env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF T) →
      ∀ us : List Level, us.length = cv.levelParams.length →
        cvj.levelParams.map (fun p => Level.subst cv.levelParams us (.param p)) =
          (pinnedInfo (RecRule.ctor rl)).toConstantVal.levelParams.map
            (fun p => Level.subst (pinnedInfo n).toConstantVal.levelParams us (.param p))

/-- The link reads constructors only. -/
theorem PinLinked.mono {env env' : Env} {n : Name} {ci : ConstantInfo}
    (h : PinLinked env n ci)
    (hc : ∀ x cvj cnP cnF T, env'.find? x = some (.ctorInfo cvj cnP cnF T) →
      env.find? x = some (.ctorInfo cvj cnP cnF T)) :
    PinLinked env' n ci :=
  fun cv mI rP isK rules hci rl hrl hp cvj cnP cnF T hf us hus =>
    h cv mI rP isK rules hci rl hrl hp cvj cnP cnF T (hc _ _ _ _ _ hf) us hus

/-- The one level parameter the stored `Eq` is at. -/
@[expose] def eqLp (env : Env) : Name :=
  match env.find? eqName with
  | some ci => ci.toConstantVal.levelParams.headD default
  | none => default

/-- **`Eq` is stored**, at the one parameter `eqLp` names. -/
@[expose] def EqStored (env : Env) : Prop :=
  ∃ ci, env.find? eqName = some ci ∧ ci.toConstantVal.levelParams = [eqLp env]

/-- A copy of the `Eq` pin is an inductive's. -/
theorem eqCopy_not_rec {ci : ConstantInfo} (h : PinCopy ci (pinnedInfo eqName))
    (cv : ConstantVal) (mI rP : Nat) (isK : Bool) (rules : List RecRule) :
    ci ≠ .recInfo cv mI rP isK rules := by
  intro hc
  have h1 := h.1
  rw [hc] at h1
  simp only [show pinnedInfo eqName = eqI from rfl, eqI, ConstantInfo.atLps] at h1
  exact nomatch h1

/-- **A pin is a copy of itself.** -/
theorem PinCopy.self {n : Name} (hres : reservedBasisNames.contains n = true) :
    PinCopy (pinnedInfo n) (pinnedInfo n) := by
  have hmem : n ∈ reservedBasisNames := by simpa using hres
  simp only [reservedBasisNames, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> exact ⟨rfl, by decide, rfl⟩

end ConLeche.Verify
