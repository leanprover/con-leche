module

public import ConLeche.Verify.EnvPreds
public import ConLeche.Verify.Level

public section

/-!
# Copies of the pinned basis declarations (model-free)

A stored reserved-basis constant is a copy of its pin (`PinCopy`), links its rules'
constructors as the pin does (`PinLinked`), and the stored `Eq` sits at one level parameter
(`EqStored`).  These are facts about `ConstantInfo`s and `Env`s only; the model's half of
the basis invariant — what a pinned leaf's value is — is `BasisPinned`
(`Model/Env/BasisPinned.lean`).  `Quot` and `Quot.sound` have two pinned forms
(`pinnedInfoAt`: the released one and the lifted one of lean4#15023); a stored quotient
constant is read in the stored `Quot`'s form (`QuotForm`).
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

/-- A basis constant other than `Quot` and `Quot.sound` has one form. -/
theorem pinnedInfoAt_of_ne {n : Name} (b : Bool) (hq : n ≠ quotName) (hs : n ≠ quotSoundName) :
    pinnedInfoAt b n = pinnedInfo n := by
  cases b
  · rfl
  · simp only [pinnedInfo, pinnedInfoAt, hq, hs, ite_false]

/-- Both forms of a basis constant have its level parameters. -/
theorem pinnedInfoAt_lps (b : Bool) (n : Name) :
    (pinnedInfoAt b n).toConstantVal.levelParams = (pinnedInfo n).toConstantVal.levelParams := by
  by_cases hq : n = quotName
  · subst hq; cases b <;> rfl
  by_cases hs : n = quotSoundName
  · subst hs; cases b <;> rfl
  rw [pinnedInfoAt_of_ne b hq hs]

/-- **Which form a copy of `Quot` or `Quot.sound` is in**: whether its universe is the lifted
`max 1 u` (lean4#15023), read where the two forms differ: `Quot`'s result sort, `Quot.sound`'s
`Eq` level.  A renaming of level parameters keeps the `max`. -/
@[expose] def pinFormOf : ConstantInfo → Bool
  | .indInfo cv _ =>
    match cv.type with
    | .forallE _ (.forallE _ (.sort (.max _ _))) => true
    | _ => false
  | .axiomInfo cv =>
    match cv.type with
    | .forallE _ (.forallE _ (.forallE _ (.forallE _ (.forallE _
        (.app (.app (.app (.const _ [.max _ _]) _) _) _))))) => true
    | _ => false
  | _ => false

/-- **A constant copies one form of its pin**: the two forms of `Quot` and of `Quot.sound` have no
common copy, and every other pin has one form. -/
theorem PinCopy.form_unique {c : ConstantInfo} {b b' : Bool} {n : Name}
    (h : PinCopy c (pinnedInfoAt b n)) (h' : PinCopy c (pinnedInfoAt b' n)) :
    pinnedInfoAt b n = pinnedInfoAt b' n := by
  have hl : c.toConstantVal.levelParams.length = 1 → ∃ q, c.toConstantVal.levelParams = [q] :=
    fun hl => match c.toConstantVal.levelParams, hl with | [q], _ => ⟨q, rfl⟩
  by_cases hq : n = quotName
  · subst hq
    obtain ⟨q, hq⟩ := hl (by rw [h.2.2]; cases b <;> rfl)
    have e := congrArg pinFormOf (h.1.symm.trans h'.1)
    rw [hq] at e
    cases b <;> cases b' <;> first
      | rfl
      | (change true = false at e; cases e)
      | (change false = true at e; cases e)
  by_cases hs : n = quotSoundName
  · subst hs
    obtain ⟨q, hq⟩ := hl (by rw [h.2.2]; cases b <;> rfl)
    have e := congrArg pinFormOf (h.1.symm.trans h'.1)
    rw [hq] at e
    cases b <;> cases b' <;> first
      | rfl
      | (change true = false at e; cases e)
      | (change false = true at e; cases e)
  rw [pinnedInfoAt_of_ne b hq hs, pinnedInfoAt_of_ne b' hq hs]

/-- **The quotient constants whose value reads the stored `Quot`'s form**: the type former, its
constructor and its two eliminators (`Quot.sound`'s value is the canonical proof). -/
@[expose] def quotFormNames : List Name := [quotName, quotMkName, quotLiftName, quotIndName]

/-- **A quotient constant is read in the stored `Quot`'s form**: at one of `quotFormNames`,
`Quot` is stored, as a copy of its pin in the form `lifted`. -/
@[expose] def QuotForm (env : Env) (n : Name) (lifted : Bool) : Prop :=
  quotFormNames.contains n = true →
    ∃ ciQ, env.find? quotName = some ciQ ∧ PinCopy ciQ (pinnedInfoAt lifted quotName)

/-- Away from `quotFormNames`, the form clause is vacuous. -/
theorem QuotForm.of_not_mem {env : Env} {n : Name} {lifted : Bool}
    (h : quotFormNames.contains n = false) : QuotForm env n lifted :=
  fun h' => absurd (h.symm.trans h') (by decide)

end ConLeche.Verify
