module

public import ConLeche.Model.RulesS.Kit
import ConLeche.Verify.PropWhen

public section

/-!
# The walk to a family's sort, and the ι case split's verdict, over `eval` (task NOTERM)

`Model/Rules/FormerSound.lean` on values, with the stored case split (`iotaNoCert_sem`, from
the old `Model/Rules/Sound.lean`).  The walk establishes a tower over its sort's universe at
every valuation, up to the point (`FormerSortSem`): what a family's never being `Prop` means to
the laws (`FamNZS`).
-/

namespace ConLeche.Model.RulesS
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal ρ₀ σ₀ push)
open ConLeche.Rules

universe w

variable {V : Type w} [SetTheory V] {M : Name → List Nat → V} {φ : Name → Nat}

/-- The walk's end: a sort, by a reduction. -/
theorem FormerSort.sort_sound {d : Nat} {e : Expr} {s : Level}
    (hr : RedSem M φ d e (.sort s)) : FormerSortSem M φ d 0 e s := by
  intro hf σ hσ hw
  by_cases hpt : eval M φ σ ρ₀ e = pt
  · exact .inl hpt
  obtain ⟨-, -, hall⟩ := hr hf
  exact .inr ((hall σ hσ hw hpt).2.trans (eval_sort ..))

/-- The walk's step: a binder, by a reduction, and the walk at every value of it. -/
theorem FormerSort.pi_sound {d n : Nat} {e dom b : Expr} {s : Level}
    (hr : RedSem M φ d e (.forallE dom b))
    (hrec : FormerSortSem M φ (d + 1) n (b.instantiate1 (.fvar d dom)) s) :
    FormerSortSem M φ d (n + 1) e s := by
  intro hf σ hσ hw
  by_cases hpt : eval M φ σ ρ₀ e = pt
  · exact .inl hpt
  obtain ⟨hf', hsub, hall⟩ := hr hf
  obtain ⟨hw', heq⟩ := hall σ hσ hw hpt
  obtain ⟨hfty, hwb, hbb, hLb, hsty, hsb⟩ := Frame.binder (Or.inr rfl) hf'
  have hσ' := hσ.of_subset hsub
  rw [WD_forallE] at hw'
  refine .inr ⟨_, _, heq.trans (eval_forallE ..), fun x hx => ?_⟩
  have h := hrec (Frame.open hfty hwb hbb hLb) (setF σ d x)
    (FvarsOk.open (hσ'.of_subset hsty) (hσ'.of_subset hsb) hfty.1 hwb hx ⟨hw'.1, hw'.2.1⟩)
    ((WD_open hwb.fvarsBelow x ρ₀).mpr (hw'.2.2.1 x hx))
  rwa [eval_open hwb.fvarsBelow] at h

/-! ## The ι case split -/

theorem IotaCase.three_sound {env : Env} {isK : Bool} {cvj : ConstantVal} {us : List Level} :
    IotaCaseSem env M φ isK cvj us true := fun h => nomatch h

theorem IotaCase.k_sound {env : Env} {cvj : ConstantVal} {us : List Level} :
    IotaCaseSem env M φ true cvj us false := fun _ h => nomatch h

/-- At a constructor whose type concludes in `T`, the family read off the type is `T`'s. -/
theorem ctorTypeFamilyS_eq {f : Name → Option ConstantInfo} {cvj : ConstantVal} {T : Name}
    {us : List Level} (h : cvj.type.piResult.getAppFn = .const T us) :
    ctorTypeFamilyS f cvj = ConLeche.ctorFamily f T := by
  unfold ctorTypeFamilyS; rw [h]

theorem ctorFamilyS_find {f : Name → Option ConstantInfo} {cvj cvT : ConstantVal}
    {caps : ConLeche.IndCaps} (h : ctorTypeFamilyS f cvj = some (cvT, caps)) :
    ∃ T us, cvj.type.piResult.getAppFn = .const T us ∧ f T = some (.indInfo cvT caps) := by
  unfold ctorTypeFamilyS ConLeche.ctorFamily at h
  split at h
  · next T us hh =>
    split at h
    · next hf =>
      cases Option.some.inj h
      exact ⟨T, us, hh, hf⟩
    · exact nomatch h
  · exact nomatch h

theorem IotaCase.never_sound {env : Env} {cvj cvT : ConstantVal} {caps : ConLeche.IndCaps}
    {us : List Level}
    (hfam : ctorTypeFamilyS env.find? cvj = some (cvT, caps))
    (hlen : cvT.levelParams.length = us.length)
    (hnz : ConLeche.formerNeverZero cvT us = true) :
    IotaCaseSem env M φ false cvj us false :=
  fun _ _ => ⟨cvT, caps, hfam, hlen, .inl hnz⟩

/-- A level whose zero-ness datum is never is not zero. -/
theorem eval_ne_zero_of_isNever {s : Level} (hnv : (Level.zeronessOf s).isNever = true)
    (φ : Name → Nat) : s.eval φ ≠ 0 := by
  intro h0
  have hsnd := ConLeche.PropWhen.zeronessOf_sound φ s
  rw [h0] at hsnd
  cases hz : Level.zeronessOf s with
  | never => rw [hz] at hsnd; exact nomatch hsnd
  | ifAllZero ps => rw [hz] at hnv; exact nomatch hnv

/-- **The walk reaching a sort, at the use's levels**: the stored former's tower. -/
theorem formerSort_tower {env : Env} (m : EnvModelS V env) {T : Name} {cvT : ConstantVal}
    {caps : ConLeche.IndCaps} {us : List Level} {s : Level}
    (hT : env.find? T = some (.indInfo cvT caps)) (hlen : us.length = cvT.levelParams.length)
    (hsort : FormerSortSem m.M φ 0 (caps.nparams + caps.nIdx)
      (cvT.type.instantiateLevelParams cvT.levelParams us) s) :
    TowerEndsPt (caps.nparams + caps.nIdx)
      (evalS m.M φ (cvT.type.instantiateLevelParams cvT.levelParams us)) (s.eval φ) := by
  obtain ⟨hnf, hbd⟩ := storedType_closed m.wf hT us
  obtain ⟨hf, -, hσ⟩ := frame_closed (d := 0) (M := m.M) (φ := φ) (σ := σ₀) hnf hbd
  exact hsort hf σ₀ hσ (m.const_at hT hlen φ σ₀ ρ₀).1.1

theorem IotaCase.walk_sound {env : Env} (m : EnvModelS V env) {cvj cvT : ConstantVal}
    {caps : ConLeche.IndCaps} {us : List Level} {s : Level}
    (hfam : ctorTypeFamilyS env.find? cvj = some (cvT, caps))
    (hlen : cvT.levelParams.length = us.length)
    (hnone : ConLeche.formerResSort cvT.type = none)
    (hsort : FormerSortSem m.M φ 0 (caps.nparams + caps.nIdx)
      (cvT.type.instantiateLevelParams cvT.levelParams us) s)
    (hnv : (Level.zeronessOf s).isNever = true) :
    IotaCaseSem env m.M φ false cvj us false := by
  intro _ _
  obtain ⟨T, _, -, hT⟩ := ctorFamilyS_find hfam
  exact ⟨cvT, caps, hfam, hlen, .inr ⟨.inl hnone, s.eval φ, eval_ne_zero_of_isNever hnv φ,
    formerSort_tower m hT hlen.symm hsort⟩⟩

/-- **The stored case split, read semantically**: `iotaNoCert`'s verdict is `IotaCase`'s, by
the family's sort fact (`IndWF`). -/
theorem iotaNoCert_sem {env : Env} (m : EnvModelS V env) {isK : Bool} {cvj : ConstantVal}
    {T : Name} {us₀ us : List Level}
    (hh : cvj.type.piResult.getAppFn = .const T us₀)
    (hn : ConLeche.iotaNoCert env.find? isK T us.length = true) :
    IotaCaseSem env m.M φ isK cvj us false := by
  cases hk : isK with
  | true => exact IotaCase.k_sound
  | false =>
    rw [hk] at hn
    simp only [ConLeche.iotaNoCert, Bool.false_or] at hn
    split at hn
    · next cvT caps hfam =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hn
      rw [← ctorTypeFamilyS_eq hh] at hfam
      obtain ⟨T, _, -, hT⟩ := ctorFamilyS_find hfam
      have hnz := m.wf.inds _ (ConLeche.Env.find?_mem hT) cvT caps rfl hn.1
      refine IotaCase.never_sound hfam hn.2 ?_
      unfold ConLeche.formerNeverZero
      rw [ConLeche.PropWhen.isNever_iff.mp hnz]
      rfl
    · exact nomatch hn

end ConLeche.Model.RulesS
