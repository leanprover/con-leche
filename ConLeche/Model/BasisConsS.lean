module

public import ConLeche.Model.Env.EnvModelS
public import ConLeche.Verify.Extend.Sibs
public import ConLeche.Verify.Denote.Install

public section

/-!
# A fresh cons on values: the step and the law transports (task NOTERM, L4)

The value form of `Model/Install.lean`'s `declStep_preserves_of_cons` and of
`Model/BasisCons.lean`'s kit.  A cons of a fresh constant `c₀` grows the model by one name
(`MWith M c₀.name A`, which agrees with `M` on the prefix: `agreeOn_MWith`).  The new model's
obligations are

* the new constant's own type law (`ConstTyS`), for a definition its value law (`DefnS`)
  and for a constructor its arity law (`CtorArityS`) — the old constants' come from the
  prefix by `eval_congr_M` (`EnvModelS.consS`);
* the laws on values at the extension (`EnvLawsS`): the transports below for the laws
  this lane owns (`basis_pinned`, `nat_heads`, `eq_law`, `reduce_ops`;
  `natOpsS_cons_fresh`/`divModS_cons_fresh` are `Model/NatEqsS`/`Model/DivModS`'s), the
  rest (`rec_rules`, `tower_ok`) from their owners;
* the recorded blocks' clauses at the extension.

No `denote` crossing remains: every law mentions the model only at stored names and stored
terms, so a law moves along the agreement.  `EnvModelS.consS` is the cons step the installs
(`Model/Harvest*`, the basis blocks, the uniform install) target; the assembly (L6) wraps it
into its coverage step.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]
variable {env : Env}

/-! ## The grown model -/

/-- The model with the name `n` (re)valued by `A`. -/
@[expose] noncomputable def MWith (M : Name → List Nat → V) (n : Name) (A : List Nat → V) :
    Name → List Nat → V :=
  fun m => if m = n then A else M m

omit [SetTheory V] in
@[simp] theorem MWith_self (M : Name → List Nat → V) (n : Name) (A : List Nat → V) :
    MWith M n A n = A := by simp [MWith]

omit [SetTheory V] in
theorem MWith_ne (M : Name → List Nat → V) {n m : Name} (A : List Nat → V) (h : m ≠ n) :
    MWith M n A m = M m := by simp [MWith, h]

omit [SetTheory V] in
/-- A fresh name's revaluation agrees with the prefix on everything the prefix stores. -/
theorem agreeOn_MWith {M : Name → List Nat → V} {n : Name} (A : List Nat → V)
    (hfresh : env.find? n = none) : AgreeOn env M (MWith M n A) := by
  intro m hm
  have hne : m ≠ n := by rintro rfl; rw [hfresh] at hm; exact nomatch hm
  exact (MWith_ne M A hne).symm

/-- The extension by one constant. -/
abbrev _root_.ConLeche.Env.consC (env : Env) (c₀ : ConstantInfo) : Env := ⟨c₀ :: env.consts, env.tables⟩

theorem find?_consC_ne {c₀ : ConstantInfo} {n : Name} (h : c₀.name ≠ n) :
    (env.consC c₀).find? n = env.find? n := by
  rw [ConLeche.Env.find?_cons, ite_eq_right h]

/-! ## The new constant's laws -/

/-- **A constant's type law** (`EnvModelS.const_ty` at one constant): at every level values of
its arity, its stored type is a graded type holding its value. -/
@[expose] def ConstTyS (M : Name → List Nat → V) (ci : ConstantInfo) : Prop :=
  ∀ vals : List Nat, vals.length = ci.toConstantVal.levelParams.length →
    WellDenotedTy M (Level.assign ci.toConstantVal.levelParams vals) σ₀ ρ₀
        ci.toConstantVal.type ∧
      M ci.name vals ∈ˢ eval M (Level.assign ci.toConstantVal.levelParams vals) σ₀ ρ₀
        ci.toConstantVal.type

/-- **A constant's value law** (`EnvModelS.defn` at one constant; vacuous off a definition):
at level values of ANY length, not only of its arity (`Level.assign` reads a missing value as
`0`).  The installer of a definition produces it by valuing the constant as its value's
evaluation at every level-value list, the wrong-length ones included. -/
@[expose] def DefnS (M : Name → List Nat → V) (ci : ConstantInfo) : Prop :=
  ∀ cv value hint, ci = .defnInfo cv value hint →
    ∀ vals : List Nat,
      M ci.name vals = eval M (Level.assign cv.levelParams vals) σ₀ ρ₀ value ∧
        WellDenoted M (Level.assign cv.levelParams vals) σ₀ ρ₀ value

/-- Off a definition the value law is vacuous. -/
theorem DefnS.of_not_defn {M : Name → List Nat → V} {ci : ConstantInfo}
    (h : ∀ cv value hint, ci ≠ .defnInfo cv value hint) : DefnS M ci :=
  fun cv value hint he => absurd he (h cv value hint)

/-- **A constructor's arity law** (`EnvModelS.ctor_arity` at one constant; vacuous off a
constructor): at a level-value list of the wrong length the constructor is the point.  The
installer of a constructor produces it by valuing the constant at such lists as the junk value
`pt` (they are never read at the right arity, so `ConstTyS` does not see them). -/
@[expose] def CtorArityS (M : Name → List Nat → V) (ci : ConstantInfo) : Prop :=
  ∀ cv nP nF T, ci = .ctorInfo cv nP nF T →
    ∀ vals : List Nat, vals.length ≠ cv.levelParams.length → M ci.name vals = pt

/-- Off a constructor the arity law is vacuous. -/
theorem CtorArityS.of_not_ctor {M : Name → List Nat → V} {ci : ConstantInfo}
    (h : ∀ cv nP nF T, ci ≠ .ctorInfo cv nP nF T) : CtorArityS M ci :=
  fun cv nP nF T he => absurd he (h cv nP nF T)

/-- The arity law from the value at the wrong level counts. -/
theorem CtorArityS.of_val {M : Name → List Nat → V} {ci : ConstantInfo}
    (h : ∀ vals : List Nat, vals.length ≠ ci.toConstantVal.levelParams.length →
      M ci.name vals = pt) : CtorArityS M ci := by
  intro cv nP nF T he vals hl
  subst he
  exact h vals hl

/-- The type law depends on the model only at the type's constants and the constant itself. -/
theorem ConstTyS.congr {M M' : Name → List Nat → V} {ci : ConstantInfo}
    (h : ConstTyS M ci) (hag : AgreeOn env M M') (hn : M ci.name = M' ci.name)
    (hcr : ci.toConstantVal.type.constsResolve env = true) : ConstTyS M' ci := by
  intro vals hl
  obtain ⟨⟨hwd, hty⟩, hmem⟩ := h vals hl
  refine ⟨⟨(WD_congr_M hag ρ₀ hcr).mp hwd, ?_⟩, ?_⟩
  · rw [← eval_congr_M hag ρ₀ hcr]; exact hty
  · rw [← eval_congr_M hag ρ₀ hcr, ← hn]; exact hmem

/-! ## The cons step -/

/-- **The cons step on values**: the prefix model, a grown model agreeing with it on the
prefix (the head fresh, so that it shadows nothing: `agreeOn_MWith`), the new constant's
type, value and constructor-arity laws, the laws at the extension and the recorded blocks'
clauses there give the extension's model. -/
@[expose] noncomputable def EnvModelS.consS (m : EnvModelS V env) {c₀ : ConstantInfo}
    (hwf : EnvWF (env.consC c₀))
    {M' : Name → List Nat → V} (hag : AgreeOn env m.M M')
    (hty : ConstTyS M' c₀) (hdef : DefnS M' c₀) (hctor : CtorArityS M' c₀)
    (hlaws : EnvLawsS V (env.consC c₀) M')
    (hlfp : ∀ D ∈ m.lfpBlocks, LfpOkS (env.consC c₀) M' D) :
    EnvModelS V (env.consC c₀) where
  wf := hwf
  M := M'
  laws := hlaws
  lfpBlocks := m.lfpBlocks
  lfp_ok := hlfp
  const_ty := by
    intro n ci hf vals hl
    by_cases hn : c₀.name = n
    · subst hn
      rw [ConLeche.Env.find?_cons_self] at hf
      obtain rfl := Option.some.inj hf
      exact hty vals hl
    · rw [find?_consC_ne hn] at hf
      obtain ⟨-, -, hcr, -, -⟩ := m.wf.consts _ (ConLeche.Env.find?_mem hf)
      have hsome : (env.find? n).isSome = true := by rw [hf]; rfl
      have hci : ci.name = n := ConLeche.Env.find?_name hf
      have h := ConstTyS.congr (M := m.M) (ci := ci)
        (fun vals hl => by rw [hci]; exact m.const_ty n ci hf vals hl) hag
        (by rw [hci]; exact hag n hsome) hcr vals hl
      rw [hci] at h
      exact h
  ctor_arity := by
    intro n cv nP nF T hf vals hl
    by_cases hn : c₀.name = n
    · subst hn
      rw [ConLeche.Env.find?_cons_self] at hf
      exact hctor cv nP nF T (Option.some.inj hf) vals hl
    · rw [find?_consC_ne hn] at hf
      have hsome : (env.find? n).isSome = true := by rw [hf]; rfl
      rw [← hag n hsome]
      exact m.ctor_arity n cv nP nF T hf vals hl
  defn := by
    intro n cv value hint hf vals
    by_cases hn : c₀.name = n
    · subst hn
      rw [ConLeche.Env.find?_cons_self] at hf
      exact hdef cv value hint (Option.some.inj hf) vals
    · rw [find?_consC_ne hn] at hf
      obtain ⟨-, -, -, -, hd, -⟩ := m.wf.consts _ (ConLeche.Env.find?_mem hf)
      obtain ⟨-, -, hcr, -⟩ := hd cv value hint rfl
      have hsome : (env.find? n).isSome = true := by rw [hf]; rfl
      obtain ⟨heq, hwd⟩ := m.defn n cv value hint hf vals
      exact ⟨by rw [← hag n hsome, heq, eval_congr_M hag ρ₀ hcr], (WD_congr_M hag ρ₀ hcr).mp hwd⟩

@[simp] theorem EnvModelS.consS_M (m : EnvModelS V env) {c₀ : ConstantInfo}
    (hwf : EnvWF (env.consC c₀))
    {M' : Name → List Nat → V} (hag : AgreeOn env m.M M')
    (hty : ConstTyS M' c₀) (hdef : DefnS M' c₀) (hctor : CtorArityS M' c₀)
    (hlaws : EnvLawsS V (env.consC c₀) M')
    (hlfp : ∀ D ∈ m.lfpBlocks, LfpOkS (env.consC c₀) M' D) :
    (m.consS hwf hag hty hdef hctor hlaws hlfp).M = M' := rfl

/-! ## The law transports at a fresh cons -/

/-- **`basis_pinned` at a fresh cons**: the prefix's entries move along the agreement; a
reserved head brings its own (its pin copy, its link, its value). -/
theorem basisPinnedS_cons_fresh {M M' : Name → List Nat → V} {c₀ : ConstantInfo}
    (h : BasisPinnedS env M) (hrc : ConLeche.RecCtorsStored env)
    (hfresh : env.find? c₀.name = none) (hag : AgreeOn env M M')
    (hhead : ConLeche.reservedBasisNames.contains c₀.name = true →
      ConLeche.Verify.PinCopy c₀ (ConLeche.pinnedInfo c₀.name) ∧
      ConLeche.Verify.PinLinked (env.consC c₀) c₀.name c₀ ∧
      ∀ (vals : List Nat) (x : V), vals.length = c₀.toConstantVal.levelParams.length →
        pinnedValS c₀.name vals = some x → M' c₀.name vals = x) :
    BasisPinnedS (env.consC c₀) M' := by
  intro n ci hf hres
  by_cases hn : c₀.name = n
  · subst hn
    rw [ConLeche.Env.find?_cons_self] at hf
    obtain rfl := Option.some.inj hf
    exact hhead hres
  · rw [find?_consC_ne hn] at hf
    obtain ⟨hcopy, hlink, hval⟩ := h n ci hf hres
    have hsome : (env.find? n).isSome = true := by rw [hf]; rfl
    refine ⟨hcopy, ?_, fun vals x hl hp => by rw [← hag n hsome]; exact hval vals x hl hp⟩
    intro cv mI rP isK rules hci rl hrl hpl cvj cnP cnF iT hfc us hus
    rw [ConLeche.Env.find?_cons] at hfc
    obtain ⟨cvj₀, cnP₀, cnF₀, iT₀, hstored⟩ := hrc n cv mI rP isK rules (hci ▸ hf) rl hrl
    have hne : c₀.name ≠ ConLeche.RecRule.ctor rl := by
      intro he; rw [← he, hfresh] at hstored; exact nomatch hstored
    rw [ite_eq_right hne] at hfc
    exact hlink cv mI rP isK rules hci rl hrl hpl cvj cnP cnF iT hfc us hus

/-- **The `Nat`-literal heads at a cons off the three `Nat` names**: the guard and the three
values are the prefix's. -/
theorem natHeadsS_cons_offNat {M M' : Name → List Nat → V} {c₀ : ConstantInfo}
    (h : NatHeadsS env M) (hag : AgreeOn env M M')
    (hnN : c₀.name ≠ ConLeche.natName) (hnZ : c₀.name ≠ ConLeche.natZeroName)
    (hnS : c₀.name ≠ ConLeche.natSuccName) : NatHeadsS (env.consC c₀) M' := by
  intro hg
  have hg' : ConLeche.natLitSupported env = true := by
    unfold ConLeche.natLitSupported at hg ⊢
    rwa [find?_consC_ne hnN, find?_consC_ne hnZ, find?_consC_ne hnS] at hg
  have hs : ∀ p, (p = ConLeche.natName ∨ p = ConLeche.natZeroName ∨
      p = ConLeche.natSuccName) → (env.find? p).isSome = true := by
    unfold ConLeche.natLitSupported at hg'
    simp only [Bool.and_eq_true] at hg'
    obtain ⟨⟨h1, h2⟩, h3⟩ := hg'
    rintro p (rfl | rfl | rfl)
    · revert h1; cases env.find? ConLeche.natName <;> simp [ConLeche.natIndOk]
    · revert h2; cases env.find? ConLeche.natZeroName <;> simp [ConLeche.natZeroOk]
    · revert h3; cases env.find? ConLeche.natSuccName <;> simp [ConLeche.natSuccOk]
  rw [← hag _ (hs _ (Or.inl rfl)), ← hag _ (hs _ (Or.inr (Or.inl rfl))),
    ← hag _ (hs _ (Or.inr (Or.inr rfl)))]
  exact h hg'

/-- **The `Eq` law at a cons off `Eq`**. -/
theorem eqLawS_cons_fresh {M M' : Name → List Nat → V} {c₀ : ConstantInfo}
    (h : EqLawS env M) (hag : AgreeOn env M M') (hne : c₀.name ≠ ConLeche.eqName) :
    EqLawS (env.consC c₀) M' := by
  intro ci p hf hp u A a b hA ha hb
  rw [find?_consC_ne hne] at hf
  have hsome : (env.find? ConLeche.eqName).isSome = true := by rw [hf]; rfl
  rw [← hag _ hsome]
  exact h ci p hf hp u A a b hA ha hb

/-- **The compiler-trust opaques at a fresh cons** that is no such opaque. -/
theorem reduceOpsS_cons_fresh {M M' : Name → List Nat → V} {c₀ : ConstantInfo}
    (h : ReduceOpsS env M) (hfresh : env.find? c₀.name = none) (hag : AgreeOn env M M')
    (hnothead : (∀ cv, c₀ ≠ .axiomInfo cv) ∨ c₀.name ∉ ConLeche.reduceOpNames) :
    ReduceOpsS (env.consC c₀) M' := by
  intro c hc cv hf hpin
  have hne : c₀.name ≠ c := by
    rintro rfl
    rw [ConLeche.Env.find?_cons_self] at hf
    rcases hnothead with hnd | hnn
    · exact hnd cv (Option.some.inj hf)
    · exact hnn hc
  rw [find?_consC_ne hne] at hf
  obtain ⟨hel, hid⟩ := h c hc cv hf hpin
  have hsome : (env.find? c).isSome = true := by rw [hf]; rfl
  refine ⟨?_, fun vals x hx => ?_⟩
  · rw [ConLeche.Env.find?_cons_of_isSome hfresh hel]; exact hel
  · rw [← hag _ hsome, ← hag _ hel] at *
    exact hid vals x hx

end ConLeche.Model
