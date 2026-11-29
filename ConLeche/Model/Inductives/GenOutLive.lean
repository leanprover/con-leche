module

public import ConLeche.Model.Inductives.GenOpenRun
import ConLeche.Model.Inductives.GenExtraRun
import ConLeche.Model.Inductives.GenIndRun
import ConLeche.Model.Inductives.ContKeyS
import ConLeche.Model.Inductives.GenWOutRun
import ConLeche.Model.Inductives.BlockRecsS
import ConLeche.Model.Inductives.RunEnv
import ConLeche.Model.Inductives.GenRecTypingS
import ConLeche.Model.Inductives.GenClsRhs
import ConLeche.Model.Capstone
import ConLeche.Model.RulesS.IotaSound
import ConLeche.Model.RulesS.Kit
import ConLeche.Verify.EnvExt
import ConLeche.Verify.Inductives.GenRecScoped
import ConLeche.Verify.Inductives.GenNodeFacts
import ConLeche.Verify.Inductives.NestContInv

public section

/-!
# The outside classes live at every fitting prefix (task NOTERM, wave B, L5 Gen bulk, W5)

`genOutParamsLiveOpenS` — `GenOutParamsLiveOpenS` (`GenOpenRun.lean`): at every prefix fitting
the generator's prefix telescope, an outside class's parameters `ds`, read at the prefix's
values, fit its recorded block's parameter telescope.  The route is the old `GenOutKeyFit`'s on
values: the class check typed the key against its family's telescope at the block's canonical
parameters (`familyKeyCheck` at the formers' environment, `targetMajorPins_key`).

* the key check moves to the constructors' environment (`checkSpineAt_ext`: the knot at an
  extension, `knot_ext`), its subjects resolving at the formers' environment — the family
  telescope (`familyTelescope_res`: the stored type or its reduct) and the key's parameters
  (`Infer.rnf`: an inferred term's constants resolve, annotations forgotten; the annotations
  are the canonical parameters', which open the first former's type);
* it is a certificate run (`checkSpineAt_certsS`) sound at the constructors' model
  (`RulesS.certsF_sound`) at the prefix's values: each parameter of the key reads only the
  canonical parameters, whose binders the prefix fit places and the stored recursor type's
  grading grades (`genRun_preWD`); so the key's values fit the family telescope's first `nP`
  binders (`RulesS.fitsS_of_peelFit`).

**The gap** (`LfpFamParsS`): the recorded block's laws read its former only as a VALUE
(`LfpReadsS`: the stored type's value is `piTele (pars mm) …`).  Two telescope function spaces
over universes agree on their fits only along a full fit (`piTele_univ_fitsS_of_eq`); where the
key's parameters extend to no index fit (every index telescope empty), the family's type is the
point and nothing ties its binders to the datum's parameter telescope.  `LfpFamParsS` is the
telescope-level twin of `LfpCtorParsS` for the formers: a spine fitting a family telescope's
first `nP` binders, at a key's levels, fits the block's parameter telescope.  It is the one
premise (`FamParsLawS`: at every recorded block of every model).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal IndCaps BlockShape TargetMajor
  ClassGen ClassRead NestFieldKind GenRecRun mkFEnv σ₀ ρ₀ pureOps)
open ConLeche.Verify (Res EnvExt KR res_forall res_instantiate1 res_open res_abstract1 res_inst)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. The law -/

/-- **A recorded family's telescope fits only at the block's parameters** (the formers' twin of
`LfpCtorParsS`): a spine fitting the first `nP` binders of member `mm`'s family telescope
(`familyTelescope`: its stored type, or its reduct), instantiated at levels `us`, fits the
block's parameter telescope at the key's level values. -/
@[expose] def LfpFamParsS (env : Env) (M : Name → List Nat → V) (D : LfpDatumS V) : Prop :=
  ∀ mm, mm < D.k → ∀ (cv : ConstantVal) (caps : IndCaps) (tyC : Expr),
    env.find? (D.member mm) = some (.indInfo cv caps) →
    ConLeche.familyTelescope (pureOps .verified) env cv caps = .ok tyC →
    ∀ (us : List Level), us.length = D.lps.length → ∀ (φ : Name → Nat) (ps : List V),
      FitsS (teleS M φ D.nP (tyC.instantiateLevelParams cv.levelParams us)) ps →
      FitsS (D.params (keyLvS D φ us)) ps

/-- **`LfpFamParsS` at every recorded block of every model** (the premise). -/
@[expose] def FamParsLawS (V : Type w) [SetTheory V] : Prop :=
  ∀ {env : Env} (m : EnvModelS V env), ∀ D ∈ m.lfpBlocks, LfpFamParsS env m.M D

/-! ## 2. Resolution at the formers' environment (model-free) -/

section Res

omit [SetTheory V]

/-- An instantiation's constants, annotations forgotten, include the body's. -/
theorem RNF.of_instantiate1 {env : Env} (v : Expr) :
    ∀ (e : Expr) (k : Nat), RNF env (e.instantiate1 v k) → RNF env e := by
  intro e
  induction e with
  | bvar i => intro _ _; rfl
  | fvar j T => intro _ _; exact RNF.fvar j T
  | app f a ihf iha =>
    intro k h
    simp only [RNF, Expr.instantiate1, eraseFVars, Expr.replaceFVars, Expr.constsResolve,
      Bool.and_eq_true] at ihf iha h ⊢
    exact ⟨ihf k h.1, iha k h.2⟩
  | lam t b iht ihb =>
    intro k h
    simp only [RNF, Expr.instantiate1, eraseFVars, Expr.replaceFVars, Expr.constsResolve,
      Bool.and_eq_true] at iht ihb h ⊢
    exact ⟨iht k h.1, ihb (k + 1) h.2⟩
  | forallE t b iht ihb =>
    intro k h
    simp only [RNF, Expr.instantiate1, eraseFVars, Expr.replaceFVars, Expr.constsResolve,
      Bool.and_eq_true] at iht ihb h ⊢
    exact ⟨iht k h.1, ihb (k + 1) h.2⟩
  | letE t v' b iht ihv ihb =>
    intro k h
    simp only [RNF, Expr.instantiate1, eraseFVars, Expr.replaceFVars, Expr.constsResolve,
      Bool.and_eq_true] at iht ihv ihb h ⊢
    exact ⟨⟨iht k h.1.1, ihv k h.1.2⟩, ihb (k + 1) h.2⟩
  | proj s j e ih =>
    intro k h
    simp only [RNF, Expr.instantiate1, eraseFVars, Expr.replaceFVars, Expr.constsResolve,
      Bool.and_eq_true] at ih h ⊢
    exact ⟨h.1, ih k h.2⟩
  | _ => intro k h; exact h

/-- **An inferred term's constants resolve**, annotations forgotten (at the full grade). -/
theorem Infer.rnf {env : Env} :
    ∀ {g : ConLeche.Rules.Grade} {d : Nat} {e t : Expr}, ConLeche.Rules.Infer env g d e t →
      g = .full → RNF env e
  | _, _, _, _, .sort, _ => rfl
  | _, _, _, _, .fvar _, _ => RNF.fvar _ _
  | _, _, _, _, .const hf _, _ => by
    simp only [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve, hf, Option.isSome_some]
  | _, _, _, _, .natLit h, _ => by
    simpa [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve, ConLeche.natLitStored] using h
  | _, _, _, _, .strLit h, _ => by
    simp_all [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve, ConLeche.strLitStored,
      ConLeche.natLitStored]
  | _, _, _, _, .forallE h1 _ h3 _, hg => by
    have h1' := Infer.rnf h1 hg
    have h3' := RNF.of_instantiate1 _ _ 0 (Infer.rnf h3 hg)
    simp only [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve, Bool.and_eq_true]
      at h1' h3' ⊢
    exact ⟨h1', h3'⟩
  | _, _, _, _, .lam h1 _ h3, hg => by
    have h1' := Infer.rnf (h1 hg) rfl
    have h3' := RNF.of_instantiate1 _ _ 0 (Infer.rnf h3 hg)
    simp only [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve, Bool.and_eq_true]
      at h1' h3' ⊢
    exact ⟨h1', h3'⟩
  | _, _, _, _, .letE h1 _ h3 _ h5, hg => by
    have h1' := Infer.rnf (h1 hg) rfl
    have h3' := Infer.rnf (h3 hg) rfl
    have h5' := RNF.of_instantiate1 _ _ 0 (Infer.rnf h5 hg)
    simp only [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve, Bool.and_eq_true]
      at h1' h3' h5' ⊢
    exact ⟨⟨h1', h3'⟩, h5'⟩
  | _, _, _, _, .app h1 _ h3 _, hg => by
    have h1' := Infer.rnf h1 hg
    have h3' := Infer.rnf (h3 hg) rfl
    simp only [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve, Bool.and_eq_true]
      at h1' h3' ⊢
    exact ⟨h1', h3'⟩
  | _, _, _, _, .proj (sn := sn) h1 _ _ hp _ _ _, hg => by
    have h1' := Infer.rnf h1 hg
    have hs : (env.find? sn).isSome = true := by
      unfold Env.findProj? Env.findTable? at hp
      split at hp
      · rename_i tbl htb
        split at htb
        · assumption
        · exact nomatch htb
      · exact nomatch hp
    simp only [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve, Bool.and_eq_true]
      at h1' ⊢
    exact ⟨hs, h1'⟩

/-- **Resolution from resolution off the annotations and at the leaves.** -/
theorem res_of_rnf {env : Env} :
    ∀ {e : Expr}, RNF env e → (∀ l ∈ e.fvarLeaves, Res env l.2) → Res env e := by
  intro e
  induction e with
  | fvar i T ih =>
    intro _ hl
    simp only [Res, Expr.constsResolve]
    exact hl (i, T) (by simp [Expr.fvarLeaves])
  | app f a ihf iha =>
    intro h hl
    simp only [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Res, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨ihf h.1 fun l hl' => hl l (by simp [Expr.fvarLeaves, hl']),
      iha h.2 fun l hl' => hl l (by simp [Expr.fvarLeaves, hl'])⟩
  | lam t b iht ihb =>
    intro h hl
    simp only [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Res, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨iht h.1 fun l hl' => hl l (by simp [Expr.fvarLeaves, hl']),
      ihb h.2 fun l hl' => hl l (by simp [Expr.fvarLeaves, hl'])⟩
  | forallE t b iht ihb =>
    intro h hl
    simp only [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Res, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨iht h.1 fun l hl' => hl l (by simp [Expr.fvarLeaves, hl']),
      ihb h.2 fun l hl' => hl l (by simp [Expr.fvarLeaves, hl'])⟩
  | letE t v b iht ihv ihb =>
    intro h hl
    simp only [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Res, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨⟨iht h.1.1 fun l hl' => hl l (by simp [Expr.fvarLeaves, hl']),
      ihv h.1.2 fun l hl' => hl l (by simp [Expr.fvarLeaves, hl'])⟩,
      ihb h.2 fun l hl' => hl l (by simp [Expr.fvarLeaves, hl'])⟩
  | proj s j e ih =>
    intro h hl
    simp only [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Res, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨h.1, ih h.2 fun l hl' => hl l (by simp [Expr.fvarLeaves, hl'])⟩
  | _ => intro h _; exact h

/-- The variables an opening introduces resolve. -/
theorem res_openPisAtFvars_fvs {env : Env} :
    ∀ (n : Nat) {e : Expr} (i : Nat) {fvs : List Expr} {b : Expr},
      Res env e → ConLeche.openPisAtFvars n e i = some (fvs, b) → ∀ x ∈ fvs, Res env x
  | 0, _, _, _, _, _, h => by
    simp only [ConLeche.openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; intro x hx; exact nomatch hx
  | n + 1, e, i, fvs, b, he, h => by
    cases e with
    | forallE dom body =>
      obtain ⟨hd, hb⟩ := res_forall.mp he
      simp only [ConLeche.openPisAtFvars] at h
      split at h
      · rename_i fvs' e' heq
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · simpa [Res, Expr.constsResolve] using hd
        · exact res_openPisAtFvars_fvs n (i + 1) (res_open hd hb) heq x hx
      · exact nomatch h
    | _ => simp [ConLeche.openPisAtFvars] at h

/-- **A telescope of reductions resolves** where its subject does (the knot's results resolve,
`knot_ext` at the reflexive extension). -/
theorem res_whnfTelescope {env : Env} (hx : EnvExt env env) :
    ∀ (n i : Nat) {e : Expr} {bs : List Expr} {s : Level}, Res env e →
      ConLeche.whnfTelescope (pureOps .verified) env i n e = .ok (bs, s) →
      Res env (ConLeche.closeTelescope bs i (.sort s))
  | 0, i, e, bs, s, he, h => by
    unfold ConLeche.whnfTelescope at h
    simp only [bind, Except.bind] at h
    split at h
    · simp at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [ConLeche.closeTelescope, Res, Expr.constsResolve]
    · simp [throw, throwThe, MonadExceptOf.throw] at h
  | n + 1, i, e, bs, s, he, h => by
    unfold ConLeche.whnfTelescope at h
    simp only [bind, Except.bind] at h
    split at h
    · simp at h
    rename_i w hw
    have hres : Res env w := ((ConLeche.Verify.knot_ext .verified hx false).whnf i he).2 w hw
    split at h
    · rename_i dom body
      obtain ⟨hd, hb⟩ := res_forall.mp hres
      split at h
      · simp at h
      rename_i q hq
      obtain ⟨bs', s'⟩ := q
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have ih := res_whnfTelescope hx n (i + 1) (res_open hd hb) hq
      simp only [ConLeche.closeTelescope, Res, Expr.constsResolve, Bool.and_eq_true]
      exact ⟨hd, res_abstract1 i _ 0 ih⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- **A family telescope resolves** where the family's stored type does. -/
theorem familyTelescope_res {env : Env} (hx : EnvExt env env) {cv : ConstantVal}
    {caps : IndCaps} {ty : Expr} (hr : Res env cv.type)
    (h : ConLeche.familyTelescope (pureOps .verified) env cv caps = .ok ty) : Res env ty := by
  rcases ConLeche.familyTelescope_cases h with ⟨-, rfl⟩ | ⟨-, cvR, hred, rfl⟩
  · exact hr
  · unfold ConLeche.reducedFormer at hred
    simp only [bind, Except.bind] at hred
    split at hred
    · simp at hred
    rename_i q hq
    obtain ⟨bs, s⟩ := q
    simp only [pure, Except.pure, Except.ok.injEq] at hred
    subst hred
    exact res_whnfTelescope hx _ 0 hr hq

/-- **A spine check moves to an extension** on subjects resolving before it (the knot at an
extension, `knot_ext`). -/
theorem checkSpineAt_ext {env₁ env₂ : Env} (hx : EnvExt env₁ env₂) (d : Nat) :
    ∀ (ds : List Expr) {T : Expr}, Res env₁ T → (∀ a ∈ ds, Res env₁ a) →
      ConLeche.checkSpineAt (pureOps .verified) env₂ d T ds
        = ConLeche.checkSpineAt (pureOps .verified) env₁ d T ds
  | [], _, _, _ => rfl
  | a :: as, T, hT, hds => by
    have ha := hds a List.mem_cons_self
    unfold ConLeche.checkSpineAt
    cases T with
    | forallE ty body =>
      obtain ⟨hty, hb⟩ := res_forall.mp hT
      obtain ⟨hinf, hP⟩ := (ConLeche.Verify.knot_ext .verified hx false).infer d ha
      have hinf' : (pureOps .verified).inferType env₂ d a
          = (pureOps .verified).inferType env₁ d a := hinf
      simp only
      rw [hinf']
      cases hi : (pureOps .verified).inferType env₁ d a with
      | error e => rfl
      | ok ta =>
        have hta : Res env₁ ta := hP ta hi
        obtain ⟨hdq, -⟩ := (ConLeche.Verify.knot_ext .verified hx false).defeq d hta hty
        have hdq' : (pureOps .verified).isDefEq env₂ d ta ty
            = (pureOps .verified).isDefEq env₁ d ta ty := hdq
        simp only [bind, Except.bind]
        rw [hdq']
        cases (pureOps .verified).isDefEq env₁ d ta ty with
        | error e => rfl
        | ok b =>
          cases b with
          | true =>
            simp only [↓reduceIte]
            exact checkSpineAt_ext hx d as (res_instantiate1 ha body 0 hb)
              fun x hx' => hds x (List.mem_cons_of_mem _ hx')
          | false => rfl
    | _ => rfl

end Res

end ConLeche.Model
