module

public import ConLeche.Model.Inductives.GenOpenRun
import ConLeche.Model.Inductives.GenExtraRun
import ConLeche.Model.Inductives.GenIndRun
import ConLeche.Model.Inductives.ContKey
import ConLeche.Model.Inductives.GenWOutRun
import ConLeche.Model.Inductives.BlockRecs
import ConLeche.Model.Inductives.RunEnv
import ConLeche.Model.Inductives.GenRecTyping
import ConLeche.Model.Inductives.GenClsRhs
import ConLeche.Model.Capstone
import ConLeche.Model.Rules.IotaSound
import ConLeche.Model.Rules.Kit
import ConLeche.Model.Rules.Sound
import ConLeche.Semantics.Inductives.BlockConsFind
import ConLeche.Verify.EnvExt
import ConLeche.Verify.CheckerF
import ConLeche.Verify.Inductives.GenRecScoped
import ConLeche.Verify.Inductives.GenNodeFacts
import ConLeche.Verify.Inductives.NestContInv

public section

/-!
# The outside keys' resolution kit (task NOTERM, wave B, L5 Gen bulk, W5)

Model-free facts about the class check's typing of an outside class's key against its family
(`familyKeyCheck` at the formers' environment, `targetMajorPins_key`), consumed by the node
route (`GenNodeTieRun`):

* the key check moves to the constructors' environment (`checkSpineAt_ext`: the knot at an
  extension, `knot_ext`), its subjects resolving at the formers' environment — the family
  telescope (`familyTelescope_res`: the stored type or its reduct) and the key's parameters
  (`Infer.rnf`: an inferred term's constants resolve, annotations forgotten);
* `genRun_out_key` — the key was checked; `genRun_preWD` — the prefix's domains are graded at
  every fit of the prefix.

An outside class's rule parameters do not go through the key: they fit the constructor's
parameter binders by the stored recursor type's inference (`genRun_fit1_out`,
`GenOutFit1.lean`), so no comparison of the recorded family's parameter telescope with its
reduct's is needed (at a definition-headed family the value does not decide it stage by stage).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal IndCaps BlockShape TargetMajor
  ClassGen ClassRead NestFieldKind GenRecRun mkFEnv σ₀ ρ₀ pureOps)
open ConLeche.Verify (Res EnvExt KR res_forall res_instantiate1 res_open res_abstract1 res_inst)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. Resolution at the formers' environment (model-free) -/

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
  | _, _, _, _, .byteLit h, _ => by
    simpa [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve] using h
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

/-- A certificate run infers each of its arguments. -/
theorem CertsF.infer {env : Env} :
    ∀ {d : Nat} {T : Expr} {args : List Expr}, ConLeche.Rules.CertsF env d T args →
      ∀ a ∈ args, ∃ ta, ConLeche.Rules.Infer env .full d a ta
  | _, _, _, .nil => fun _ h => nomatch h
  | _, _, _, .cert hta _ hrest => fun a ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, hta⟩
    · exact CertsF.infer hrest a ha

end Res

/-! ## 2. The run's outside keys -/

section Run

variable {envI envC : Env} {pp : BlockShape} {nb : Bool} {pos : ConLeche.NestState}
  {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}

omit [SetTheory V] in
/-- **An outside class's key was typed against its family** at the formers' environment, at the
block's parameters (`targetMajorPins_key`). -/
theorem genRun_out_key
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    {c : Nat} (hc : c < out.length) (hm : (genCi R.g R.rd c).member = none) :
    R.Ms[genClsOf R.rd c]? = some (genCi R.g R.rd c) ∧
    ConLeche.familyKeyCheck (pureOps .verified) envI envI.find? pp.nP (genCi R.g R.rd c).ind
      (genCi R.g R.rd c).lvls (genCi R.g R.rd c).ds = .ok () := by
  have hlt : genClsOf R.rd c < R.Ms.length :=
    genRun_cls_lt R (by simpa [ConLeche.tgtRs] using hc)
  have hM : R.Ms[genClsOf R.rd c]? = some (genCi R.g R.rd c) := by
    show R.Ms[genClsOf R.rd c]? = some (R.Ms.getD (genClsOf R.rd c) default)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
  refine ⟨hM, ?_⟩
  obtain ⟨hlen, hall⟩ := ConLeche.classesNfs_run R.hMs
  have hi : genClsOf R.rd c < R.Ms₀.length := by rw [← hlen]; exact hlt
  obtain ⟨M₀, hM₀⟩ : ∃ M₀, R.Ms₀[genClsOf R.rd c]? = some M₀ :=
    ⟨_, List.getElem?_eq_getElem hi⟩
  obtain ⟨nfs, hMs, -⟩ := hall _ M₀ hM₀
  rw [hM] at hMs
  have he := Option.some.inj hMs
  have hpin := ConLeche.classMajors_pins R.hMs₀ M₀ (List.mem_of_getElem? hM₀)
  have hm₀ : M₀.member = none := by rw [he] at hm; exact hm
  have hkey := ConLeche.targetMajorPins_key hpin hm₀
  rw [ConLeche.mkFEnv_env,
    show (mkFEnv envI).find? = envI.find? from funext (ConLeche.mkFEnv_find? envI)] at hkey
  rw [he]
  exact hkey

/-- **The prefix's domains are graded at every fit of the prefix** (the stored recursor type's
grading, `classConstOk_wdTy`, opened: `genRun_pinDs`'s step). -/
theorem genRun_preWD
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModel V envC) (hoff : OffBase envC mC.M) (hg : ConLeche.ClassGenScoped R.g)
    {c : Nat} (hc : c < out.length) (ψ : Name → Nat) {xs : List V}
    (hfit : FitsS (openTele mC.M ψ ρ₀ σ₀ 0 R.g.pre) xs) {j : Nat} (hj : j < R.g.pre.length) :
    Sem.WellDenotedTy mC.M ψ (setFs σ₀ 0 xs) ρ₀ (R.g.pre.getD j default) := by
  obtain ⟨rc, cls, gty, rhss, -, hcls, -, -, hgty, -, -, hok, -⟩ := R.out_at hc
  have hcl : genClsOf R.rd c = cls := by
    simp [genClsOf, List.getD_eq_getElem?_getD, hcls]
  obtain ⟨s', hs', hsl'⟩ := genRun_motive R (c := c) (by simpa [ConLeche.tgtRs] using hc)
  have hmot0 : R.g.nP + (ConLeche.ClassRead.motiveSlot ⟨R.g.slots, []⟩ cls).getD 0
      < R.g.pre.length := by
    have hpl := genRun_pre_length R hg
    rw [← hcl]
    show R.g.nP + (ConLeche.ClassRead.motiveSlot ⟨R.rd.slots, []⟩ (genClsOf R.rd c)).getD 0
      < R.pre.length
    rw [hs', hpl]; exact Nat.add_lt_add_left hsl' _
  obtain ⟨ifs, maj, hmaj, -, hTeq, -, -⟩ := ConLeche.classGenRecTy_spec hg hgty
  have hok' := closeOk_classGenRecTy hg hmaj hmot0
  obtain ⟨-, hpreS⟩ := ConLeche.ClassGen.prefixBinders_scoped hg hg.pre
  have hWT : Sem.WellDenotedTy mC.M ψ σ₀ ρ₀ gty :=
    classConstOk_wdTy mC.wf (checkSound mC hoff ψ).2.1 (checkSound mC hoff ψ).2.2.1
      (checkSound mC hoff ψ).2.2.2.1 hok
  rw [hTeq] at hWT
  have hWO := wdOpen_of_WDTy_closeTelescope ρ₀ _ _ σ₀ 0 hok' hWT
  rw [List.append_assoc, wdOpen_append] at hWO
  have h := wdOpen_dom_at hWO hj (FitsS_openTele_take ρ₀ hfit j)
  have hsj := hpreS j _ (List.getElem?_eq_getElem hj)
  rw [← getD_of_lt default hj] at hsj
  have hag' : ∀ l, l < j → setFs σ₀ 0 (xs.take j) l = setFs σ₀ 0 xs l :=
    fun l hl => setFs_take_agree_at (by omega)
  exact ⟨(WD_congr_σ hag' ρ₀ hsj.1.fvarsBelow).mp h.1,
    by rw [← eval_congr_σ hag' ρ₀ hsj.1.fvarsBelow]; exact h.2⟩

end Run

end ConLeche.Model
