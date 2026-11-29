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
import ConLeche.Model.RulesS.Sound
import ConLeche.Semantics.Inductives.BlockConsFind
import ConLeche.Verify.EnvExt
import ConLeche.Verify.CheckerF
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

**The gap**: the recorded block's laws read its former as a VALUE (`LfpReadsS`: the stored
type's value is `piTele (pars mm) …`).  Two telescope function spaces over universes agree on
their fits stage by stage only through full fits (`piTele_univ_cons_eq`); a stage none of whose
values extends to an index fit is a function space into truth values, the unit whatever its
domain.  The record closes it with `LfpOkS`'s last clause `LfpFamParsS` (`Model/Env/LfpS.lean`,
the formers' twin of `LfpCtorParsS`) wherever the family telescope is the stored type.  A family
stored at a definition-headed type reads its telescope as its reduct; where every proper prefix
of the key's parameter values extends to a full fit of the reduct, the value decides
(`piTele_univ_fitsS_of_prefix`).  Where one does not, only the reduct's syntax ties its binders
to the datum's, and the reduct is a run at the environment, which no transport of the records
keeps (a refinement's run need not be the refined environment's,
`tests/ConLecheTests/RefineTests.lean`); that case stays the one premise (`LfpFamParsDefS`;
`FamParsDefLawS`: at every recorded block of every model).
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

/-- **Two equal telescopes over universes agree on a prefix fit whose proper prefixes extend**:
where every proper prefix of `ps` extends to a full fit of the first side, a fit of the first
side's prefix telescope is one of the second's (`piTele_univ_cons_eq`, stage by stage: each
stage's domain is read off a full fit through the earlier values).  Off such extensions the
stage is a function space into truth values, the unit whatever its domain. -/
theorem piTele_univ_fitsS_of_prefix {m : Nat} : ∀ {n : Nat} {T T' : TeleS V n}
    {F F' : List V → TeleS V m} {w w' : Nat} {ps : List V},
    (piTele (T.append F) fun _ => (univ w : V)) = (piTele (T'.append F') fun _ => (univ w' : V)) →
    FitsS T ps → (∀ k, k < n → ∃ as, FitsS (T.append F) (ps.take k ++ as)) → FitsS T' ps
  | _, .nil, .nil, _, _, _, _, [], _, _, _ => trivial
  | _, .nil, .nil, _, _, _, _, _ :: _, _, hfit, _ => hfit.elim
  | _, .cons A T, .cons A' T', F, F', w, w', p :: ps, h, hfit, hext => by
    rw [TeleS.append_cons, TeleS.append_cons] at h
    obtain ⟨as, has⟩ := hext 0 (Nat.succ_pos _)
    rw [TeleS.append_cons] at has
    obtain ⟨rfl, hT⟩ := piTele_univ_cons_eq h (vs := as) (by simpa using has)
    refine ⟨hfit.1, piTele_univ_fitsS_of_prefix (hT p hfit.1) hfit.2 fun k hk => ?_⟩
    obtain ⟨as, has⟩ := hext (k + 1) (by omega)
    rw [List.take_succ_cons, List.cons_append, TeleS.append_cons] at has
    exact ⟨as, has.2⟩
  | _, .cons _ _, .cons _ _, _, _, _, _, [], _, hfit, _ => hfit.elim

/-- **A definition-headed recorded family's reduct fits only at the block's parameters, off its
index fits** (the case neither `LfpFamParsS` nor the values decide): a spine fitting the first
`nP` binders of member `mm`'s family telescope (`familyTelescope`: at a definition-headed stored
type, its reduct), instantiated at levels `us`, some proper prefix of which extends to no fit
of the whole telescope, fits the block's parameter telescope at the key's level values.

Where every proper prefix extends, the reduct's value (the stored type's, `familyInstS`) decides
(`piTele_univ_fitsS_of_prefix`).  Off that the reduct's stage is a function space into truth
values, the unit whatever its domain, so only the reduct's syntax ties its binders to the
datum's, and that is a run at the environment: a refinement's run need not be the refined
environment's (`tests/ConLecheTests/RefineTests.lean`), so no transport of the records keeps
it. -/
@[expose] def LfpFamParsDefS (env : Env) (M : Name → List Nat → V) (D : LfpDatumS V) : Prop :=
  ∀ mm, mm < D.k → ∀ (cv : ConstantVal) (caps : IndCaps) (tyC : Expr),
    env.find? (D.member mm) = some (.indInfo cv caps) → ConLeche.formerDefHeaded cv = true →
    ConLeche.familyTelescope (pureOps .verified) env cv caps = .ok tyC →
    ∀ (us : List Level), us.length = D.lps.length → ∀ (φ : Name → Nat) (ps : List V),
      FitsS (teleS M φ D.nP (tyC.instantiateLevelParams cv.levelParams us)) ps →
      (∃ k, k < D.nP ∧ ∀ as : List V, ¬ FitsS
        ((teleS M φ D.nP (tyC.instantiateLevelParams cv.levelParams us)).append fun bs =>
          evalTele M φ σ₀ (D.nIdx mm) (pushList bs ρ₀)
            (piBody D.nP (tyC.instantiateLevelParams cv.levelParams us)))
        (ps.take k ++ as)) →
      FitsS (D.params (keyLvS D φ us)) ps

/-- **`LfpFamParsDefS` at every recorded block of every model** (the premise). -/
@[expose] def FamParsDefLawS (V : Type w) [SetTheory V] : Prop :=
  ∀ {env : Env} (m : EnvModelS V env), ∀ D ∈ m.lfpBlocks, LfpFamParsDefS env m.M D

/-- **A recorded family's telescope fits only at the block's parameters**, at a key's levels:
the record's `LfpFamParsS` where the family telescope is the stored type; where it is the
reduct, the reduct's value where every proper prefix of the spine extends to a full fit, the
premise `LfpFamParsDefS` where one does not. -/
theorem famPars_at {env : Env} (m : EnvModelS V env) (hoff : OffBase env m.M)
    (hdef : FamParsDefLawS V) {D : LfpDatumS V}
    (hD : D ∈ m.lfpBlocks) {mm : Nat} (hmm : mm < D.k) {cv : ConstantVal} {caps : IndCaps}
    {tyC : Expr} (hf : env.find? (D.member mm) = some (.indInfo cv caps))
    (hfam : ConLeche.familyTelescope (pureOps .verified) env cv caps = .ok tyC)
    {us : List Level} (hul : us.length = D.lps.length) (φ : Name → Nat) {ps : List V}
    (hp : FitsS (teleS m.M φ D.nP (tyC.instantiateLevelParams cv.levelParams us)) ps) :
    FitsS (D.params (keyLvS D φ us)) ps := by
  rcases ConLeche.familyTelescope_cases hfam with ⟨hdh, rfl⟩ | ⟨hdh, -⟩
  · obtain ⟨cv', caps', hf', hlps, -⟩ := (m.lfp_ok D hD).2.2.1 mm hmm
    rw [hf] at hf'
    obtain ⟨rfl, rfl⟩ : cv = cv' ∧ caps = caps' := by simpa using hf'
    have hlpd : cv.type.allLevelParamsDefined cv.levelParams = true :=
      (m.wf.consts _ (ConLeche.Env.find?_mem hf)).2.1
    have hul' : us.length = cv.levelParams.length := by rw [hlps]; exact hul
    change FitsS (evalTele m.M φ σ₀ D.nP ρ₀ (cv.type.instantiateLevelParams cv.levelParams us))
      ps at hp
    rw [evalTele_instLevels_assign hul' D.nP ρ₀ hlpd] at hp
    have h := (m.lfp_ok D hD).2.2.2.2.2.2 mm hmm cv caps hf hdh _ ps hp
    unfold keyLvS; rwa [← hlps]
  · by_cases hx : ∃ k, k < D.nP ∧ ∀ as : List V, ¬ FitsS
        ((teleS m.M φ D.nP (tyC.instantiateLevelParams cv.levelParams us)).append fun bs =>
          evalTele m.M φ σ₀ (D.nIdx mm) (pushList bs ρ₀)
            (piBody D.nP (tyC.instantiateLevelParams cv.levelParams us)))
        (ps.take k ++ as)
    · exact hdef m D hD mm hmm cv caps tyC hf hdh hfam us hul φ ps hp hx
    · have hext : ∀ k, k < D.nP → ∃ as : List V, FitsS
          ((teleS m.M φ D.nP (tyC.instantiateLevelParams cv.levelParams us)).append fun bs =>
            evalTele m.M φ σ₀ (D.nIdx mm) (pushList bs ρ₀)
              (piBody D.nP (tyC.instantiateLevelParams cv.levelParams us)))
          (ps.take k ++ as) := fun k hk =>
        Classical.byContradiction fun hne => hx ⟨k, hk, fun as has => hne ⟨as, has⟩⟩
      obtain ⟨-, -, -, hST, hsem⟩ := familyInstS m hoff hD hmm hf hfam hul φ
      obtain ⟨s, hs⟩ := SortTele.sort _ _ hST
      have hE := eval_sortTele_split (M := m.M) (φ := φ) (σ := σ₀) hST hs ρ₀
      rw [(hsem σ₀ ρ₀).2, show (piTele (D.pars mm (keyLvS D φ us)) fun ps =>
          piTele (D.ids mm (keyLvS D φ us) ps) fun _ => (univ (D.w (keyLvS D φ us)) : V)) =
          piTele ((D.pars mm (keyLvS D φ us)).append (D.ids mm (keyLvS D φ us)))
            fun _ => (univ (D.w (keyLvS D φ us)) : V) from
          (piTele_append (D.pars mm (keyLvS D φ us)) (D.ids mm (keyLvS D φ us))
            fun _ => (univ (D.w (keyLvS D φ us)) : V)).symm] at hE
      exact ((m.lfp_ok D hD).1.parsFit mm hmm _ ps).mp
        (piTele_univ_fitsS_of_prefix hE.symm hp hext)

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

/-! ## 3. The run's outside keys -/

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
    (mC : EnvModelS V envC) (hoff : OffBase envC mC.M) (hg : ConLeche.ClassGenScoped R.g)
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

/-! ## 4. The open statement -/

/-- **THE OUTSIDE CLASSES LIVE AT EVERY FITTING PREFIX** (`GenOutParamsLiveOpenS`, see the module
docstring), under the premise `FamParsDefLawS` (definition-headed families). -/
theorem genOutParamsLiveOpenS (hdef : FamParsDefLawS V) : GenOutParamsLiveOpenS V := by
  intro env env₁ block p p₁ isRec sortsss kinds nfs pos isorts nb out m hoff hcov hN hInd hAt
    hlps hClps hresM hresC hnd hndC hCtors hPos hsorts mC hagC hformC hctorC hLC hoffC hcovC R
  intro ψ xs hfit c hc hm
  -- the formers' environment and its extension
  obtain ⟨m₁, -, -, -, -, -⟩ := blockFormers_dummy m hoff hcov hInd hAt hresM hnd
  have hg := blockGenScoped m₁.wf mC.wf hInd hAt hlps hCtors hPos R
  have hS₁ : ConLeche.Verify.StoredFacts env₁ :=
    EnvModelS.storedFacts m₁ (natFacts_formers hN hInd hAt hresM)
  have hx : EnvExt env₁ (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) :=
    envExt_blockCtors hS₁ hCtors
  have hx₁ : EnvExt env₁ env₁ := ⟨fun _ _ h => h, fun _ _ => rfl, hS₁⟩
  have hfindI : ∀ n cv caps,
      (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁).find? n = some (.indInfo cv caps) →
      env₁.find? n = some (.indInfo cv caps) :=
    fun _ _ _ h => ConLeche.Semantics.consBlockCtors_find?_indInfo h
  -- the class's record
  obtain ⟨hrec, hlv, hdl, -, -⟩ :=
    genRun_outLink R mC hoffC hcovC (BlockDataS.ofRun m.M p₁ isorts).toLfp hfindI c hc hm
  obtain ⟨h1, h2, -, h4⟩ := genClsS_out (M := mC.M) (ψ := ψ)
    (DB := (BlockDataS.ofRun m.M p₁ isorts).toLfp)
    (Dc := genOutDc mC (BlockDataS.ofRun m.M p₁ isorts).toLfp R.g R.rd)
    (mc := genOutMc mC (BlockDataS.ofRun m.M p₁ isorts).toLfp R.g R.rd)
    (cvc := genOutCvc mC (BlockDataS.ofRun m.M p₁ isorts).toLfp R.g R.rd)
    (g := R.g) (rd := R.rd) (c := c) hm
  rw [h1, h2, h4]
  change FitsS ((genOutDc mC (BlockDataS.ofRun m.M p₁ isorts).toLfp R.g R.rd c).params
    (Level.assign (genOutCvc mC (BlockDataS.ofRun m.M p₁ isorts).toLfp R.g R.rd c).levelParams
      ((genCi R.g R.rd c).lvls.map (Level.eval ψ))))
    ((genCi R.g R.rd c).ds.map (eval mC.M ψ (prefixVal xs) ρ₀))
  generalize genOutDc mC (BlockDataS.ofRun m.M p₁ isorts).toLfp R.g R.rd c = D at hrec hdl ⊢
  generalize genOutMc mC (BlockDataS.ofRun m.M p₁ isorts).toLfp R.g R.rd c = mm at hrec
  generalize genOutCvc mC (BlockDataS.ofRun m.M p₁ isorts).toLfp R.g R.rd c = cv at hrec hlv ⊢
  obtain ⟨hRun, hkey⟩ := genRun_out_key R hc hm
  generalize hMj : genCi R.g R.rd c = Mj at hrec hlv hdl hRun hkey hm ⊢
  obtain ⟨caps, hfC⟩ := hrec.hfind
  have hfCm : (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁).find? (D.member mm) =
      some (.indInfo cv caps) := by rw [hrec.hmem]; exact hfC
  obtain ⟨-, -, hRd, -, -⟩ := mC.lfp_ok _ hrec.hD
  obtain ⟨cv', caps', hf', hlpsD, -⟩ := hRd _ hrec.hmm
  rw [hfCm] at hf'
  obtain ⟨hcv, -⟩ : cv = cv' ∧ caps = caps' := by simpa using hf'
  subst hcv
  have hul : Mj.lvls.length = D.lps.length := by rw [hlv, hlpsD]
  -- the key, at the formers' environment
  have hfI₁ := hfindI _ _ _ hfC
  obtain ⟨tyC, hfam₁, hsp₁⟩ := familyKeyCheck_invS hfI₁ hkey
  have hr : Res env₁ cv.type := (hS₁.wf.consts _ (ConLeche.Env.find?_mem hfI₁)).2.2.1
  have hfamC : ConLeche.familyTelescope (pureOps .verified)
      (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) cv caps = .ok tyC :=
    (familyTelescope_ext hx caps hr).trans hfam₁
  have hRT : Res env₁ (tyC.instantiateLevelParams cv.levelParams Mj.lvls) :=
    res_inst _ _ (familyTelescope_res hx₁ hr hfam₁)
  have certs₁ := checkSpineAt_certsS hsp₁
  -- the key's parameters: over the canonical parameters, resolving at the formers' environment
  have hT : ∀ cv ∈ p₁.formers, ConLeche.ScB 0 cv.type := fun cv hcv => by
    obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hcv
    obtain ⟨c', hc', rfl⟩ := List.getElem_of_mem hms
    have hb : blkMem p₁ c' = p₁.members[c'] :=
      Option.some.inj ((blkMem_getElem? hc').symm.trans (List.getElem?_eq_getElem hc'))
    rw [← hb]
    exact ConLeche.ScB.of_closed (blockFormer_facts hInd hAt hlps hc').2.1
      (blockFormer_facts hInd hAt hlps hc').2.2.1 0
  have hleaves := ConLeche.genRun_out_leaves R hT hRun hm
  obtain ⟨cv0, rest, h0, hop, -, -⟩ := ConLeche.genRun_ctx R
  have hcv0 : cv0 = (blkMem p₁ 0).cvT := by
    simp only [ConLeche.BlockShape.formers, List.head?_map, Option.map_eq_some_iff] at h0
    obtain ⟨ms, hms, rfl⟩ := h0
    simp only [blkMem]
    cases hmb : p₁.members with
    | nil => rw [hmb] at hms; exact nomatch hms
    | cons a as => rw [hmb] at hms; simp at hms; subst hms; rfl
  have hR0 : Res env₁ cv0.type := by
    rw [hcv0]
    refine Expr.constsResolve_of_find (fun n hn => ?_) (blockFormer_facts hInd hAt hlps R.hk).1
    cases hc' : p₁.memberNames.contains n with
    | true =>
      obtain ⟨c', -, hf, -⟩ := blockInds_find_member hInd hAt
        (by obtain ⟨-, -, -, hnm, -, -⟩ := blockInds_keeps hInd; rw [hnm]; exact hnd) hc'
      rw [hf]; rfl
    | false => rw [blockInds_find_off hInd hAt hc']; exact hn
  have hparR : ∀ x ∈ R.ctx.params, Res env₁ x := res_openPisAtFvars_fvs _ 0 hR0 hop
  have hdsR : ∀ a ∈ Mj.ds, Res env₁ a := fun a ha => by
    obtain ⟨ta, hta⟩ := CertsF.infer certs₁ a ha
    refine res_of_rnf (Infer.rnf hta rfl) fun l hl => ?_
    have := hparR _ (hleaves a ha l hl)
    simpa [Res, Expr.constsResolve] using this
  -- the key, at the constructors' environment
  have hspC : ConLeche.checkSpineAt (pureOps .verified)
      (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) p₁.nP
      (tyC.instantiateLevelParams cv.levelParams Mj.lvls) Mj.ds = .ok () :=
    (checkSpineAt_ext hx _ _ hRT hdsR).trans hsp₁
  have certsC := checkSpineAt_certsS hspC
  obtain ⟨-, hcl, hbcl, hST, hsem⟩ := familyInstS mC hoffC hrec.hD hrec.hmm hfCm hfamC hul ψ
  -- the leaves of the key's parameters: the prefix's first binders
  obtain ⟨slotBs, hpreEq⟩ := ClassGen.pre_params hg
  obtain ⟨hplen, hpreS⟩ := ConLeche.ClassGen.prefixBinders_scoped hg hg.pre
  have hxl : xs.length = R.g.pre.length := by simpa using hfit.length_eq
  have hpl : R.g.params.length = p₁.nP := hg.params_len
  have hnP : R.g.nP = p₁.nP := rfl
  have hleaf : ∀ a ∈ Mj.ds, ∀ l ∈ a.fvarLeaves, l.1 < p₁.nP ∧
      R.g.pre.getD l.1 default = l.2 ∧ ConLeche.ScB l.1 l.2 := by
    intro a ha l hl
    obtain ⟨i, hi⟩ := List.getElem?_of_mem (hleaves a ha l hl)
    replace hi : R.g.params[i]? = some (Expr.fvar l.1 l.2) := hi
    obtain ⟨ty, he, hty⟩ := hg.params i _ hi
    obtain ⟨rfl, rfl⟩ : l.1 = i ∧ l.2 = ty := by injection he with e1 e2; exact ⟨e1, e2⟩
    have hil : l.1 < R.g.params.length := (List.getElem?_eq_some_iff.mp hi).1
    refine ⟨by omega, ?_, hty⟩
    rw [hpreEq, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hil),
      List.getElem?_map, hi]
    rfl
  have hFv : ∀ a ∈ Mj.ds, FvarsOk mC.M ψ (setFs σ₀ 0 xs) a := fun a ha l hl => by
    obtain ⟨hi, hget, -⟩ := hleaf a ha l hl
    have hip : l.1 < R.g.pre.length := by omega
    refine ⟨?_, ?_⟩
    · have hmem := FitsS_openTele_mem ρ₀ R.g.pre (fun k b hb => by
          have := (hpreS k b hb).1.fvarsBelow; simpa using this) hfit l.1
        (xs.getD l.1 empty) (R.g.pre.getD l.1 default)
        (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl)
        (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hip]; rfl)
      have hv : setFs σ₀ 0 xs l.1 = xs.getD l.1 empty := by
        have := setFs_at xs (σ := σ₀) (i := 0) (k := l.1) (by omega)
        rwa [Nat.zero_add] at this
      rw [hv, ← hget]; exact hmem
    · rw [← hget]; exact genRun_preWD R mC hoffC hg hc ψ hfit hip
  have hdsS : ∀ a ∈ Mj.ds, ConLeche.ScB p₁.nP a := fun a ha => by
    have := hg.ds (genClsOf R.rd c) a (by rw [← hMj] at ha; exact ha)
    exact this
  have hnl : (tyC.instantiateLevelParams cv.levelParams Mj.lvls).fvarLeaves = [] :=
    Expr.fvarLeaves_eq_nil_of_not_hasFvar hcl
  have hfrT : Frame p₁.nP (tyC.instantiateLevelParams cv.levelParams Mj.lvls) :=
    ⟨ConLeche.Expr.WScoped.of_not_hasFvar hcl, hbcl, fun l hl => by
      rw [hnl] at hl; exact absurd hl List.not_mem_nil⟩
  -- the certificates on values, at the prefix
  obtain ⟨-, hpeel⟩ := RulesS.certsF_sound mC (rulesInputsS_of mC hoffC ψ) certsC hfrT
    (fun a ha => ⟨(hdsS a ha).1, (hdsS a ha).2, fun l hl => (hleaf a ha l hl).2.2.2⟩)
    (setFs σ₀ 0 xs) (fun l hl => by rw [hnl] at hl; exact absurd hl List.not_mem_nil) hFv
    (hsem (setFs σ₀ 0 xs) ρ₀).1.1
  have hstrip : ((tyC.instantiateLevelParams cv.levelParams Mj.lvls).stripPis
      Mj.ds.length).isSome = true :=
    RulesS.stripPis_mono (SortTele.stripPis _ _ hST) (by omega)
  have hfitT := RulesS.fitsS_of_peelFit Mj.ds (fun a ha => (hdsS a ha).2) hstrip hpeel
  rw [RulesS.evalTele_fvar_irrel (setFs σ₀ 0 xs) σ₀ _ ρ₀ hcl, hdl] at hfitT
  -- the law
  have hF := famPars_at mC hoffC hdef hrec.hD hrec.hmm hfCm hfamC hul ψ hfitT
  have hψ : Level.assign cv.levelParams (Mj.lvls.map (Level.eval ψ)) = keyLvS D ψ Mj.lvls := by
    unfold keyLvS; rw [hlpsD]
  rw [hψ]
  have hvals : Mj.ds.map (eval mC.M ψ (prefixVal xs) ρ₀) =
      Mj.ds.map (eval mC.M ψ (setFs σ₀ 0 xs) ρ₀) := by
    refine List.map_congr_left fun a ha => eval_congr_σ (d := p₁.nP) (fun l hl => ?_) ρ₀
      (hdsS a ha).1.fvarsBelow
    have := setFs_at xs (σ := σ₀) (i := 0) (k := l) (by omega)
    rw [Nat.zero_add] at this
    rw [this]; rfl
  rw [hvals]
  exact hF

/-! ## 5. The block step from the node lists -/

/-- **The Gen lane's open rows** (`GenOpenS`) from the node lists, the outside classes' liveness
discharged by `genOutParamsLiveOpenS` (under `FamParsDefLawS`). -/
theorem genOpenS_of_nodes (hdef : FamParsDefLawS V) (hnodes : GenNodeListOpenS V) :
    GenOpenS V :=
  genOpenS_of (genOutParamsLiveOpenS hdef) hnodes

/-- **The uniform block install on values** (`blockInstallS_of`) from the node lists. -/
theorem blockInstallS_of_nodes (hdef : FamParsDefLawS V) (hnodes : GenNodeListOpenS V) :
    ∀ {env env₂ : Env} {block : List ConstantInfo} {nPd : Nat}
    {p₀ : ConLeche.BlockShape} (m : EnvModelS V env),
    OffBase env m.M → LfpCover m [] → NatFacts env →
    ConLeche.readBlock nPd block = .ok p₀ →
    (∀ c ∈ block, ConLeche.reservedBasisNames.contains c.name = false) →
    ConLeche.Semantics.BlockRun env block p₀ env₂ → ConLeche.EnvWF env₂ →
    ∃ m' : EnvModelS V env₂, AgreeOn env m.M m'.M ∧ LfpCover m' [] ∧ NatFacts env₂ :=
  blockInstallS_of (genOutParamsLiveOpenS hdef) hnodes

end ConLeche.Model
