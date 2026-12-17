module

public import ConLeche.Kernel.Inductives.BlockInstall
import ConLeche.Verify.Inductives.DirectInv
import ConLeche.Verify.Inductives.UniformOcc
import ConLeche.Verify.InstLevels

public section

/-!
# The check's positivity stage, inverted

`checkBlockPositivity` (`Kernel/Inductives/BlockInstall.lean`) read back
constructor by constructor: the canonical parameters are the head
former's opened telescope, the holes are the members' stored types at
`nP + t`, and every stored constructor went through the ROOT frame
(`nestRoot`: its crest `nestCrest names lps params holes cty` — every
whole member application replaced by its hole, then the parameters
instantiated — inferred at the holes' context — the
typing the monotonicity premises read — and walked, read once into its
derivation by `checkBlockPositivity_deriv`; its monotonicity is
`posD_mono`), after official's uniform-occurrence check (`nestUniform`,
which yields M2′ here, `UniformOcc.lean`), then the fields' universes at the holes.
-/

namespace ConLeche

/-- **A frame's constructor list, run**: one output per constructor, and
every constructor's instantiated type typed at the frame's depth. -/
theorem nestCtors_typed {ops : CheckerOps CheckM} {env : Env} {ctx : NestCtx}
    {rec : Expr → List NestHole → Nat → Nat → Expr → NestState →
      CheckM (NestFieldKind × Expr × NestState)}
    {prog : List NestHole} {hi : Nat} {us : List Level} {ds : List Expr} {names : List Name}
    {holes : List Expr} :
    ∀ {cs : List (ConstantVal × Nat)} {st : NestState} {os : List (List NestFieldKind × Expr)}
      {st' : NestState},
      nestCtors ctx ops env rec prog hi us ds names holes cs st = .ok (os, st') →
      os.length = cs.length ∧ ∀ (j : Nat) (ctor : ConstantVal × Nat), cs[j]? = some ctor →
        ∃ crest ty u, nestCrest names us ds holes
            (ctor.1.type.instantiateLevelParams ctor.1.levelParams us) = some crest ∧
          ops.inferType env hi crest = .ok ty ∧ ops.ensureSort env hi ty = .ok u
:=
  fun {cs st os st'} h => by
    induction cs generalizing st os st' with
    | nil =>
      have ⟨e, _⟩ := Prod.mk.inj (Except.ok.inj h)
      subst os
      exact ⟨rfl, fun _ _ hj => nomatch hj⟩
    | cons cvn cs ih =>
      have ⟨cv, nF⟩ := cvn
      unfold nestCtors at h
      dsimp only at h
      split at h
      case isFalse => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      have ⟨crest, hc, h⟩ := exceptBind_ok h
      have ⟨ty, ht, h⟩ := exceptBind_ok h
      have ⟨u, hu, h⟩ := exceptBind_ok h
      have ⟨⟨ks, nds, cur, state⟩, _, h⟩ := exceptBind_ok h
      dsimp only at h
      split at h
      · exact nomatch h
      split at h
      case isFalse => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      have ⟨⟨rest, state'⟩, hr, h⟩ := exceptBind_ok h
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Except.ok.inj h)
      have ⟨len, all⟩ := ih hr
      refine ⟨congrArg Nat.succ len, fun j ctor hj => ?_⟩
      cases j with
      | zero =>
        obtain rfl := Option.some.inj hj
        exact ⟨crest, ty, u, unwrapOr_ok hc, ht, hu⟩
      | succ j => exact all j ctor hj

/-- **The root frame, run**: every member's constructors through the one
constructor loop at the root key, the state threaded; its output per
member. -/
theorem nestRoot_inv {ops : CheckerOps CheckM} {env : Env} {ctx : NestCtx} {holes : List Expr} :
    ∀ {css : List (List (ConstantVal × Nat))} {st : NestState}
      {outs : List (List (List NestFieldKind × Expr))} {st' : NestState},
      nestRoot ops env ctx holes css st = .ok (outs, st') →
      outs.length = css.length ∧
      ∀ (c : Nat) (cs : List (ConstantVal × Nat)), css[c]? = some cs → ∃ st₀ os st₁,
        nestCtors ctx ops env (fun crest => nestPos ops env ctx (whnfWalkFuel crest)) []
          (ctx.hiAt 0) (ctx.lps.map .param) ctx.params ctx.names holes cs st₀
          = .ok (os, st₁) ∧ outs[c]? = some os
:= fun {css st outs st'} h => by
  induction css generalizing st outs st' with
  | nil =>
    have ⟨e, _⟩ := Prod.mk.inj (Except.ok.inj h)
    subst outs
    exact ⟨rfl, fun _ _ hc => nomatch hc⟩
  | cons cs₀ css ih =>
    unfold nestRoot at h
    have ⟨⟨o, st₁⟩, head, h⟩ := exceptBind_ok h
    have ⟨⟨rest, st₂⟩, tail, h⟩ := exceptBind_ok h
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Except.ok.inj h)
    have ⟨len, all⟩ := ih tail
    refine ⟨congrArg Nat.succ len, fun c cs hc => ?_⟩
    cases c with
    | zero =>
      obtain rfl := Option.some.inj hc
      exact ⟨st, o, st₁, head, rfl⟩
    | succ c => exact all c cs hc

/-- **The fields' universes at the holes at one member**, inverted. -/
theorem checkAbsCtorSorts_inv {ops : CheckerOps CheckM} {env : Env} {ctx : NestCtx} :
    ∀ {cs : List (ConstantVal × Nat)} {os : List (List NestFieldKind × Expr)},
      checkAbsCtorSorts ops env ctx cs os = .ok () →
      ∀ (j : Nat) (ctor : ConstantVal × Nat) (o : List NestFieldKind × Expr), cs[j]? = some ctor →
        os[j]? = some o →
        o.2.allLevelParamsDefined ctx.lps = true ∧
        ∃ xq, openPisAtFvars ctor.2 o.2 (ctx.hiAt 0) = some xq ∧
          checkStructFieldSortsI ops env (Level.isEquiv ctx.sort .zero) false
            ctx.sort (ctx.hiAt 0) xq.1 [] ctor.2 = .ok ()
:= fun {cs os} h j ctor o hj ho => by
  induction j generalizing cs os with
  | zero =>
    cases cs with
    | nil => exact nomatch hj
    | cons c cs =>
      cases os with
      | nil => exact nomatch ho
      | cons v vs =>
        obtain rfl := Option.some.inj hj
        obtain rfl := Option.some.inj ho
        unfold checkAbsCtorSorts at h
        dsimp only at h
        split at h
        case isFalse => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        rename_i good
        have ⟨xq, hxq, h⟩ := exceptBind_ok h
        have ⟨u, sorts, _⟩ := exceptBind_ok h
        cases u
        exact ⟨by simpa using good, xq, unwrapOr_ok hxq, sorts⟩
  | succ j ih =>
    cases cs with
    | nil => exact nomatch hj
    | cons c cs =>
      cases os with
      | nil => exact nomatch ho
      | cons v vs =>
        unfold checkAbsCtorSorts at h
        dsimp only at h
        split at h
        case isFalse => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        have ⟨_, _, h⟩ := exceptBind_ok h
        have ⟨_, _, h⟩ := exceptBind_ok h
        exact ih h hj ho

theorem checkAbsCtorSortsAll_inv {ops : CheckerOps CheckM} {env : Env} {ctx : NestCtx} :
    ∀ {css : List (List (ConstantVal × Nat))} {oss : List (List (List NestFieldKind × Expr))},
      checkAbsCtorSortsAll ops env ctx css oss = .ok () →
      ∀ (c : Nat) (cs : List (ConstantVal × Nat)) (os : List (List NestFieldKind × Expr)),
        css[c]? = some cs → oss[c]? = some os → checkAbsCtorSorts ops env ctx cs os = .ok ()
:= fun {css oss} h c cs os hc ho => by
  induction css generalizing oss c with
  | nil => cases c <;> exact nomatch hc
  | cons cs₀ css ih =>
    cases oss with
    | nil => cases c <;> exact nomatch ho
    | cons os₀ oss =>
      unfold checkAbsCtorSortsAll at h
      have ⟨u, head, tail⟩ := exceptBind_ok h
      cases u
      cases c with
      | zero =>
        obtain rfl := Option.some.inj hc
        obtain rfl := Option.some.inj ho
        exact head
      | succ c => exact ih tail _ hc ho

/-- **The walk's context, inverted** (`blockNestCtx`): the first
former's parameter telescope opened at the canonical variables, the
context at them, its holes. -/
theorem blockNestCtx_inv {p : BlockShape}
    {find? : Name → Option ConstantInfo} {ctx : NestCtx}
    {holes : List Expr}
    (h : blockNestCtx (m := CheckM) p find? = .ok (ctx, holes)) :
    ∃ cvTa0 fvsP rest, p.formers.head? = some cvTa0 ∧
      openPisAtFvars p.nP cvTa0.type 0 = some (fvsP, rest) ∧
      ctx = p.nestCtx fvsP find? ∧ nestHoles ctx = some holes := by
  unfold blockNestCtx at h
  have ⟨cv, hc, h⟩ := exceptBind_ok h
  have ⟨⟨fvs, rest⟩, hp, h⟩ := exceptBind_ok h
  have ⟨hs, hh, h⟩ := exceptBind_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  exact ⟨cv, fvs, rest, unwrapOr_ok hc, unwrapOr_ok hp, rfl, unwrapOr_ok hh⟩

/-- **What an accepting positivity stage establishes**: its outputs' field kinds and normal forms, its
final state. -/
abbrev PositivityRun (ops : CheckerOps CheckM) (env₁ : Env) (find? : Name → Option ConstantInfo)
    (p : BlockShape) (kinds : List (List (List NestFieldKind))) (nfs : List (List Expr))
    (pos : NestState) : Prop :=
  ∃ outs, checkBlockPositivity ops env₁ find? p = .ok (outs, pos) ∧
    kinds = nestOutKinds outs ∧ nfs = outs.map (·.map (·.2))

/-- **The positivity stage, inverted into its parts**: the
walk's context, official's uniform check, the root frame's run (from the
empty state), the fields' universes — and the outputs are its kinds and
normal forms, its final state the stage's. -/
theorem checkBlockPositivity_inv {ops : CheckerOps CheckM} {env₁ : Env}
    {find? : Name → Option ConstantInfo} {p : BlockShape}
    {kinds : List (List (List NestFieldKind))} {nfs : List (List Expr)} {pos : NestState}
    (h : PositivityRun ops env₁ find? p kinds nfs pos) :
    ∃ cvTa0 fvsP rest holes outs, p.formers.head? = some cvTa0 ∧
      openPisAtFvars p.nP cvTa0.type 0 = some (fvsP, rest) ∧
      nestHoles (p.nestCtx fvsP find?) = some holes ∧
      nestUniform (m := CheckM) (p.nestCtx fvsP find?) p.memberCtors = .ok () ∧
      nestRoot ops env₁ (p.nestCtx fvsP find?) holes p.memberCtors {} = .ok (outs, pos) ∧
      checkAbsCtorSortsAll ops env₁ (p.nestCtx fvsP find?) p.memberCtors outs = .ok () ∧
      kinds = outs.map (·.map (·.1)) ∧ nfs = outs.map (·.map (·.2)) := by
  obtain ⟨outs₀, h, rfl, rfl⟩ := h
  unfold checkBlockPositivity at h
  have ⟨⟨ctx, holes⟩, hc, h⟩ := exceptBind_ok h
  have ⟨cv, fvs, rest, hv, hp, eq, hh⟩ := blockNestCtx_inv hc
  subst ctx
  have ⟨u, hu, h⟩ := exceptBind_ok h
  have ⟨⟨outs, st⟩, hr, h⟩ := exceptBind_ok h
  have ⟨v, ha, h⟩ := exceptBind_ok h
  cases u
  cases v
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  exact ⟨cv, fvs, rest, holes, outs, hv, hp, hh, hu, hr, ha, rfl, rfl⟩

/-- The root's instantiation at a constructor of the block's own levels
reads its declared type. -/
theorem rootCrest_eq (ctx : NestCtx) (holes : List Expr) {cv : ConstantVal}
    (hlps : cv.levelParams = ctx.lps) :
    nestCrest ctx.names (ctx.lps.map .param) ctx.params holes
        (cv.type.instantiateLevelParams cv.levelParams (ctx.lps.map .param))
      = nestCrest ctx.names (ctx.lps.map .param) ctx.params holes cv.type := by
  rw [hlps, Expr.instantiateLevelParams_self]

/-- An output list's entry, read by `getD`. -/
theorem outs_getD {α β : Type} [Inhabited β] {outs : List (List α)} {f : α → β} {c j : Nat}
    {os : List α} {o : α} (hc : outs[c]? = some os) (hj : os[j]? = some o) (d : β) :
    ((outs.map (·.map f)).getD c []).getD j d = f o := by
  simp [List.getD_eq_getElem?_getD, hc, hj]

/-- **The check's positivity stage, constructor by constructor**: the
root frame's crest `crest` (at a constructor of the block's own levels:
its whole member applications replaced by the holes, then instantiated at
the canonical parameters) walked to its normal form `tyN` (the run's
output list's entry), the crest typed, the normal form's fields' sorts
and level parameters, M2′ on the canonical crest.  The walk itself is
read once, into its derivation (`checkBlockPositivity_deriv`,
`PosDerivInv.lean`). -/
theorem checkBlockPositivity_inv_gen {ops : CheckerOps CheckM} {env₁ : Env}
    {find? : Name → Option ConstantInfo} {p : BlockShape}
    {kinds : List (List (List NestFieldKind))} {nfs : List (List Expr)} {pos : NestState}
    (h : PositivityRun ops env₁ find? p kinds nfs pos)
    (hlps : ∀ (c : Nat) (cs : List (ConstantVal × Nat)), p.memberCtors[c]? = some cs →
      ∀ ctor ∈ cs, ctor.1.levelParams = p.lps) :
    ∃ cvTa0 fvsP rest holes, p.formers.head? = some cvTa0 ∧
      openPisAtFvars p.nP cvTa0.type 0 = some (fvsP, rest) ∧
      nestHoles (p.nestCtx fvsP find?) = some holes ∧
      ∀ (c : Nat) (cs : List (ConstantVal × Nat)), p.memberCtors[c]? = some cs → ∀ (j : Nat) (ctor : ConstantVal × Nat), cs[j]? = some ctor →
        ∃ crest tyN, nestCrest (p.nestCtx fvsP find?).names (p.lps.map .param) fvsP holes
            ctor.1.type = some crest ∧
          (nfs.getD c []).getD j default = tyN ∧
          (∃ ty u, ops.inferType env₁ ((p.nestCtx fvsP find?).hiAt 0) crest = .ok ty ∧
            ops.ensureSort env₁ ((p.nestCtx fvsP find?).hiAt 0) ty = .ok u) ∧
          tyN.allLevelParamsDefined p.lps = true ∧
          (∃ xq, openPisAtFvars ctor.2 tyN ((p.nestCtx fvsP find?).hiAt 0) = some xq ∧
            checkStructFieldSortsI ops env₁ (Level.isEquiv p.resSort .zero) false
              p.resSort ((p.nestCtx fvsP find?).hiAt 0) xq.1 [] ctor.2 = .ok ()) ∧
          ∃ A, nestCanonCrest (p.nestCtx fvsP find?).names (p.lps.map .param) p.nP
              ctor.1.type = some A ∧
            A.nestOcc (p.nestCtx fvsP find?).names 0 0 = false := by
  obtain ⟨cvTa0, fvsP, rest, holes, outs, hcv', hpq', hh, hU, hr, hA, rfl, rfl⟩ :=
    checkBlockPositivity_inv h
  refine ⟨cvTa0, fvsP, rest, holes, hcv', hpq', hh, fun c cs hc j ctor hj => ?_⟩
  obtain ⟨-, hall⟩ := nestRoot_inv hr
  obtain ⟨st₀, os, st₁, hms, hoc⟩ := hall c cs hc
  obtain ⟨hlen, htyped⟩ := nestCtors_typed hms
  obtain ⟨crest, ty, u, hcrest, hty, hsort⟩ := htyped j ctor hj
  have hl := hlps c cs hc ctor (List.mem_of_getElem? hj)
  rw [rootCrest_eq _ _ hl] at hcrest
  obtain ⟨o, hoj⟩ : ∃ o, os[j]? = some o :=
    ⟨_, List.getElem?_eq_getElem (by rw [hlen]; exact (List.getElem?_eq_some_iff.mp hj).1)⟩
  obtain ⟨A, hA', hocc⟩ := nestRootCanon_nestOcc_zero
    (nestUniform_inv hU cs (List.mem_of_getElem? hc) ctor (List.mem_of_getElem? hj))
  rw [nestRootCanon, hl] at hA'
  change nestCanonCrest _ (p.lps.map .param) _ (ctor.1.type.instantiateLevelParams p.lps
    (p.lps.map .param)) = some A at hA'
  rw [Expr.instantiateLevelParams_self] at hA'
  obtain ⟨hlp, xq, hxq, hsorts⟩ :=
    checkAbsCtorSorts_inv (checkAbsCtorSortsAll_inv hA c cs os hc hoc) j ctor o hj hoj
  exact ⟨crest, o.2, hcrest, outs_getD hoc hoj default, ⟨ty, u, hty, hsort⟩, hlp,
    ⟨xq, hxq, hsorts⟩, A, hA', hocc⟩

end ConLeche
