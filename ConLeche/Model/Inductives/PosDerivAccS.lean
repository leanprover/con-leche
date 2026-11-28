module

public import ConLeche.Model.Inductives.PosOccS
public import ConLeche.Model.RulesS.Motive
public import ConLeche.Verify.Inductives.PosDeriv
import ConLeche.Verify.Rules.Bridge
import ConLeche.Semantics.EvalKit

public section

/-!
# The positivity derivation is accessible in the holes, on values (task NOTERM, L5 Cont/Pos)

The value form of `PosDerivAcc.lean`'s induction (`posD_acc`, `memberCtorD_acc`): every judgment
of a positivity derivation `PosD` reads accessibly in the holes, by induction on the
derivation, never on the run.  Readings are `evalF M φ e` over LEVEL-indexed frames
(`NestPosAccS.lean`, `Semantics/Inductives/HoleAccS.lean`), so:

* the context `Δa`, `Sat`, `CtxOkP` and the reading premise go: a field's frames are a set `P`
  of free-variable valuations at which the subject's leaves are placed and the subject is a graded
  type (`FrameDomS`, the old `CtxOkP ∧ denote … = some ea ∧ GradedTy`);
* under a binder opened at level `d` the frames are `underDom P d A` and the relation
  `R.underBoth d A` (`FrameDomS.open`, `HoleRelAS.underBoth`): no position shifts, so the old
  `shiftQ`/`liftM`/`HoleRelA.drop` bookkeeping goes;
* the whnf step is the value-level reduction soundness (`RedSoundS`, L3's `RulesS.red_sound`)
  read at graded types (never the point), `whnf_stepS`;
* the two inductive steps the Nest lane left: the Π domain's reading is hole-free
  (`constOnF_of_nestOcc`) and the Π bound's mention bookkeeping (`invOnF_forallE_dom`,
  `mentPS_forallE_body`), both in `PosOccS.lean`.

**The containers are an interface** (`ContAccKitS`): the judgments only containers reach
(`ctors`, `frame`, `seed`) are read by the kit's predicates, and the kit's steps prove the
container rules (`contNew`, `contHit`) and the frame rules from the induction hypotheses, the
way `PosDerivAcc.lean` calls `contNew_accD`, `keyAcc_of_frameD`/`contHit_acc` and
`frame_accD`/`frameIterAcc` (`ContAcc*.lean`).  `ContAccKitS.flat` is the kit of a block with
no container field (its `ok` is `False`: a flat field never meets a container rule, and the
container premise `ContOk` is read only at a non-flat kind, as before).

The root: `memberCtorD_accS` — a member constructor's walked telescope is `PiAccThenS` along a
root hole relation, its result's indices hole-free (`ResultIdxConstS`).  At the datum's
accessibility relation (`LfpDatumS.holeRelAS_accRel`) this is, through
`teleAccF_of_piAccThenS`, the `htele` input of `LfpDatumS.fitAcc_of_teleAccF` (Block's
`hfitAcc`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level ConstantVal CheckM NestCtx NestKey NestHole NestFieldKind PosD
  PosJ PosTree pureOps ρ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## The vocabulary -/

section Vocab

variable (M : Name → List Nat → V) (φ : Name → Nat)

/-- **The reduction soundness the whnf step reads** (L3's `RulesS.red_sound` at the model). -/
@[expose] def RedSoundS (env : Env) : Prop :=
  ∀ {d : Nat} {e e' : Expr}, ConLeche.Rules.Red env d e e' → RulesS.RedSem M φ d e e'

/-- **The frames of a walked subject**: its leaves placed, it a graded type. -/
@[expose] def FrameDomS (P : (Nat → V) → Prop) (e : Expr) : Prop :=
  ∀ σ, P σ → FvarsOk M φ σ e ∧ WellDenotedTy M φ σ ρ₀ e

/-- **What a field proves of its OUTPUT** (the old `OutOk`): scoped, bvar-closed, hole-free at
an ordinary kind, and reading as the input at the frames. -/
@[expose] def OutOkS (ctx : NestCtx) (prog : List NestHole) (dep : Nat) (P : (Nat → V) → Prop)
    (k : NestFieldKind) (nf e : Expr) : Prop :=
  nf.looseBVarsBounded 0 = true ∧ Expr.WScoped dep nf ∧
  (k = .ordinary → nf.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) ∧
  ∀ σ, P σ → evalF M φ nf σ = evalF M φ e σ

/-- **The walked fields' outputs, field by field** (the old `OutTele`), each under the earlier
input domains opened at their levels. -/
@[expose] def OutTeleS (ctx : NestCtx) (prog : List NestHole) :
    List NestFieldKind → List Expr → Nat → ((Nat → V) → Prop) → Expr → Prop
  | [], [], _, _, _ => True
  | k :: ks, nd :: nds, d, P, .forallE A B =>
    OutOkS M φ ctx prog d P k nd A ∧
      OutTeleS ctx prog ks nds (d + 1) (underDom P d (evalF M φ A)) (B.instantiate1 (.fvar d A))
  | _, _, _, _, _ => False

/-- **What a telescope walk leaves at its result** (the old `ResultAt`): the opened rest is the
result, the relation agrees off the holes, the result is scoped at its depth. -/
@[expose] def ResultAtS (ctx : NestCtx) (prog : List NestHole) (D : Nat) (res : Expr) :
    FrameRelS V → Expr → Prop :=
  fun R r => r = res ∧ R.AgreesOff (fun l => ctx.nP ≤ l ∧ l < ctx.hiAt prog.length) ∧
    Expr.WScoped D res

/-- **A member constructor's result** (the old `ResultIdxConst`): a variable applied to
arguments whose readings are hole-free. -/
@[expose] def ResultIdxConstS (R : FrameRelS V) (r : Expr) : Prop :=
  (∃ i ty, r.getAppFn = .fvar i ty) ∧ ∀ x ∈ r.getAppArgs, ConstOnF R (evalF M φ x)

variable (w : Nat) (ctx : NestCtx)

/-- **What a field derivation proves** (the old `AccJ` at `field`). -/
@[expose] def FieldAccS (ok : Prop) (prog : List NestHole) (dep : Nat) (e : Expr)
    (k : NestFieldKind) (nf : Expr) : Prop :=
  (k.flat = false → ok) → ctx.hiAt prog.length ≤ dep → Frame dep e →
  ∀ {P : (Nat → V) → Prop} {R : FrameRelS V}, FrameDomS M φ P e → HoleRelAS w ctx prog P R →
    AccConclS w ctx prog nf R (evalF M φ e) ∧ OutMentS dep e nf ∧
      OutOkS M φ ctx prog dep P k nf e

/-- **What a telescope derivation proves** (the old `AccJ` at `tele`). -/
@[expose] def TeleAccJS (ok : Prop) (prog : List NestHole) (base nF j : Nat) (cur : Expr)
    (ks : List NestFieldKind) (nds : List Expr) (res : Expr) : Prop :=
  ((∃ k ∈ ks, k.flat = false) → ok) → ctx.hiAt prog.length ≤ base + j →
  Frame (base + j) cur →
  ∀ {P : (Nat → V) → Prop} {R : FrameRelS V}, FrameDomS M φ P cur → HoleRelAS w ctx prog P R →
    PiAccThenS M φ w ctx prog (ResultAtS ctx prog (base + j + nF) res) nF (base + j) nds R cur ∧
      OutTeleS M φ ctx prog ks nds (base + j) P cur

end Vocab

/-! ## The container interface -/

/-- **The container kit** (see the module docstring): what the container rules and the
judgments only containers reach prove, from their induction hypotheses.  `ok` is the container
premise (the old `ContOk`: coverage and the walk context's sort at the level), read at a
non-flat kind only. -/
structure ContAccKitS (M : Name → List Nat → V) (φ : Name → Nat) (w : Nat) (ctx : NestCtx)
    (env : Env) where
  ok : Prop
  frameJ : List NestHole → List Level → List Expr → List (Name × Expr) → Prop
  ctorsJ : List NestHole → Nat → List Level → List Expr → List Name → List Expr →
    List (ConstantVal × Nat) → Prop
  seedJ : NestKey → Prop
  /-- a container instance whose frame is derived here, at its (whnf-reduced) subject -/
  contNew : ∀ {prog : List NestHole} {dep : Nat} {wt : Expr} {n : Name} {us : List Level}
      {L : List (ConstantVal × Nat)} {nPc nI : Nat} {cty : Expr} {grp : List (Name × Expr)}
      {ts : List PosTree},
    wt.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true →
    wt.getAppFn = .const n us → ctx.names.contains n = false →
    ConLeche.nestContainer ctx n = some (nPc, L) → wt.getAppArgs.length = nPc + nI →
    n ≠ ConLeche.quotName →
    (∀ x ∈ wt.getAppArgs.drop nPc, x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) →
    (∀ x ∈ wt.getAppArgs.take nPc, x.bvarB = 0 ∧ x.fvarB ≤ ctx.hiAt prog.length) →
    (∀ x ∈ wt.getAppArgs.take nPc, Expr.WScoped (ctx.hiAt prog.length) x) →
    ConLeche.nestInstType (m := CheckM) ctx (pureOps .verified) env (ctx.hiAt prog.length)
      ⟨n, us, wt.getAppArgs.take nPc⟩ = .ok (nI, cty) →
    grp.head? = some (n, cty) → ConLeche.ProgScoped ctx prog →
    PosD (pureOps .verified) env ctx (.frame prog us (wt.getAppArgs.take nPc) grp) ts →
    frameJ prog us (wt.getAppArgs.take nPc) grp → ok →
    ctx.hiAt prog.length ≤ dep → Frame dep wt →
    ∀ {P : (Nat → V) → Prop} {R : FrameRelS V}, FrameDomS M φ P wt → HoleRelAS w ctx prog P R →
      AccConclS w ctx prog wt R (evalF M φ wt)
  /-- a container instance whose frame is derived at the empty frame stack (a cache hit) -/
  contHit : ∀ {prog : List NestHole} {dep : Nat} {wt : Expr} {n : Name} {us : List Level}
      {L : List (ConstantVal × Nat)} {nPc nI : Nat} {cty : Expr} {grp : List (Name × Expr)}
      {ts : List PosTree},
    wt.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true →
    wt.getAppFn = .const n us → ctx.names.contains n = false →
    ConLeche.nestContainer ctx n = some (nPc, L) → wt.getAppArgs.length = nPc + nI →
    n ≠ ConLeche.quotName →
    (∀ x ∈ wt.getAppArgs.drop nPc, x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) →
    (∀ x ∈ wt.getAppArgs.take nPc, x.bvarB = 0 ∧ x.fvarB ≤ ctx.hiAt 0) →
    (∀ x ∈ wt.getAppArgs.take nPc, Expr.WScoped (ctx.hiAt 0) x) →
    ConLeche.nestInstType (m := CheckM) ctx (pureOps .verified) env (ctx.hiAt prog.length)
      ⟨n, us, wt.getAppArgs.take nPc⟩ = .ok (nI, cty) →
    n ∈ grp.map (·.1) →
    PosD (pureOps .verified) env ctx (.frame [] us (wt.getAppArgs.take nPc) grp) ts →
    frameJ [] us (wt.getAppArgs.take nPc) grp → ok →
    ctx.hiAt prog.length ≤ dep → Frame dep wt →
    ∀ {P : (Nat → V) → Prop} {R : FrameRelS V}, FrameDomS M φ P wt → HoleRelAS w ctx prog P R →
      AccConclS w ctx prog wt R (evalF M φ wt)
  /-- a container frame, from its walked constructors -/
  frame : ∀ {prog : List NestHole} {us : List Level} {ds : List Expr} {grp : List (Name × Expr)}
      {ctors : List (ConstantVal × Nat)} {ts : List PosTree},
    grp ≠ [] →
    (ctx.names.contains (grp.headD default).1 = false ∧
      (grp.headD default).1 ≠ ConLeche.quotName) →
    (∃ L, ConLeche.nestContainer ctx (grp.headD default).1 = some (ds.length, L)) →
    (grp.map (·.1)).Nodup →
    (∀ p ∈ grp, ∃ nI, ConLeche.nestInstType (m := CheckM) ctx (pureOps .verified) env
      (ctx.hiAt prog.length) ⟨p.1, us, ds⟩ = .ok (nI, p.2)) →
    (∀ p ∈ grp.tail, (ConLeche.nestBlockOf ctx (grp.headD default).1).contains p.1 = true) →
    grp.map (·.1) = (grp.headD default).1 :: ConLeche.nestFrameMates ctx (grp.headD default).1 →
    ConLeche.groupCtors ctx ds.length (grp.map (·.1)) = some ctors →
    (∀ p ∈ grp, ConLeche.familyKeyCheck (pureOps .verified) env ctx.find?
      (ctx.hiAt prog.length) p.1 us ds = .ok ()) →
    PosD (pureOps .verified) env ctx
      (.ctors ((ConLeche.grpNews us ds (ctx.hiAt prog.length) grp).reverse ++ prog)
        (ctx.hiAt prog.length + grp.length) us ds (grp.map (·.1))
        (ConLeche.grpHoles (ctx.hiAt prog.length) grp) ctors) ts →
    ctorsJ ((ConLeche.grpNews us ds (ctx.hiAt prog.length) grp).reverse ++ prog)
      (ctx.hiAt prog.length + grp.length) us ds (grp.map (·.1))
      (ConLeche.grpHoles (ctx.hiAt prog.length) grp) ctors →
    frameJ prog us ds grp
  ctorsNil : ∀ {prog : List NestHole} {hi : Nat} {us : List Level} {ds : List Expr}
      {names : List Name} {holes : List Expr}, ctorsJ prog hi us ds names holes []
  /-- one frame constructor, from its telescope's conclusion -/
  ctorsCons : ∀ {prog : List NestHole} {hi : Nat} {us : List Level} {ds : List Expr}
      {names : List Name} {holes : List Expr} {cv : ConstantVal} {nF : Nat}
      {cs : List (ConstantVal × Nat)} {crest ty : Expr} {sv : Level} {ks : List NestFieldKind}
      {nds : List Expr} {cur : Expr} {ts ts' : List PosTree},
    ConLeche.Name.nodup cv.levelParams = true →
    ConLeche.nestCrest names us ds holes (cv.type.instantiateLevelParams cv.levelParams us)
      = some crest →
    (pureOps .verified).inferType env hi crest = .ok ty →
    (pureOps .verified).ensureSort env hi ty = .ok sv →
    PosD (pureOps .verified) env ctx (.tele prog hi nF 0 crest ks nds cur) ts →
    ((List.range nF).any fun i => ks.getD i .ordinary != .ordinary &&
      ConLeche.structUsedLater (ConLeche.closeTelescope nds hi cur) 0 i) = false →
    ConLeche.nestResHead cur = true →
    cur.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP hi) = true →
    PosD (pureOps .verified) env ctx (.ctors prog hi us ds names holes cs) ts' →
    TeleAccJS M φ w ctx ok prog hi nF 0 crest ks nds cur →
    ctorsJ prog hi us ds names holes cs →
    ctorsJ prog hi us ds names holes ((cv, nF) :: cs)
  /-- a seed's frame -/
  seed : ∀ {n : Name} {us : List Level} {ds : List Expr} {L : List (ConstantVal × Nat)}
      {grp : List (Name × Expr)} {ts : List PosTree},
    ctx.names.contains n = false → n ≠ ConLeche.quotName →
    ConLeche.nestContainer ctx n = some (ds.length, L) →
    (∀ x ∈ ds, x.bvarB = 0 ∧ x.fvarB ≤ ctx.hiAt 0) →
    (∀ x ∈ ds, Expr.WScoped (ctx.hiAt 0) x) → (∀ x ∈ ds, ConLeche.SeedLeaves ctx x) →
    n ∈ grp.map (·.1) →
    PosD (pureOps .verified) env ctx (.frame [] us ds grp) ts →
    frameJ [] us ds grp → seedJ ⟨n, us, ds⟩

/-- **The kit of a block with no container field**: no container rule is reached (`ok` is
`False`), the container judgments prove nothing. -/
def ContAccKitS.flat (M : Name → List Nat → V) (φ : Name → Nat) (w : Nat) (ctx : NestCtx)
    (env : Env) : ContAccKitS M φ w ctx env where
  ok := False
  frameJ _ _ _ _ := True
  ctorsJ _ _ _ _ _ _ _ := True
  seedJ _ := True
  contNew := by intros; contradiction
  contHit := by intros; contradiction
  frame := by intros; trivial
  ctorsNil := trivial
  ctorsCons := by intros; trivial
  seed := by intros; trivial

/-- **What a derivation proves** (the old `AccJ`). -/
@[expose] def AccJS {M : Name → List Nat → V} {φ : Name → Nat} {w : Nat} {ctx : NestCtx}
    {env : Env} (K : ContAccKitS M φ w ctx env) : PosJ → Prop
  | .field prog dep _ e k nf => FieldAccS M φ w ctx K.ok prog dep e k nf
  | .tele prog base nF j cur ks nds res => TeleAccJS M φ w ctx K.ok prog base nF j cur ks nds res
  | .ctors prog hi us ds names holes cs => K.ctorsJ prog hi us ds names holes cs
  | .frame prog us ds grp => K.frameJ prog us ds grp
  | .seed key => K.seedJ key

/-! ## The steps -/

section Steps

variable {M : Name → List Nat → V} {φ : Name → Nat}

/-- **The whnf step**: the reduct is framed, adds no leaf, and at every frame of the subject is
a graded type of the same value (a type is never the point). -/
theorem whnf_stepS {env : Env} (hred : RedSoundS M φ env) {dep : Nat} {e wt : Expr}
    (hw : (pureOps .verified).whnf env dep e = .ok wt) (hfr : Frame dep e)
    {P : (Nat → V) → Prop} (hP : FrameDomS M φ P e) :
    Frame dep wt ∧ LeavesSub wt e ∧ FrameDomS M φ P wt ∧
      ∀ σ, P σ → evalF M φ e σ = evalF M φ wt σ := by
  have hw' : ConLeche.whnf .verified false env dep e = .ok wt := hw
  obtain ⟨hfw, hsub, hs⟩ := hred (ConLeche.Rules.whnf_bridge hw') hfr
  have h : ∀ σ, P σ → WellDenoted M φ σ ρ₀ wt ∧ eval M φ σ ρ₀ e = eval M φ σ ρ₀ wt :=
    fun σ hσ => hs σ (hP σ hσ).1 (hP σ hσ).2.1 (hP σ hσ).2.2.ne_pt
  refine ⟨hfw, hsub, fun σ hσ => ⟨(hP σ hσ).1.of_subset hsub, (h σ hσ).1, ?_⟩,
    fun σ hσ => (h σ hσ).2⟩
  rw [← (h σ hσ).2]
  exact (hP σ hσ).2.2

/-- **Opening a Π's body at level `dep`**: the frames under the binder are the body's, and the
domain's frames are the Π's. -/
theorem FrameDomS.open {P : (Nat → V) → Prop} {dep : Nat} {a b : Expr}
    (hfr : Frame dep (.forallE a b)) (hP : FrameDomS M φ P (.forallE a b)) :
    FrameDomS M φ (underDom P dep (evalF M φ a)) (b.instantiate1 (.fvar dep a)) ∧
      FrameDomS M φ P a := by
  obtain ⟨hfa, hwb, -, -, hsa, hsb⟩ := RulesS.Frame.binder (Or.inr rfl) hfr
  have hfb := hwb.fvarsBelow
  refine ⟨?_, fun σ hσ => ⟨(hP σ hσ).1.of_subset hsa, (WD_forallE_hoist (hP σ hσ).2.1).1⟩⟩
  rintro _ ⟨σ, x, rfl, hσ, hx⟩
  obtain ⟨hTa, hTb⟩ := WD_forallE_hoist (hP σ hσ).2.1
  refine ⟨FvarsOk.open ((hP σ hσ).1.of_subset hsa) ((hP σ hσ).1.of_subset hsb) hfa.1 hwb hx hTa,
    ?_⟩
  have := hTb x hx
  exact ⟨(WD_open hfb x ρ₀).mpr this.1, by rw [eval_open hfb]; exact this.2⟩

/-- A field's conclusion moves along an equation of readings on the relation's frames. -/
theorem AccConclS.of_eqOn {w : Nat} {ctx : NestCtx} {prog : List NestHole} {nf : Expr}
    {R : FrameRelS V} {P : (Nat → V) → Prop} (hdom : ∀ σ σ', R σ σ' → P σ ∧ P σ')
    {a b : (Nat → V) → V} (heq : ∀ σ, P σ → a σ = b σ) (h : AccConclS w ctx prog nf R b) :
    AccConclS w ctx prog nf R a := by
  obtain ⟨hpt, A, hA, hsz, hinv⟩ := h
  exact ⟨fun hw => PtOnF.of_eqOn hdom heq (hpt hw), A, AccOnF.of_eqOn hdom heq hA, hsz, hinv⟩

/-- **A variable applied to arguments reads as a hole application.** -/
theorem evalF_mkAppN_fvar (i : Nat) (ty : Expr) (args : List Expr) :
    evalF M φ (Expr.mkAppN (.fvar i ty) args) = holeAppF i (args.map (evalF M φ)) := by
  funext σ
  simp only [evalF, holeAppF, eval_mkAppN_appList, eval_fvar, List.map_map]
  rfl

/-- **A hole at its full arity, at hole-free arguments** (the `hole` and `frameHole` rules, at
the reduct). -/
theorem accConclS_hole {w : Nat} {ctx : NestCtx} {prog : List NestHole} {P : (Nat → V) → Prop}
    {R : FrameRelS V} (hR : HoleRelAS w ctx prog P R) {wt : Expr} {i : Nat} {ty : Expr}
    (hfn : wt.getAppFn = .fvar i ty)
    (hfree : ∀ x ∈ wt.getAppArgs, x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false)
    (hQ : HoleQS ctx prog i wt.getAppArgs.length) :
    AccConclS w ctx prog wt R (evalF M φ wt) := by
  have hspine := Expr.mkAppN_getApp wt
  rw [hfn] at hspine
  have hrd : evalF M φ wt = holeAppF i (wt.getAppArgs.map (evalF M φ)) := by
    rw [← evalF_mkAppN_fvar, hspine]
  have hcs : ∀ e ∈ wt.getAppArgs.map (evalF M φ), ConstOnF R e := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    exact constOnF_of_nestOcc hR.agree (hfree x hx)
  have hQ' : HoleQS ctx prog i (wt.getAppArgs.map (evalF M φ)).length := by
    rw [List.length_map]; exact hQ
  rw [hrd]
  exact ⟨fun hw => PtOnF.holeApp (hR.ptFree hw) hQ', _, AccOnF.holeApp hQ' hcs,
    SizeOnF.const (unitSet_mem_tg w), InvOnF.const _ _⟩

variable {w : Nat} {ctx : NestCtx}

theorem PiAccThenS.mono {prog : List NestHole} {Qf Qf' : FrameRelS V → Expr → Prop}
    (hQ : ∀ R r, Qf R r → Qf' R r) :
    ∀ (n d : Nat) (nds : List Expr) (R : FrameRelS V) (r : Expr),
      PiAccThenS M φ w ctx prog Qf n d nds R r → PiAccThenS M φ w ctx prog Qf' n d nds R r
  | 0, _, _, R, r, h => hQ R r h
  | n + 1, d, _ :: nds, _, .forallE _ _, h => ⟨h.1, PiAccThenS.mono hQ n (d + 1) nds _ _ h.2⟩
  | _ + 1, _, [], _, .forallE _ _, h => h.elim
  | _ + 1, _, _, _, .bvar _, h | _ + 1, _, _, _, .fvar _ _, h
  | _ + 1, _, _, _, .sort _, h | _ + 1, _, _, _, .const _ _, h
  | _ + 1, _, _, _, .app _ _, h | _ + 1, _, _, _, .lam _ _, h
  | _ + 1, _, _, _, .letE _ _ _, h | _ + 1, _, _, _, .lit _, h
  | _ + 1, _, _, _, .proj _ _ _, h => by cases ‹List Expr› <;> exact h.elim

end Steps

/-! ## THE INDUCTION -/

set_option maxHeartbeats 800000 in
-- the twelve rule cases of one `induction`, each unfolding the motive's definitions
/-- **THE DERIVATION IS ACCESSIBLE** (the old `posD_acc`, on values): every judgment of a
positivity derivation reads accessibly in the holes, by induction on the derivation, the
container cases by the kit. -/
theorem posD_accS {M : Name → List Nat → V} {φ : Name → Nat} {w : Nat} {ctx : NestCtx}
    {env : Env} (K : ContAccKitS M φ w ctx env) (hred : RedSoundS M φ env) :
    ∀ {j : PosJ} {ts : List PosTree}, PosD (pureOps .verified) env ctx j ts → AccJS K j := by
  intro j ts h
  induction h with
  | @const prog dep kb e wt hw hocc =>
    intro _ hhi hfr P R hP hR
    obtain ⟨hfw, hsub, -, heq⟩ := whnf_stepS hred hw hfr hP
    have hco : ConstOnF R (evalF M φ wt) := constOnF_of_nestOcc hR.agree hocc
    refine ⟨AccConclS.of_eqOn hR.dom heq ⟨fun _ => hco.ptOnF, _, hco.accOnF,
      SizeOnF.const (empty_mem_tg w), InvOnF.const _ _⟩, ?_, ?_⟩
    · split
      · exact (outMentS_self dep wt).trans hsub
      · exact outMentS_self dep e
    · split
      · exact ⟨hfw.2.1, hfw.1, fun _ => hocc, fun σ hσ => (heq σ hσ).symm⟩
      · rename_i hne
        exact ⟨hfr.2.1, hfr.1, fun _ => by simpa using hne, fun _ _ => rfl⟩
  | @pi prog dep kb e a b k nb ts hw hocc ha hb ihb =>
    intro hcovk hhi hfr P R hP hR
    obtain ⟨hfw, hsub, hPw, heq⟩ := whnf_stepS hred hw hfr hP
    obtain ⟨hPb, -⟩ := FrameDomS.open hfw hPw
    obtain ⟨hfa, hwb, hbb, hLb, -, -⟩ := RulesS.Frame.binder (Or.inr rfl) hfw
    obtain ⟨⟨hTRb, Ab, hAb, hszb, hinvb⟩, houtb, hokb⟩ :=
      ihb hcovk (by omega) (RulesS.Frame.open hfa hwb hbb hLb) hPb
        (hR.underBoth hhi (evalF M φ a))
    have hA : ConstOnF R (evalF M φ a) := constOnF_of_nestOcc hR.agree ha
    have hT : FibTyOnF R dep (evalF M φ a) (evalF M φ (b.instantiate1 (.fvar dep a))) :=
      fun σ σ' hr => ⟨fun x hx => (hPb _ ⟨σ, x, rfl, (hR.dom σ σ' hr).1, hx⟩).2.2,
        fun x hx => (hPb _ ⟨σ', x, rfl, (hR.dom σ σ' hr).2, hx⟩).2.2⟩
    have hQd : ∀ i n, HoleQS ctx prog i n → i ≠ dep := fun i n hq => by
      have := holeQS_lt hq; omega
    have hpi : evalF M φ (.forallE a b) =
        piF dep (evalF M φ a) (evalF M φ (b.instantiate1 (.fvar dep a))) :=
      evalF_forallE hwb.fvarsBelow
    refine ⟨AccConclS.of_eqOn hR.dom heq ?_, (OutMentS.forallE houtb).trans hsub, ?_⟩
    · rw [hpi]
      exact ⟨fun hw => PtOnF.pi hA hT (hTRb hw), _, AccOnF.pi hQd hA hAb hT hTRb,
        SizeOnF.pi hA hszb,
        InvOnF.pi (invOnF_forallE_dom ha) (hinvb.mono fun l hl => mentPS_forallE_body l hl)⟩
    · obtain ⟨hnbB, hnbW, hnbO, hnbr⟩ := hokb
      refine ⟨?_, ?_, fun hk => ?_, fun σ hσ => ?_⟩
      · simp only [Expr.looseBVarsBounded, Bool.and_eq_true]
        exact ⟨hfa.2.1, ConLeche.looseBVarsBounded_abstract1 nb 0 hnbB⟩
      · simp only [Expr.WScoped]
        exact ⟨hfa.1, ConLeche.WScoped.abstract1 0 hnbW⟩
      · simp only [ConLeche.Expr.nestOcc, ha, Bool.false_or]
        rw [nestOcc_abstract1 (by omega) nb 0]
        exact hnbO hk
      · rw [heq σ hσ, hpi]
        simp only [evalF, piF, eval_forallE]
        refine piV_congr fun x hx => ?_
        rw [eval_abstract1' hnbB hnbW]
        exact hnbr _ ⟨σ, x, rfl, hσ, hx⟩
  | @hole prog dep kb e wt i ty hw hocc hfn hlo hhi' hlen hfree =>
    intro _ hhi hfr P R hP hR
    obtain ⟨hfw, hsub, -, heq⟩ := whnf_stepS hred hw hfr hP
    have hQ : HoleQS ctx prog i wt.getAppArgs.length := by
      refine Or.inl ⟨i - ctx.nP, ?_, by omega, hlen⟩
      simp only [NestCtx.hiAt] at hhi'; omega
    refine ⟨AccConclS.of_eqOn hR.dom heq (accConclS_hole hR hfn hfree hQ),
      (outMentS_self dep wt).trans hsub, hfw.2.1, hfw.1, fun hk => ?_,
      fun σ hσ => (heq σ hσ).symm⟩
    split at hk <;> cases hk
  | @frameHole prog dep kb e wt i ty h hw hocc hfn hlo hhi' hk hfree har =>
    intro _ hhi hfr P R hP hR
    obtain ⟨hfw, hsub, -, heq⟩ := whnf_stepS hred hw hfr hP
    have hQ : HoleQS ctx prog i wt.getAppArgs.length :=
      Or.inr ⟨i - ctx.hiAt 0, h, hk, by omega, har⟩
    exact ⟨AccConclS.of_eqOn hR.dom heq (accConclS_hole hR hfn hfree hQ),
      (outMentS_self dep wt).trans hsub, hfw.2.1, hfw.1, nofun, fun σ hσ => (heq σ hσ).symm⟩
  | @contNew prog dep kb e wt n us L nPc nI cty grp ts hw hocc hfn hnm hC hlen hquot hidx hds
      hdsw hnI hhead hsc hfrD ihf =>
    intro hcovk hhi hfr P R hP hR
    obtain ⟨hfw, hsub, hPw, heq⟩ := whnf_stepS hred hw hfr hP
    have hc := K.contNew hocc hfn hnm hC hlen hquot hidx hds hdsw hnI hhead hsc hfrD ihf
      (hcovk rfl) hhi hfw hPw hR
    exact ⟨AccConclS.of_eqOn hR.dom heq hc, (outMentS_self dep wt).trans hsub, hfw.2.1, hfw.1,
      nofun, fun σ hσ => (heq σ hσ).symm⟩
  | @contHit prog dep kb e wt n us L nPc nI cty grp ts hw hocc hfn hnm hC hlen hquot hidx hds
      hdsw hnI hmem hfrD ihf =>
    intro hcovk hhi hfr P R hP hR
    obtain ⟨hfw, hsub, hPw, heq⟩ := whnf_stepS hred hw hfr hP
    have hc := K.contHit hocc hfn hnm hC hlen hquot hidx hds hdsw hnI hmem hfrD ihf
      (hcovk rfl) hhi hfw hPw hR
    exact ⟨AccConclS.of_eqOn hR.dom heq hc, (outMentS_self dep wt).trans hsub, hfw.2.1, hfw.1,
      nofun, fun σ hσ => (heq σ hσ).symm⟩
  | @frame prog us ds grp ctors ts hne hhd hhdC hnd hinst hblk hgrp hctors hkty hwalk ih =>
    exact K.frame hne hhd hhdC hnd hinst hblk hgrp hctors hkty hwalk ih
  | ctorsNil => exact K.ctorsNil
  | @ctorsCons prog hi us ds names holes cv nF cs crest ty sv ks nds cur ts ts' hnd hcrest hty
      hsort htele hu4 hres hidx hrest ihtele ihrest =>
    exact K.ctorsCons hnd hcrest hty hsort htele hu4 hres hidx hrest ihtele ihrest
  | teleNil =>
    intro _ _ hfr P R _ hR
    exact ⟨⟨rfl, hR.agree, hfr.1⟩, trivial⟩
  | @teleCons prog base nF j a b k nd ks nds res ts ts' ha hb iha ihb =>
    intro hcovk hhi hfr P R hP hR
    obtain ⟨hPb, hPa⟩ := FrameDomS.open hfr hP
    obtain ⟨hfa, hwb, hbb, hLb, -, -⟩ := RulesS.Frame.binder (Or.inr rfl) hfr
    obtain ⟨⟨-, Af, hAf, hszf, hinvf⟩, -, hokf⟩ :=
      iha (fun hk => hcovk ⟨k, List.mem_cons_self, hk⟩) hhi hfa hPa hR
    have hfr' := RulesS.Frame.open hfa hwb hbb hLb
    rw [show base + j + 1 = base + (j + 1) by omega] at hfr'
    obtain ⟨hPi, hO⟩ := ihb (fun ⟨k', hk', hkf⟩ => hcovk ⟨k', List.mem_cons_of_mem _ hk', hkf⟩)
      (by omega) hfr' hPb (hR.underBoth hhi (evalF M φ a))
    rw [show base + (j + 1) + nF = base + j + (nF + 1) by omega,
      show base + (j + 1) = base + j + 1 by omega] at hPi
    rw [show base + (j + 1) = base + j + 1 by omega] at hO
    exact ⟨⟨⟨Af, hAf, hszf, hinvf⟩, hPi⟩, hokf, hO⟩
  | @seed n us ds L grp ts hnm hquot hC hds hdsw hleaf hmem hfr ih =>
    exact K.seed hnm hquot hC hds hdsw hleaf hmem hfr ih

/-! ## The member constructor -/

/-- **A derived member constructor is accessible** (the old `memberCtorD_acc`): its telescope's
derivation at no frames, read along a root hole relation at frames where the crest is a placed,
graded type: every field accessible under the earlier ones, each bound reading only its field's
output's non-hole levels and the parameters, the result's indices hole-free — the kit's `ok`
needed only when some field's kind is not flat. -/
theorem memberCtorD_accS {M : Name → List Nat → V} {φ : Name → Nat} {w : Nat} {ctx : NestCtx}
    {env : Env} (K : ContAccKitS M φ w ctx env) (hred : RedSoundS M φ env) {nF : Nat}
    {crest cur : Expr} {ks : List NestFieldKind} {nds : List Expr} {ts : List PosTree}
    (htele : PosD (pureOps .verified) env ctx (.tele [] (ctx.hiAt 0) nF 0 crest ks nds cur) ts)
    (hhead : ConLeche.nestResHead cur = true)
    (hok : cur.getAppArgs.all (fun a => !a.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true)
    (hcov : (∃ k ∈ ks, k.flat = false) → K.ok) (hfr : Frame (ctx.hiAt 0) crest)
    {P : (Nat → V) → Prop} {R : FrameRelS V} (hP : FrameDomS M φ P crest)
    (hR : HoleRelAS w ctx [] P R) :
    PiAccThenS M φ w ctx [] (ResultIdxConstS M φ) nF (ctx.hiAt 0) nds R crest := by
  have h := (posD_accS K hred htele hcov (by simp) hfr hP hR).1
  refine PiAccThenS.mono (fun R' r ⟨hr, hag, _⟩ => ?_) nF _ _ R crest h
  subst hr
  simp only [List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hok
  refine ⟨?_, fun x hx => constOnF_of_nestOcc (names := ctx.names) hag (hok x hx)⟩
  unfold ConLeche.nestResHead at hhead
  split at hhead
  · rename_i i ty heq; exact ⟨i, ty, heq⟩
  · exact nomatch hhead

/-- **The flat member constructor** (no container field): the derivation alone, at the flat
kit. -/
theorem memberCtorD_accS_flat {M : Name → List Nat → V} {φ : Name → Nat} {w : Nat}
    {ctx : NestCtx} {env : Env} (hred : RedSoundS M φ env) {nF : Nat} {crest cur : Expr}
    {ks : List NestFieldKind} {nds : List Expr} {ts : List PosTree}
    (htele : PosD (pureOps .verified) env ctx (.tele [] (ctx.hiAt 0) nF 0 crest ks nds cur) ts)
    (hhead : ConLeche.nestResHead cur = true)
    (hok : cur.getAppArgs.all (fun a => !a.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true)
    (hflat : ∀ k ∈ ks, k.flat = true) (hfr : Frame (ctx.hiAt 0) crest)
    {P : (Nat → V) → Prop} {R : FrameRelS V} (hP : FrameDomS M φ P crest)
    (hR : HoleRelAS w ctx [] P R) :
    PiAccThenS M φ w ctx [] (ResultIdxConstS M φ) nF (ctx.hiAt 0) nds R crest :=
  memberCtorD_accS (ContAccKitS.flat M φ w ctx env) hred htele hhead hok
    (fun ⟨k, hk, hf⟩ => by rw [hflat k hk] at hf; exact Bool.noConfusion hf) hfr hP hR

/-- **The member constructor's fields as a `TeleAccF`** (`teleAccF_of_piAccThenS` at the walked
crest): the flat telescope of the crest's opened domains, one bound per field reading only its
output's mentioned levels (`MentPS`), the result's indices hole-free under the fields — given the
fields' smallness along the relation (`hsm`, the fields' sizes).  This is the shape
`LfpDatumS.fitAcc_of_teleAccF`'s `htele` takes, once the bounds' `MentPS` is read as `TMent`
(U4, the Block side). -/
theorem memberCtorD_teleAccF {M : Name → List Nat → V} {φ : Name → Nat} {w : Nat}
    {ctx : NestCtx} {env : Env} (K : ContAccKitS M φ w ctx env) (hred : RedSoundS M φ env)
    {nF : Nat} {crest cur : Expr} {ks : List NestFieldKind} {nds : List Expr} {ts : List PosTree}
    (htele : PosD (pureOps .verified) env ctx (.tele [] (ctx.hiAt 0) nF 0 crest ks nds cur) ts)
    (hhead : ConLeche.nestResHead cur = true)
    (hok : cur.getAppArgs.all (fun a => !a.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true)
    (hcov : (∃ k ∈ ks, k.flat = false) → K.ok) (hfr : Frame (ctx.hiAt 0) crest)
    {P : (Nat → V) → Prop} {R : FrameRelS V} (hP : FrameDomS M φ P crest)
    (hR : HoleRelAS w ctx [] P R)
    (hsm : ∀ m, m < nF → ∀ σ σ₀, underTeleF (fun l => evalF M φ (openDomE crest (ctx.hiAt 0) l))
      (ctx.hiAt 0) 0 m R σ σ₀ → SmallAtS w (evalF M φ (openDomE crest (ctx.hiAt 0) m) σ)) :
    ∃ Af : Nat → (Nat → V) → V,
      TeleAccF w Af (HoleQS ctx []) (fun l => evalF M φ (openDomE crest (ctx.hiAt 0) l))
        (ctx.hiAt 0) 0 nF R ∧
      (∀ (i : Nat) (nd : Expr), i < nF → nds[i]? = some nd →
        InvOnF (MentPS ctx.nP (ctx.hiAt 0) nd) (Af i)) ∧
      ResultIdxConstS M φ (underTeleF (fun l => evalF M φ (openDomE crest (ctx.hiAt 0) l))
        (ctx.hiAt 0) 0 nF R) (openRestE crest (ctx.hiAt 0) nF) := by
  have h := memberCtorD_accS K hred htele hhead hok hcov hfr hP hR
  obtain ⟨Af, ht, hinv, hres⟩ := teleAccF_of_piAccThenS (Qf := ResultIdxConstS M φ) crest
    (ctx.hiAt 0) nF 0 crest nds R (fun m => by simp) (fun m hm σ σ₀ hr => by
      simpa using hsm m hm σ σ₀ hr) (by simpa using h)
  exact ⟨Af, ht, fun i nd hi hnd => by simpa using hinv i nd hi hnd, by simpa using hres⟩

end ConLeche.Model
