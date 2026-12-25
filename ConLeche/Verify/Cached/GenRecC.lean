module

import ConLeche.Verify.Cached.IotaReadC
import ConLeche.Verify.Cached.IndBlockC
import ConLeche.Verify.IndFrame
import ConLeche.Verify.Inductives.BlockShapeInv
public import ConLeche.Verify.Cached.TargetRecC
public import ConLeche.Kernel.Inductives.GenRec
import ConLeche.Verify.Inductives.RecCheckScope
import ConLeche.Verify.Cached.WalkersC
import ConLeche.Verify.Cached.IndTailC
import ConLeche.Verify.Cached.IndPositivityC
import ConLeche.Verify.Cached.IndRecC
public import ConLeche.Verify.Cached.NestPosC
public import ConLeche.Verify.Inductives.NestScope
import ConLeche.Verify.Cached.DeclPushes
import ConLeche.Verify.Cached.BlockOverlay
public import ConLeche.Verify.Inductives.StreamRecsInv
public import ConLeche.Verify.Inductives.TargetAuxFire
import ConLeche.Verify.Inductives.RecStage
import ConLeche.Kernel.CheckDecl
public import ConLeche.Verify.Inductives.BlockWF

public section

/-!
# The cached recursor stage, bridged: the GENERATED stage

The generated recursor stage `genRecCheck`
(`ConLeche/Kernel/Inductives/GenRec.lean`) is written over a checker's
operations (the pure install, `checkBlockRec`); the cached driver
(`checkBlockTailS`) runs its twin `genRecCheckC`, whose parts are the
specification's at the shared operations (`IndRecC.lean`) and which
flushes around the rule stage and runs it at an overlay.  This file proves
the cached run reproduced by the pure one
(`genRecCheckS_spec`, `genRecCheckS_run`), reusing the class kit's
per-operation simulations (`TargetRecC.lean`), the pass's classes
(`checkBlockClassesS_spec`), and with them the cached uniform install
(`checkBlockPassS_run`, `checkBlockTailS_run`, `checkBlockKS_run`) and
the `.indDecl` dispatch (`checkModeledOrNativeSF_run`).  The stages are
`Std.WP` triples proved by `vcgen` and `grind`, as the positivity walk's
(`NestPosC.lean`); the rule stage runs from and to a flushed state
(`CSOKAll`); the check's assembly reads the triples back as runs
(`triple_iff_run`).

Scoping, per cached operation:
* the stream's recursor types and the GENERATED types are closed by
  `checkConstantValF` itself; the comparison runs on two closed terms;
* the classes' parameters are the pre-pass's reading of the stream's
  RAW recursor types, moved to the canonical parameters and kept below
  them by `classKeyOf`'s guard (every free variable left is a canonical
  parameter, `replaceFVars_WScoped_of_below`, `classKeyOf_ws`) — so
  every class is scoped by the parameter openers
  (`TargetMajScoped`), which is all the class match (`targetMajorNfs`,
  `targetK53`) and the pin typing need;
* each generated RULE is closed by `classRuleOk`'s own guard.
-/

set_option linter.unusedSimpArgs false
set_option experimental.vcgen true

namespace ConLeche.Cached

variable {lim : Nat}

open ConLeche
open Expr
open Std.WP
open scoped Lean.Order

variable {cfg : CoreConfig}

/-! ## 1. The pre-pass's reading -/

/-- The pre-pass's minor premise reading returns a minor premise. -/
theorem classReadMinor_minor {np : Nat} {motPos : List Nat} {d : Nat} {dom : Expr}
    {slot : ClassSlot} (h : classReadMinor np motPos d dom = some slot) :
    ∃ c C ihs, slot = .minor c C ihs := by
  unfold classReadMinor at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, -, h⟩ := h
  split at h
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨c, -, x, -, h⟩ := h
    split at h
    · exact ⟨_, _, _, (Option.some.inj h).symm⟩
    · exact nomatch h
  · exact nomatch h

/-! ## 2. The stages, simulated -/

section Sims

variable {env : Env} {Tot : Prop}

/-- `classMinorSlot` is operation-free. -/
theorem classMinorSlotS_spec {rd : ClassRead} {c : Nat} {C : Name} {s₀ : CState}
    (hs : CSOK cfg false env s₀)
    (hG : Tot → Answers ((classMinorSlot (m := CheckM) rd c C))) :
    ⦃fun s => s = s₀⦄ classMinorSlot (m := CheckCM) rd c C
    ⦃fun v s' => CSOK cfg false env s' ∧ (classMinorSlot (m := CheckM) rd c C) = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, classMinorSlot.eq_1] =>
    vcgen [classMinorSlot] <;> finish

/-- `classFieldsOf` is operation-free. -/
theorem classFieldsOfS_spec {p : BlockShape} {ctor : Name} {ihs : List (Nat × Nat)} :
    ∀ (i : Nat) (fs : List Expr) {s₀ : CState}, CSOK cfg false env s₀ →
      (Tot → Answers ((classFieldsOf (m := CheckM) p ctor ihs i fs))) →
      ⦃fun s => s = s₀⦄ classFieldsOf (m := CheckCM) p ctor ihs i fs
      ⦃fun v s' => CSOK cfg false env s' ∧ (classFieldsOf (m := CheckM) p ctor ihs i fs) = .ok v;
        FailsOnly Tot⦄ := by
  intro i fs
  induction fs generalizing i with
  | nil =>
    intro _ hs _
    sym only [conleche_grind, classFieldsOf.eq_1, classFieldsOf.eq_2] =>
      vcgen [classFieldsOf] <;> finish
  | cons f fs ih =>
    intro _ hs _
    sym only [conleche_grind, classFieldsOf.eq_2, classFieldsOf.eq_1] =>
      vcgen [classFieldsOf, ih (i + 1)] <;> finish

/-- `classFormerTy` at the cached operations simulates its pure original. -/
theorem classFormerTyS_spec (henv : EnvWF env) {formers : List ConstantVal} {M : TargetMajor}
    {s₀ : CState} (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers (classFormerTy (pureOps (.verified lim)) (mkFEnv env) formers M)) :
    ⦃fun s => s = s₀⦄ classFormerTy (sharedOpsC .verified (mkFEnv env)) (mkFEnv env) formers M
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧
      classFormerTy (pureOps (.verified lim)) (mkFEnv env) formers M = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, classFormerTy.eq_1, → find_closed henv] =>
    vcgen [classFormerTy, familyTelescopeF_spec (lim := lim) henv] <;> finish

/-- `List.mapM`'s loop, simulated elementwise. -/
theorem mapMLoopS_spec {α β : Type} {f : α → CheckCM β} {g : α → CheckM β}
    (hf : ∀ a {s₀ : CState}, CSOK cfg false env s₀ →
      (Tot → Answers (g a)) →
      ⦃fun s => s = s₀⦄ f a ⦃fun v s' => CSOK cfg false env s' ∧ g a = .ok v; FailsOnly Tot⦄) :
    ∀ (l : List α) (bs : List β) {s₀ : CState}, CSOK cfg false env s₀ →
      (Tot → Answers (List.mapM.loop g l bs)) →
      ⦃fun s => s = s₀⦄ List.mapM.loop f l bs
      ⦃fun v s' => CSOK cfg false env s' ∧ List.mapM.loop g l bs = .ok v; FailsOnly Tot⦄ := by
  intro l
  induction l with
  | nil =>
    intro bs _ hs _
    sym only [conleche_grind, List.mapM.loop.eq_1] =>
      vcgen [List.mapM.loop] <;> finish
  | cons a l ih =>
    intro bs _ hs _
    sym only [conleche_grind, List.mapM.loop.eq_2] =>
      vcgen [List.mapM.loop, hf a, ih] <;> finish

/-- The classes' formers (`Ms.mapM classFormerTy`). -/
theorem classFormerTysS_spec (henv : EnvWF env) {formers : List ConstantVal} (Ms : List TargetMajor)
    {s₀ : CState} (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers (Ms.mapM (classFormerTy (pureOps (.verified lim)) (mkFEnv env) formers))) :
    ⦃fun s => s = s₀⦄ Ms.mapM (classFormerTy (sharedOpsC .verified (mkFEnv env)) (mkFEnv env) formers)
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧
      Ms.mapM (classFormerTy (pureOps (.verified lim)) (mkFEnv env) formers) = .ok v; FailsOnly Tot⦄ :=
  mapMLoopS_spec (fun _ _ hs hG => classFormerTyS_spec (lim := lim) henv hs hG) Ms [] hs hG

/-- A constant's type is closed. -/
@[expose] def TyClosed (cv : ConstantVal) : Prop := WScoped 0 cv.type

@[conleche_grind =] theorem TyClosed.eq (cv : ConstantVal) : TyClosed cv = WScoped 0 cv.type :=
  rfl

/-- `checkConstantValS_spec` at the index (`checkConstantValF`). -/
theorem checkConstantValFS_spec (henv : EnvWF env)
    {cv : ConstantVal} {s₀ : CState} (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers (checkConstantValF (pureOps (.verified lim)) (mkFEnv env) cv)) :
    ⦃fun s => s = s₀⦄ checkConstantValF (sharedOpsC .verified (mkFEnv env)) (mkFEnv env) cv
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧
      checkConstantValF (pureOps (.verified lim)) (mkFEnv env) cv = .ok v ∧ TyClosed cv; FailsOnly Tot⦄ := by
  rw [checkConstantValF_eq] at hG
  rw [checkConstantValF_eq, checkConstantValF_eq]
  exact checkConstantValS_spec (lim := lim) henv hs hG

/-- The stream's recursor constants, checked: each closed. -/
theorem classStreamRecsS_spec (henv : EnvWF env) :
    ∀ (recs : List RecShape) {s₀ : CState}, CSOK (.verified lim) false env s₀ →
      (Tot → Answers (classStreamRecs (pureOps (.verified lim)) (mkFEnv env) recs)) →
      ⦃fun s => s = s₀⦄ classStreamRecs (sharedOpsC .verified (mkFEnv env)) (mkFEnv env) recs
      ⦃fun v s' => CSOK (.verified lim) false env s' ∧
        classStreamRecs (pureOps (.verified lim)) (mkFEnv env) recs = .ok v ∧ ListAll TyClosed v; FailsOnly Tot⦄ := by
  intro recs
  induction recs with
  | nil =>
    intro _ hs _
    sym only [conleche_grind, classStreamRecs.eq_1, classStreamRecs.eq_2] =>
      vcgen [classStreamRecs] <;> finish
  | cons rc rcs ih =>
    intro _ hs _
    sym only [conleche_grind, classStreamRecs.eq_2, classStreamRecs.eq_1] =>
      vcgen [classStreamRecs, checkConstantValFS_spec (lim := lim) henv, ih] <;> finish

/-- **What a class checked as a major is** (`targetMajorOf` at the class
application; the twin of `TargetRecC`'s shape lemma): a member at the
openers' parameters, or an outside inductive whose parameters are the
class's own, below the parameters. -/
@[expose] def ClassShape (p : BlockShape) (pfvs fvs : List Expr) (mty : Expr)
    (M : TargetMajor) : Prop :=
  M.pfvs = pfvs ∧ ((∃ t, M.member = some t ∧ M.ds = fvs.take p.nP) ∨
    (M.member = none ∧ M.ds.length = M.nPc ∧
      ∀ x ∈ M.ds, x ∈ mty.getAppArgs ∧ x.bvarB = 0 ∧ x.fvarB ≤ p.nP))

private theorem classMajorOf_shape (ops : CheckerOps CheckCM) (fe : FEnv) (p : BlockShape) (pfvs fvs : List Expr) (mty : Expr) :
    ∀ s M s', targetMajorOf ops fe p pfvs fvs mty s = .ok (M, s') →
      ClassShape p pfvs fvs mty M := by
  show Yields _ _
  unfold targetMajorOf ClassShape
  dsimp only
  split
  · split
    · refine Yields.bind' Yields.unwrapOr fun ms _ => ?_
      split
      · exact Yields.pure ⟨rfl, Or.inl ⟨_, rfl, rfl⟩⟩
      · exact Yields.ofThrowBind
    · repeat' (first
        | exact Yields.ofThrow
        | exact Yields.ofThrowBind
        | (refine Yields.bind fun _ => ?_)
        | split)
      all_goals first
        | (simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at *
           have hck := (by assumption : _ ∧ ∀ y ∈ List.take _ mty.getAppArgs,
             y.bvarB = 0 ∧ y.fvarB ≤ p.nP)
           exact Yields.pure ⟨rfl, Or.inr ⟨rfl, hck.1,
             fun x hx => ⟨List.mem_of_mem_take hx, hck.2 x hx⟩⟩⟩)
  · exact Yields.ofThrow

/-- `targetMajorOfS_spec` with the class's shape. -/
theorem classMajorOfS_spec (henv : EnvWF env) {p : BlockShape}
    {pfvs : List Expr} {mty : Expr} {s₀ : CState} (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers (targetMajorOf (pureOps (.verified lim)) (mkFEnv env) p pfvs pfvs mty)) :
    ⦃fun s => s = s₀⦄ targetMajorOf (sharedOpsC .verified (mkFEnv env)) (mkFEnv env) p pfvs
      pfvs mty
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧
      targetMajorOf (pureOps (.verified lim)) (mkFEnv env) p pfvs pfvs mty = .ok v ∧
      ClassShape p pfvs pfvs mty v; FailsOnly Tot⦄ :=
  triple_tot_imp_run (targetMajorOfS_spec (lim := lim) henv hs hG) fun v' s' hr ⟨hs', hR⟩ =>
    ⟨hs', hR, classMajorOf_shape _ (mkFEnv env) p pfvs pfvs mty s₀ v' s' hr⟩

/-- A class checked as a major, scoped: its openers are the parameter
openers `pfvs`, its parameters scoped by them, an outside class's below
the parameters. -/
@[expose] def ClassMajScoped (nP : Nat) (M : TargetMajor) : Prop :=
  TargetMajScoped M ∧ ClassOutParams nP M ∧ M.pfvs.length = nP

/-- A class key's parameters are scoped at `nP`. -/
@[expose] def KeyWS (nP : Nat) (k : ClassKey) : Prop := AllWS nP k.ds

/-- What a class of the shape `targetMajorOf` checks is, scoped. -/
theorem classMajScoped_of_shape {p : BlockShape} {pfvs : List Expr} (hpl : pfvs.length = p.nP)
    (hp : AllWS p.nP pfvs) {key : ClassKey} (hk : KeyWS p.nP key) {M : TargetMajor}
    (h : ClassShape p pfvs pfvs (Expr.mkAppN (.const key.ind key.lvls) key.ds) M) :
    ClassMajScoped p.nP M := by
  obtain ⟨hMpf, hMsh⟩ := h
  have hdsN : ClassOutParams p.nP M := by
    intro hMn
    rcases hMsh with ⟨t, hmt, -⟩ | ⟨-, hl, hall⟩
    · rw [hMn] at hmt; exact nomatch hmt
    · exact ⟨hl, fun x hx => (hall x hx).2⟩
  have hds : ∀ x ∈ M.ds, WScoped p.nP x := by
    intro x hx
    rcases hMsh with ⟨t, -, hMds⟩ | ⟨-, -, hall⟩
    · rw [hMds] at hx
      exact hp x (List.mem_of_mem_take hx)
    · obtain ⟨hxa, -, -⟩ := hall x hx
      rw [Expr.getAppArgs_mkAppN] at hxa
      simp only [Expr.getAppArgs, List.nil_append] at hxa
      exact hk x hxa
  refine ⟨⟨?_, ?_⟩, hdsN, by rw [hMpf, hpl]⟩
  · rw [hMpf, hpl]; exact hp
  · rw [hMpf, hpl]; exact hds

/-- An outside class's parameters are scoped at `rP` (what its pin
typing needs). -/
@[expose] def PinsWS (rP : Nat) (M : TargetMajor) : Prop := M.member = none → AllWS rP M.ds

theorem pinsWS_of_classMajScoped {nP : Nat} {M : TargetMajor} (h : ClassMajScoped nP M) :
    PinsWS nP M := fun _ => h.2.2 ▸ h.1.2

/-- `targetMajorPinsS_spec` at a scoped class. -/
theorem targetMajorPinsS_specF (henv : EnvWF env) {rP : Nat}
    {M : TargetMajor} (hds : PinsWS rP M) {s₀ : CState} (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers (targetMajorPins (pureOps (.verified lim)) (mkFEnv env) rP M)) :
    ⦃fun s => s = s₀⦄ targetMajorPins (sharedOpsC .verified (mkFEnv env)) (mkFEnv env) rP M
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧
      targetMajorPins (pureOps (.verified lim)) (mkFEnv env) rP M = .ok v; FailsOnly Tot⦄ :=
  targetMajorPinsS_spec (lim := lim) henv hds hs hG

/-- `blockNestCtx` at the shared operations, its lookups the formers'
environment `env₁`, the state the constructors' environment's: the same
value, the canonical parameters scoped at the parameter count. -/
theorem blockNestCtxS_spec₂ {env₁ env₂ : Env} (henv₁ : EnvWF env₁) (p : BlockShape) (hM : ∀ ms ∈ p.members, ms.cvT.type.hasFvar = false)
    (hT : ∀ cv ∈ p.formers, WScoped 0 cv.type) {s₀ : CState}
    (hs : CSOK cfg false env₂ s₀)
    (hG : Tot → Answers ((blockNestCtx (m := CheckM) p env₁.find?))) :
    ⦃fun s => s = s₀⦄ blockNestCtx (m := CheckCM) p env₁.find?
    ⦃fun v s' => CSOK cfg false env₂ s' ∧ (blockNestCtx (m := CheckM) p env₁.find?) = .ok v ∧
      NestCtxOk v.1 ∧ HolesOk (v.1.hiAt 0) v.2 ∧ AllWS p.nP v.1.params ∧
      v.1.params.length = v.1.nP ∧ nestHoles v.1 = some v.2 ∧ v.1.nP = p.nP; FailsOnly Tot⦄ := by
  -- `ematch`: one E-matching round per pure-side bind (`CheckM.pure_bind`), and the
  -- context's facts after the last one
  sym only [conleche_grind, blockNestCtx.eq_1, unwrapOr.eq_1, unwrapOr.eq_2, → blockNestCtx_ok henv₁ hM hT,
      → holesOk_nestHoles] =>
    vcgen [blockNestCtx, unwrapOr] <;> finish (ematch := 8)

/-- **The classes, each checked as a major**: every class scoped. -/
theorem classMajorsS_spec (henv : EnvWF env)
    {p : BlockShape} {pfvs : List Expr}
    (hpl : pfvs.length = p.nP) (hp : AllWS p.nP pfvs) :
    ∀ (keys : List ClassKey) {s₀ : CState}, CSOK (.verified lim) false env s₀ → ListAll (KeyWS p.nP) keys →
      (Tot → Answers (classMajors (pureOps (.verified lim)) (mkFEnv env) p pfvs keys)) →
      ⦃fun s => s = s₀⦄
        classMajors (sharedOpsC .verified (mkFEnv env)) (mkFEnv env) p pfvs keys
      ⦃fun v s' => CSOK (.verified lim) false env s' ∧
        classMajors (pureOps (.verified lim)) (mkFEnv env) p pfvs keys = .ok v ∧
        ListAll (ClassMajScoped p.nP) v; FailsOnly Tot⦄ := by
  intro keys
  induction keys with
  | nil =>
    intro _ hs _ _
    sym only [conleche_grind, classMajors.eq_1, classMajors.eq_2] =>
      vcgen [classMajors] <;> finish
  | cons key keys ih =>
    intro _ hs hk _
    sym only [conleche_grind, classMajors.eq_2, classMajors.eq_1, mkFEnv_env, → classMajScoped_of_shape hpl hp,
        → pinsWS_of_classMajScoped] =>
      vcgen [classMajors, classMajorOfS_spec (lim := lim) henv, targetMajorPinsS_specF (lim := lim) henv,
        ih] <;> finish

/-- **One class key made checkable**: its parameters scoped at
the parameter count (the guard keeps every free variable a canonical
parameter). -/
theorem classKeyOf_ws {nP : Nat} {params : List Expr} (hpl : params.length = nP)
    (hp : AllWS nP params) {k : ClassKey}
    (hg : ((classKeyCanon params k).ds.all fun x => x.bvarB == 0 && decide (x.fvarB ≤ nP))
      = true) : KeyWS nP (classKeyCanon params k) := by
  intro x hx
  have hx' := List.all_eq_true.mp hg x hx
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hx'
  simp only [classKeyCanon, List.mem_map] at hx
  obtain ⟨y, -, rfl⟩ := hx
  exact ConLeche.replaceFVars_WScoped_of_below
    (fun i r hr => hp r (List.mem_of_getElem? hr))
    (fun i hi => by simp [hpl, hi]) y (Expr.fvarB_le hx'.2)

/-- The class keys made checkable, one after another. -/
theorem classKeysLoopS_spec {nP : Nat} {params : List Expr} (hpl : params.length = nP)
    (hp : AllWS nP params) :
    ∀ (l bs : List ClassKey) {s₀ : CState}, CSOK cfg false env s₀ → ListAll (KeyWS nP) bs →
      (Tot → Answers ((List.mapM.loop (classKeyOf (m := CheckM) nP params) l bs))) →
      ⦃fun s => s = s₀⦄ List.mapM.loop (classKeyOf (m := CheckCM) nP params) l bs
      ⦃fun v s' => CSOK cfg false env s' ∧
        (List.mapM.loop (classKeyOf (m := CheckM) nP params) l bs) = .ok v ∧
        ListAll (KeyWS nP) v; FailsOnly Tot⦄ := by
  intro l
  induction l with
  | nil =>
    intro bs _ hs hbs _
    sym only [conleche_grind, List.mapM.loop.eq_1] =>
      vcgen [List.mapM.loop] <;> finish
  | cons a l ih =>
    intro bs _ hs hbs _
    sym only [conleche_grind, List.mapM.loop.eq_2, classKeyOf.eq_1, → classKeyOf_ws hpl hp] =>
      vcgen [List.mapM.loop, classKeyOf, ih] <;> finish

/-- **The classes, read and checked** (the pass's `checkBlockClasses`):
every class scoped. -/
theorem checkBlockClassesS_spec (henv : EnvWF env)
    {p : BlockShape} {params : List Expr} (hpl : params.length = p.nP)
    (hp : AllWS p.nP params)
    {s₀ : CState} (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers (checkBlockClasses (pureOps (.verified lim)) (mkFEnv env) p params)) :
    ⦃fun s => s = s₀⦄
      checkBlockClasses (sharedOpsC .verified (mkFEnv env)) (mkFEnv env) p params
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧
      checkBlockClasses (pureOps (.verified lim)) (mkFEnv env) p params = .ok v ∧
      ListAll (ClassMajScoped p.nP) v.2; FailsOnly Tot⦄ := by
  -- `ematch`: the pure side's `mapM` meets the loop's answer one round after its unfolding
  sym only [conleche_grind, checkBlockClasses.eq_1, unwrapOr.eq_1, unwrapOr.eq_2, List.mapM.eq_1] =>
    vcgen [checkBlockClasses, unwrapOr, List.mapM,
      classKeysLoopS_spec (cfg := (.verified lim)) (env := env) hpl hp,
      classMajorsS_spec (lim := lim) henv hpl hp] <;> finish (ematch := 8)

@[conleche_grind =] theorem TargetMajScoped.nfs_eq (M : TargetMajor) (es : List NestCtorNf) :
    TargetMajScoped { M with nfs := es } = TargetMajScoped M := rfl

/-- `targetMajorNfsS_spec` at a scoped class. -/
theorem classNfsS_spec (henv : EnvWF env)
    {p : BlockShape} {formerTys : List Expr} (hformer : AllWS 0 formerTys) {M : TargetMajor}
    (hM : TargetMajScoped M) (es : List NestCtorNf) {s₀ : CState} (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers (targetMajorNfs (pureOps (.verified lim)) env p formerTys M.pfvs M.lvls M.ds M.ctors es)) :
    ⦃fun s => s = s₀⦄
      targetMajorNfs (sharedOpsC .verified (mkFEnv env)) env p formerTys M.pfvs M.lvls M.ds M.ctors es
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧
      targetMajorNfs (pureOps (.verified lim)) env p formerTys M.pfvs M.lvls M.ds M.ctors es = .ok v;
      FailsOnly Tot⦄ :=
  targetMajorNfsS_spec (lim := lim) henv hformer hM.1 es hs hG

/-- Every class's table entries: the classes stay scoped. -/
theorem classesNfsS_spec (henv : EnvWF env) {p : BlockShape}
    {formerTys : List Expr} (hformer : AllWS 0 formerTys) {tbl : List NestCtorNf} :
    ∀ (Ms : List TargetMajor) {s₀ : CState}, CSOK (.verified lim) false env s₀ → ListAll TargetMajScoped Ms →
      (Tot → Answers (classesNfs (pureOps (.verified lim)) env p formerTys tbl Ms)) →
      ⦃fun s => s = s₀⦄ classesNfs (sharedOpsC .verified (mkFEnv env)) env p formerTys tbl Ms
      ⦃fun v s' => CSOK (.verified lim) false env s' ∧
        classesNfs (pureOps (.verified lim)) env p formerTys tbl Ms = .ok v ∧
        ListAll TargetMajScoped v; FailsOnly Tot⦄ := by
  intro Ms
  induction Ms with
  | nil =>
    intro _ hs _ _
    sym only [conleche_grind, classesNfs.eq_1, classesNfs.eq_2] =>
      vcgen [classesNfs] <;> finish
  | cons M Ms ih =>
    intro _ hs hsc _
    sym only [conleche_grind, classesNfs.eq_2, classesNfs.eq_1] =>
      vcgen [classesNfs, classNfsS_spec (lim := lim) henv hformer, ih] <;> finish

/-- Node agreement at one recursive field, at every entry. -/
theorem classNodesAgreeS_spec (henv : EnvWF env)
    {p : BlockShape} {formerTys : List Expr} (hformer : AllWS 0 formerTys)
    {Mc : TargetMajor} (hMc : TargetMajScoped Mc) {tele : List Expr}
    {leaf : Expr} {fvs : List Expr} {i : Nat} {ctor : Name} :
    ∀ (es : List NestCtorNf) {s₀ : CState}, CSOK (.verified lim) false env s₀ →
      (Tot → Answers (classNodesAgree (pureOps (.verified lim)) env p formerTys Mc tele leaf fvs i ctor es)) →
      ⦃fun s => s = s₀⦄
        classNodesAgree (sharedOpsC .verified (mkFEnv env)) env p formerTys Mc tele leaf fvs i ctor es
      ⦃fun v s' => CSOK (.verified lim) false env s' ∧
        classNodesAgree (pureOps (.verified lim)) env p formerTys Mc tele leaf fvs i ctor es = .ok v;
        FailsOnly Tot⦄ := by
  intro es
  induction es with
  | nil =>
    intro _ hs _
    sym only [conleche_grind, classNodesAgree.eq_1, classNodesAgree.eq_2] =>
      vcgen [classNodesAgree] <;> finish
  | cons e es ih =>
    intro _ hs _
    sym only [conleche_grind, classNodesAgree.eq_2, classNodesAgree.eq_1] =>
      vcgen [classNodesAgree, targetK53S_spec (lim := lim) henv hformer hMc, ih] <;> finish

theorem targetMajScoped_getD {l : List TargetMajor} (h : ListAll TargetMajScoped l) (i : Nat) :
    TargetMajScoped (l.getD i default) :=
  TargetMajScoped.getD h i

/-- Node agreement at every recursive field of the datum. -/
theorem classFieldsAgreeS_spec (henv : EnvWF env)
    {p : BlockShape} {formerTys : List Expr} (hformer : AllWS 0 formerTys)
    {Ms : List TargetMajor} (hMs : ListAll TargetMajScoped Ms) {fvs : List Expr}
    {ctor : Name} {E : List NestCtorNf} :
    ∀ (i : Nat) (ks : List ClassField) {s₀ : CState}, CSOK (.verified lim) false env s₀ →
      (Tot → Answers (classFieldsAgree (pureOps (.verified lim)) env p formerTys Ms fvs ctor E i ks)) →
      ⦃fun s => s = s₀⦄
        classFieldsAgree (sharedOpsC .verified (mkFEnv env)) env p formerTys Ms fvs ctor E i ks
      ⦃fun v s' => CSOK (.verified lim) false env s' ∧
        classFieldsAgree (pureOps (.verified lim)) env p formerTys Ms fvs ctor E i ks = .ok v; FailsOnly Tot⦄ := by
  intro i ks
  induction ks generalizing i with
  | nil =>
    intro _ hs _
    sym only [conleche_grind, classFieldsAgree.eq_1, classFieldsAgree.eq_2, classFieldsAgree.eq_3] =>
      vcgen [classFieldsAgree] <;> finish
  | cons k ks ih =>
    cases k with
    | ordinary =>
      intro _ hs _
      sym only [conleche_grind, classFieldsAgree.eq_2, classFieldsAgree.eq_1, classFieldsAgree.eq_3] =>
        vcgen [classFieldsAgree, ih (i + 1)] <;> finish
    | recursive t tele =>
      intro _ hs _
      sym only [conleche_grind, classFieldsAgree.eq_3, classFieldsAgree.eq_1, classFieldsAgree.eq_2, unwrapOr.eq_1, unwrapOr.eq_2] =>
        vcgen [classFieldsAgree, unwrapOr,
          classNodesAgreeS_spec (lim := lim) henv hformer (targetMajScoped_getD hMs t),
          ih (i + 1)] <;> finish

/-- One constructor of a class, read for the generator. -/
theorem classCtorOfS_spec (henv : EnvWF env)
    {p : BlockShape} {formerTys : List Expr} (hformer : AllWS 0 formerTys)
    {rd : ClassRead} {Ms : List TargetMajor} (hMs : ListAll TargetMajScoped Ms) {c : Nat}
    {ctor : ConstantVal × Nat} {s₀ : CState} (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers (classCtorOf (pureOps (.verified lim)) env p formerTys rd Ms c ctor)) :
    ⦃fun s => s = s₀⦄ classCtorOf (sharedOpsC .verified (mkFEnv env)) env p formerTys rd Ms c ctor
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧
      classCtorOf (pureOps (.verified lim)) env p formerTys rd Ms c ctor = .ok v; FailsOnly Tot⦄ := by
  -- `gen`: E-matching evaluates the pure side bind by bind (`CheckM.pure_bind`), one
  -- generation per bind, through seven binds
  sym only [conleche_grind, classCtorOf.eq_1, unwrapOr.eq_1, unwrapOr.eq_2] =>
    vcgen [classCtorOf, unwrapOr, classMinorSlotS_spec (cfg := (.verified lim)) (env := env),
      classFieldsOfS_spec (cfg := (.verified lim)) (env := env),
      classFieldsAgreeS_spec (lim := lim) henv hformer hMs] <;> finish (gen := 12)

theorem classCtorsOfS_spec (henv : EnvWF env)
    {p : BlockShape} {formerTys : List Expr} (hformer : AllWS 0 formerTys)
    {rd : ClassRead} {Ms : List TargetMajor} (hMs : ListAll TargetMajScoped Ms) {c : Nat} :
    ∀ (cs : List (ConstantVal × Nat)) {s₀ : CState}, CSOK (.verified lim) false env s₀ →
      (Tot → Answers (classCtorsOf (pureOps (.verified lim)) env p formerTys rd Ms c cs)) →
      ⦃fun s => s = s₀⦄ classCtorsOf (sharedOpsC .verified (mkFEnv env)) env p formerTys rd Ms c cs
      ⦃fun v s' => CSOK (.verified lim) false env s' ∧
        classCtorsOf (pureOps (.verified lim)) env p formerTys rd Ms c cs = .ok v; FailsOnly Tot⦄ := by
  intro cs
  induction cs with
  | nil =>
    intro _ hs _
    sym only [conleche_grind, classCtorsOf.eq_1, classCtorsOf.eq_2] =>
      vcgen [classCtorsOf] <;> finish
  | cons ctor cs ih =>
    intro _ hs _
    sym only [conleche_grind, classCtorsOf.eq_2, classCtorsOf.eq_1] =>
      vcgen [classCtorsOf, classCtorOfS_spec (lim := lim) henv hformer hMs, ih] <;> finish

theorem classesCtorsS_spec (henv : EnvWF env)
    {p : BlockShape} {formerTys : List Expr} (hformer : AllWS 0 formerTys)
    {rd : ClassRead} {Ms : List TargetMajor} (hMs : ListAll TargetMajScoped Ms) :
    ∀ (c : Nat) (l : List TargetMajor) {s₀ : CState}, CSOK (.verified lim) false env s₀ →
      (Tot → Answers (classesCtors (pureOps (.verified lim)) env p formerTys rd Ms c l)) →
      ⦃fun s => s = s₀⦄ classesCtors (sharedOpsC .verified (mkFEnv env)) env p formerTys rd Ms c l
      ⦃fun v s' => CSOK (.verified lim) false env s' ∧
        classesCtors (pureOps (.verified lim)) env p formerTys rd Ms c l = .ok v; FailsOnly Tot⦄ := by
  intro c l
  induction l generalizing c with
  | nil =>
    intro _ hs _
    sym only [conleche_grind, classesCtors.eq_1, classesCtors.eq_2] =>
      vcgen [classesCtors] <;> finish
  | cons M rest ih =>
    intro _ hs _
    sym only [conleche_grind, classesCtors.eq_2, classesCtors.eq_1] =>
      vcgen [classesCtors, classCtorsOfS_spec (lim := lim) henv hformer hMs, ih (c + 1)] <;> finish

theorem tyClosed_of_not_hasFvar {cv : ConstantVal} (h : cv.type.hasFvar = false) :
    TyClosed cv :=
  WScoped.of_not_hasFvar h

/-- `inferS_spec` at the index's environment. -/
theorem inferS_specF (henv : EnvWF env) {d : Nat}
    {e : Expr} {s₀ : CState} (hs : CSOK (.verified lim) false env s₀) (hw : WScoped d e)
    (hG : Tot → Answers ((pureOps (.verified lim)).inferType (mkFEnv env).env d e)) :
    ⦃fun s => s = s₀⦄ (sharedOpsC .verified (mkFEnv env)).inferType (mkFEnv env).env d e
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧ (pureOps (.verified lim)).inferType (mkFEnv env).env d e = .ok v
        ∧
      WScoped d v; FailsOnly Tot⦄ :=
  inferS_spec (lim := lim) henv hs hw hG

/-- `sortS_spec` at the index's environment. -/
theorem sortS_specF (henv : EnvWF env) {d : Nat}
    {e : Expr} {s₀ : CState} (hs : CSOK (.verified lim) false env s₀) (hw : WScoped d e)
    (hG : Tot → Answers ((pureOps (.verified lim)).ensureSort (mkFEnv env).env d e)) :
    ⦃fun s => s = s₀⦄ (sharedOpsC .verified (mkFEnv env)).ensureSort (mkFEnv env).env d e
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧
      (pureOps (.verified lim)).ensureSort (mkFEnv env).env d e = .ok v; FailsOnly Tot⦄ :=
  sortS_spec (lim := lim) henv hs hw hG

/-- **A generated constant, checked** (`classConstOk`): the cached twin
of `checkConstantValS_spec` for a generated constant — the checked
constant's type is well-scoped. -/
theorem classConstOkS_spec (henv : EnvWF env)
    {cv : ConstantVal} {s₀ : CState} (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers (classConstOk (pureOps (.verified lim)) (mkFEnv env) cv)) :
    ⦃fun s => s = s₀⦄ classConstOk (sharedOpsC .verified (mkFEnv env)) (mkFEnv env) cv
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧
      classConstOk (pureOps (.verified lim)) (mkFEnv env) cv = .ok v ∧ TyClosed cv; FailsOnly Tot⦄ := by
  sym only [conleche_grind, classConstOk.eq_1, mkFEnv_env, → tyClosed_of_not_hasFvar] =>
    vcgen [classConstOk, inferS_specF (lim := lim) henv, sortS_specF (lim := lim) henv] <;> finish

/-- `defeqS_spec` at the index's environment. -/
theorem defeqS_specF (henv : EnvWF env) {d : Nat} {a b : Expr}
    {s₀ : CState} (hs : CSOK (.verified lim) false env s₀) (hwa : WScoped d a) (hwb : WScoped d b)
    (hG : Tot → Answers ((pureOps (.verified lim)).isDefEq (mkFEnv env).env d a b)) :
    ⦃fun s => s = s₀⦄ (sharedOpsC .verified (mkFEnv env)).isDefEq (mkFEnv env).env d a b
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧ (pureOps (.verified lim)).isDefEq (mkFEnv env).env d a b = .ok v;
      FailsOnly Tot⦄ :=
  defeqS_spec (lim := lim) henv hs hwa hwb hG

/-- **The check of a generated recursor type**: the checked constant is
closed. -/
theorem classRecTyCheckS_spec (henv : EnvWF env)
    {cvRi cvG : ConstantVal} (hRi : TyClosed cvRi) {s₀ : CState} (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers (classRecTyCheck (pureOps (.verified lim)) (mkFEnv env) cvRi cvG)) :
    ⦃fun s => s = s₀⦄ classRecTyCheck (sharedOpsC .verified (mkFEnv env)) (mkFEnv env) cvRi cvG
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧
      classRecTyCheck (pureOps (.verified lim)) (mkFEnv env) cvRi cvG = .ok v ∧ TyClosed cvG; FailsOnly Tot⦄ := by
  sym only [conleche_grind, classRecTyCheck.eq_1, mkFEnv_env] =>
    vcgen [classRecTyCheck, classConstOkS_spec (lim := lim) henv hs, defeqS_specF (lim := lim) henv] <;> finish

/-- **One recursor's generated type, checked and compared**: the stored
constant is closed. -/
theorem classRecTyOkS_spec (henv : EnvWF env)
    {g : ClassGen} {k : Nat} {rc : RecShape} {cvRi : ConstantVal} {c : Nat}
    (hRi : TyClosed cvRi) {s₀ : CState} (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers (classRecTyOk (pureOps (.verified lim)) (mkFEnv env) g k rc cvRi c)) :
    ⦃fun s => s = s₀⦄ classRecTyOk (sharedOpsC .verified (mkFEnv env)) (mkFEnv env) g k rc cvRi c
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧
      classRecTyOk (pureOps (.verified lim)) (mkFEnv env) g k rc cvRi c = .ok v ∧ TyClosed v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, classRecTyOk.eq_1, unwrapOr.eq_1, unwrapOr.eq_2, mkFEnv_env] =>
    vcgen [classRecTyOk, unwrapOr, classRecTyCheckS_spec (lim := lim) henv hRi hs] <;> finish

theorem classRecTysOk_nil_left {m : Type → Type} [Monad m] [MonadExceptOf CheckError m]
    (ops : CheckerOps m) (fe : FEnv) (g : ClassGen) (k : Nat) (cvs : List ConstantVal)
    (cls : List Nat) : classRecTysOk ops fe g k [] cvs cls = pure [] := rfl

theorem classRecTysOk_short₁ {m : Type → Type} [Monad m] [MonadExceptOf CheckError m]
    (ops : CheckerOps m) (fe : FEnv) (g : ClassGen) (k : Nat) (rc : RecShape)
    (rcs : List RecShape) (cls : List Nat) :
    classRecTysOk ops fe g k (rc :: rcs) [] cls =
      throw (.internal "generated recursor: recursor list") := by
  cases cls <;> rfl

theorem classRecTysOk_short₂ {m : Type → Type} [Monad m] [MonadExceptOf CheckError m]
    (ops : CheckerOps m) (fe : FEnv) (g : ClassGen) (k : Nat) (rc : RecShape)
    (rcs : List RecShape) (cv : ConstantVal) (cvs : List ConstantVal) :
    classRecTysOk ops fe g k (rc :: rcs) (cv :: cvs) [] =
      throw (.internal "generated recursor: recursor list") := rfl

theorem classRecTysOkS_spec (henv : EnvWF env)
    {g : ClassGen} {k : Nat} :
    ∀ (recs : List RecShape) (cvs : List ConstantVal) (cls : List Nat) {s₀ : CState},
      CSOK (.verified lim) false env s₀ → ListAll TyClosed cvs →
      (Tot → Answers (classRecTysOk (pureOps (.verified lim)) (mkFEnv env) g k recs cvs cls)) →
      ⦃fun s => s = s₀⦄
        classRecTysOk (sharedOpsC .verified (mkFEnv env)) (mkFEnv env) g k recs cvs cls
      ⦃fun v s' => CSOK (.verified lim) false env s' ∧
        classRecTysOk (pureOps (.verified lim)) (mkFEnv env) g k recs cvs cls = .ok v; FailsOnly Tot⦄ := by
  intro recs
  induction recs with
  | nil =>
    intro cvs cls _ hs _ _
    sym only [conleche_grind, classRecTysOk_nil_left] =>
      vcgen [classRecTysOk_nil_left] <;> finish
  | cons rc rcs ih =>
    intro cvs cls
    cases cvs with
    | nil =>
      intro _ hs _ _
      sym only [conleche_grind, classRecTysOk_short₁] =>
        vcgen [classRecTysOk_short₁] <;> finish
    | cons cvRi cvs =>
      cases cls with
      | nil =>
        intro _ hs _ _
        sym only [conleche_grind, classRecTysOk_short₂] =>
          vcgen [classRecTysOk_short₂] <;> finish
      | cons c cs =>
        intro _ hs hw _
        sym only [conleche_grind, classRecTysOk.eq_1, classRecTysOk.eq_2, classRecTysOk.eq_3] =>
          vcgen [classRecTysOk, classRecTyOkS_spec (lim := lim) henv, ih cvs cs] <;> finish

end Sims

/-! ### The rule stage: two environments, one state

One rule infers at the rule-less recursors' environment and the rest
reads the constructors'; `sharedOpsRuleR` flushes at both transitions,
so the stage's triples run from and to a FLUSHED state (`CSOKAll`). -/

/-- A FLUSHED state: an invariant state of every environment (what a
flush hands on). -/
@[expose] def CSOKAll (cfg : CoreConfig) (s : CState) : Prop := ∀ env', CSOK cfg false env' s

theorem CSOKAll.levels {s : CState} (h : CSOKAll cfg s) : DeclStateOK cfg.maxNatSize s :=
  (h default).declState

theorem CSOKAll.flushed {s : CState} (h : DeclStateOK cfg.maxNatSize s) : CSOKAll cfg s.flushed :=
  fun _ => flushC_csok h
grind_pattern [conleche_grind] CSOKAll.flushed => CSOKAll cfg s.flushed

theorem csok_levels {env : Env} {s : CState} (h : CSOK cfg false env s) :
    DeclStateOK cfg.maxNatSize s := h.declState

grind_pattern [conleche_grind] DeclStateOK.flushed => DeclStateOK lim s.flushed

/-- The rule stage's `inferType` from a flushed state: it flushes last. -/
theorem ruleR_infer_spec {envR : Env} (henvR : EnvWF envR)
    {d : Nat} {e : Expr} (hw : WScoped d e) {s₀ : CState} (hs : CSOKAll (.verified lim) s₀)
    (hG : Tot → Answers ((pureOps (.verified lim)).inferType (mkFEnv envR).env d e)) :
    ⦃fun s => s = s₀⦄ (sharedOpsRuleR .verified (mkFEnv envR)).inferType (mkFEnv envR).env d e
    ⦃fun v s' => CSOKAll (.verified lim) s' ∧
      (pureOps (.verified lim)).inferType (mkFEnv envR).env d e = .ok v; FailsOnly Tot⦄ := by
  rw [mkFEnv_env] at hG ⊢
  exact triple_tot_imp (ruleR_infer_tot (lim := lim) henvR hw (hs envR) hG)
    fun v s' ⟨h₁, h₂, _⟩ => ⟨h₁, h₂⟩

/-- A closed term is well scoped. -/
theorem wscoped_of_closed {gen : Expr}
    (h : (gen.looseBVarsBounded 0 && !gen.hasFvar) = true) : WScoped 0 gen :=
  WScoped.of_not_hasFvar (by simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.2)

/-- **The check of one generated rule, simulated**, from a flushed state:
the rule, closed by its own guard, typed at the rule-less recursors'
environment `envR` (`sharedOpsRuleR`'s inference flushes last), its
λ-telescope read syntactically. -/
theorem classRuleCheckS_spec {envR : Env} (henvR : EnvWF envR)
    (envT : Env) {cvR : ConstantVal} {n : Nat} {gen : Expr} {s₀ : CState}
    (hs : CSOKAll (.verified lim) s₀)
    (hG : Tot → Answers (classRuleCheck (pureOps (.verified lim)) (mkFEnv envT) (mkFEnv envR) cvR n gen)) :
    ⦃fun s => s = s₀⦄
      classRuleCheck (sharedOpsRuleR .verified (mkFEnv envR)) (mkFEnv envT) (mkFEnv envR) cvR n
        gen
    ⦃fun v s' => CSOKAll (.verified lim) s' ∧
      classRuleCheck (pureOps (.verified lim)) (mkFEnv envT) (mkFEnv envR) cvR n gen = .ok v;
      FailsOnly Tot⦄ := by
  sym only [conleche_grind, classRuleCheck.eq_1, unwrapOr.eq_1, unwrapOr.eq_2, → wscoped_of_closed] =>
    vcgen [classRuleCheck, unwrapOr, ruleR_infer_spec (lim := lim) henvR] <;> finish

/-- **One generated rule, simulated.**  From a flushed state: the rule,
closed by the stage's own guard, stored as generated and typed at the
rule-less recursors' environment `envR` (`sharedOpsRuleR`'s inference
flushes last), its λ-telescope read syntactically. -/
theorem classRuleOkS_spec {envR : Env} (henvR : EnvWF envR)
    (envT : Env) {cvR : ConstantVal} {n : Nat} {gen : Expr} {s₀ : CState}
    (hs : CSOKAll (.verified lim) s₀)
    (hG : Tot → Answers (classRuleOk (pureOps (.verified lim)) (mkFEnv envT) (mkFEnv envR) cvR n gen)) :
    ⦃fun s => s = s₀⦄
      classRuleOk (sharedOpsRuleR .verified (mkFEnv envR)) (mkFEnv envT) (mkFEnv envR) cvR n gen
    ⦃fun v s' => CSOKAll (.verified lim) s' ∧
      classRuleOk (pureOps (.verified lim)) (mkFEnv envT) (mkFEnv envR) cvR n gen = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, classRuleOk.eq_1] =>
    vcgen [classRuleOk, classRuleCheckS_spec (lim := lim) henvR envT hs] <;> finish

theorem classRulesOkS_spec {envR envT : Env}
    (henvR : EnvWF envR) {g : ClassGen} {recOf : Nat → Option Name} {cvR : ConstantVal}
    {c : Nat} :
    ∀ (xs : List ClassCtor) {s₀ : CState}, CSOKAll (.verified lim) s₀ →
      (Tot → Answers (classRulesOk (pureOps (.verified lim)) (mkFEnv envT) (mkFEnv envR) g recOf cvR c xs)) →
      ⦃fun s => s = s₀⦄
        classRulesOk (sharedOpsRuleR .verified (mkFEnv envR)) (mkFEnv envT) (mkFEnv envR) g
          recOf cvR c xs
      ⦃fun v s' => CSOKAll (.verified lim) s' ∧
        classRulesOk (pureOps (.verified lim)) (mkFEnv envT) (mkFEnv envR) g recOf cvR c xs =
          .ok v; FailsOnly Tot⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro _ hs _
    sym only [conleche_grind, classRulesOk] =>
      vcgen [classRulesOk.eq_def] <;> finish
  | cons x xs ih =>
    intro _ hs _
    sym only [conleche_grind, classRulesOk, unwrapOr.eq_1, unwrapOr.eq_2] =>
      vcgen [classRulesOk.eq_def, unwrapOr, classRuleOkS_spec (lim := lim) henvR envT, ih] <;> finish

theorem classRecsRulesOkS_spec {envR envT : Env}
    {g : ClassGen} {recOf : Nat → Option Name} :
    ∀ (cvs : List ConstantVal) (cs : List Nat) {s₀ : CState}, EnvWF envR → CSOKAll (.verified lim) s₀ →
      (Tot → Answers (classRecsRulesOk (pureOps (.verified lim)) (mkFEnv envT) (mkFEnv envR) g recOf cvs cs)) →
      ⦃fun s => s = s₀⦄
        classRecsRulesOk (sharedOpsRuleR .verified (mkFEnv envR)) (mkFEnv envT) (mkFEnv envR)
          g recOf cvs cs
      ⦃fun v s' => CSOKAll (.verified lim) s' ∧
        classRecsRulesOk (pureOps (.verified lim)) (mkFEnv envT) (mkFEnv envR) g recOf cvs
          cs = .ok v; FailsOnly Tot⦄ := by
  intro cvs
  induction cvs with
  | nil =>
    intro cs _ henvR hs _
    sym only [conleche_grind, classRecsRulesOk] =>
      vcgen [classRecsRulesOk.eq_def] <;> finish
  | cons cvG cvs ih =>
    intro cs
    cases cs with
    | nil =>
      intro _ henvR hs _
      sym only [conleche_grind, classRecsRulesOk] =>
        vcgen [classRecsRulesOk.eq_def] <;> finish
    | cons c cs =>
      intro _ henvR hs _
      sym only [conleche_grind, classRecsRulesOk] =>
        vcgen [classRecsRulesOk.eq_def, classRulesOkS_spec (lim := lim) (envT := envT) henvR,
          ih cs] <;> finish

/-! ### The stored recursors against the generated ones (task #431) -/

/-- A term without free variables is well scoped (the stored check's
guards). -/
theorem wscoped_zero_of_hasFvar_false {e : Expr} (h : e.hasFvar = false) : WScoped 0 e :=
  WScoped.of_not_hasFvar h


/-- **The stored type's domains against the generated one's**, simulated:
both telescopes opened at their own locals. -/
theorem recDomsAtS_spec (henv : EnvWF env) {rec : Name}
    {sfvs gfvs : List Expr}
    (hcs : ∀ (i : Nat) (x : Expr), sfvs[i]? = some x → WScoped i (Expr.fvarTypeD x))
    (hcg : ∀ (i : Nat) (x : Expr), gfvs[i]? = some x → WScoped i (Expr.fvarTypeD x)) :
    ∀ (k j : Nat) {s₀ : CState}, CSOK (.verified lim) false env s₀ →
      (Tot → Answers (recDomsAt (pureOps (.verified lim)) (mkFEnv env).env rec sfvs gfvs j k)) →
      ⦃fun st => st = s₀⦄ recDomsAt (sharedOpsC .verified (mkFEnv env)) (mkFEnv env).env rec sfvs gfvs j k
      ⦃fun v s' => CSOK (.verified lim) false env s' ∧
        recDomsAt (pureOps (.verified lim)) (mkFEnv env).env rec sfvs gfvs j k = .ok v; FailsOnly Tot⦄ := by
  intro k
  induction k with
  | zero =>
    intro j _ hs _
    sym only [conleche_grind, recDomsAt.eq_1, recDomsAt.eq_2] => vcgen [recDomsAt] <;> finish
  | succ k ih =>
    intro j _ hs _
    sym only [conleche_grind, recDomsAt.eq_2, recDomsAt.eq_1, unwrapOr] =>
      vcgen [recDomsAt, unwrapOr, defeqS_specF (lim := lim) henv, ih] <;> finish

/-- The two opened types, compared, simulated. -/
theorem recTyOpenedS_spec (henv : EnvWF env) {rec : Name}
    {n : Nat} {s g : Expr} (hws : WScoped 0 s) (hwg : WScoped 0 g) {s₀ : CState}
    (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers (recTyOpened (pureOps (.verified lim)) (mkFEnv env).env rec n (openPisAtFvars n s 0) (openPisAtFvars n g 0))) :
    ⦃fun st => st = s₀⦄
      recTyOpened (sharedOpsC .verified (mkFEnv env)) (mkFEnv env).env rec n (openPisAtFvars n s 0)
        (openPisAtFvars n g 0)
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧
      recTyOpened (pureOps (.verified lim)) (mkFEnv env).env rec n (openPisAtFvars n s 0)
        (openPisAtFvars n g 0) = .ok v; FailsOnly Tot⦄ := by
  cases hos : openPisAtFvars n s 0 with
  | none =>
    sym only [conleche_grind, recTyOpened] => vcgen [recTyOpened.eq_def] <;> finish
  | some qs =>
    obtain ⟨sfvs, srest⟩ := qs
    cases hog : openPisAtFvars n g 0 with
    | none =>
      sym only [conleche_grind, recTyOpened] => vcgen [recTyOpened.eq_def] <;> finish
    | some qg =>
      obtain ⟨gfvs, grest⟩ := qg
      have hcs : ∀ (i : Nat) (x : Expr), sfvs[i]? = some x → WScoped i (Expr.fvarTypeD x) :=
        fun i x hx => by simpa using openers_fvarTypeD_WScoped hos hws hx
      have hcg : ∀ (i : Nat) (x : Expr), gfvs[i]? = some x → WScoped i (Expr.fvarTypeD x) :=
        fun i x hx => by simpa using openers_fvarTypeD_WScoped hog hwg hx
      have hrs : WScoped n srest := by
        simpa using (ConLeche.openPisAtFvars_WScoped n s 0 hos hws).2
      have hrg : WScoped n grest := by
        simpa using (ConLeche.openPisAtFvars_WScoped n g 0 hog hwg).2
      sym only [conleche_grind, recTyOpened] =>
        vcgen [recTyOpened.eq_def, recDomsAtS_spec (lim := lim) henv hcs hcg, defeqS_specF (lim := lim) henv]
          <;> finish

/-- **The stored type's check**, simulated. -/
theorem recTyCheckS_spec (henv : EnvWF env) {rec : Name}
    {lps : List Name} {n : Nat} {s g : Expr} {s₀ : CState} (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers (recTyCheck (pureOps (.verified lim)) (mkFEnv env) rec lps n s g)) :
    ⦃fun st => st = s₀⦄
      recTyCheck (sharedOpsC .verified (mkFEnv env)) (mkFEnv env) rec lps n s g
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧
      recTyCheck (pureOps (.verified lim)) (mkFEnv env) rec lps n s g = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, recTyCheck.eq_1, → wscoped_zero_of_hasFvar_false] =>
    vcgen [recTyCheck, inferS_specF (lim := lim) henv, sortS_specF (lim := lim) henv,
      recTyOpenedS_spec (lim := lim) henv] <;> finish

/-- **One stored rule's check**, simulated. -/
theorem ruleAgreeS_spec (henv : EnvWF env)
    {rec ctor : Name} {lps : List Name} {s g : Expr} {s₀ : CState} (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers (ruleAgree (pureOps (.verified lim)) (mkFEnv env) rec ctor lps s g)) :
    ⦃fun st => st = s₀⦄
      ruleAgree (sharedOpsC .verified (mkFEnv env)) (mkFEnv env) rec ctor lps s g
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧
      ruleAgree (pureOps (.verified lim)) (mkFEnv env) rec ctor lps s g = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, ruleAgree.eq_1, → wscoped_zero_of_hasFvar_false] =>
    vcgen [ruleAgree, inferS_specF (lim := lim) henv, defeqS_specF (lim := lim) henv] <;> finish

/-- A rule's λ count (no operation), simulated. -/
theorem ruleBindsS_spec {rec : Name} {rP : Nat} {r : RecRule} {s₀ : CState}
    (hs : CSOK cfg false env s₀)
    (hG : Tot → Answers ((ruleBinds (m := CheckM) rec rP r))) :
    ⦃fun st => st = s₀⦄ ruleBinds (m := CheckCM) rec rP r
    ⦃fun v s' => CSOK cfg false env s' ∧ (ruleBinds (m := CheckM) rec rP r) = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, ruleBinds.eq_1] =>
    vcgen [ruleBinds] <;> finish

theorem streamRulesCheckS_spec (henv : EnvWF env)
    {rec : Name} {lps : List Name} {rP : Nat} :
    ∀ (rs : List RecRule) (gs : List Expr) {s₀ : CState}, CSOK (.verified lim) false env s₀ →
      (Tot → Answers (streamRulesCheck (pureOps (.verified lim)) (mkFEnv env) rec lps rP rs gs)) →
      ⦃fun st => st = s₀⦄
        streamRulesCheck (sharedOpsC .verified (mkFEnv env)) (mkFEnv env) rec lps rP rs gs
      ⦃fun v s' => CSOK (.verified lim) false env s' ∧
        streamRulesCheck (pureOps (.verified lim)) (mkFEnv env) rec lps rP rs gs = .ok v; FailsOnly Tot⦄ := by
  intro rs
  induction rs with
  | nil =>
    intro gs _ hs
    cases gs <;>
    sym only [conleche_grind, streamRulesCheck] =>
      vcgen [streamRulesCheck.eq_def] <;> finish
  | cons r rs ih =>
    intro gs
    cases gs with
    | nil =>
      intro _ hs _
      sym only [conleche_grind, streamRulesCheck] =>
        vcgen [streamRulesCheck.eq_def] <;> finish
    | cons g gs =>
      intro _ hs _
      sym only [conleche_grind, streamRulesCheck] =>
        vcgen [streamRulesCheck.eq_def, ruleBindsS_spec (cfg := (.verified lim)) (env := env),
          ruleAgreeS_spec (lim := lim) henv, ih gs] <;> finish

/-- The stored recursors' comparison, simulated. -/
theorem streamRecCompareS_spec (henv : EnvWF env)
    {rc : RecShape} {g : ConstantVal × TargetMajor × List Expr} {s₀ : CState}
    (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers (streamRecCompare (pureOps (.verified lim)) (mkFEnv env) rc g)) :
    ⦃fun st => st = s₀⦄
      streamRecCompare (sharedOpsC .verified (mkFEnv env)) (mkFEnv env) rc g
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧
      streamRecCompare (pureOps (.verified lim)) (mkFEnv env) rc g = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, streamRecCompare.eq_1] =>
    vcgen [streamRecCompare, recTyCheckS_spec (lim := lim) henv, streamRulesCheckS_spec (lim := lim) henv] <;> finish

/-- The stored rules' shape (no operation), simulated. -/
theorem streamRulesShapeS_spec {rec : Name} :
    ∀ (rs : List RecRule) (cs : List (ConstantVal × Nat)) {s₀ : CState}, CSOK cfg false env s₀ →
      (Tot → Answers ((streamRulesShape (m := CheckM) rec rs cs))) →
      ⦃fun st => st = s₀⦄ streamRulesShape (m := CheckCM) rec rs cs
      ⦃fun v s' => CSOK cfg false env s' ∧ (streamRulesShape (m := CheckM) rec rs cs) = .ok v; FailsOnly Tot⦄
          := by
  intro rs
  induction rs with
  | nil =>
    intro cs _ hs
    cases cs <;>
    sym only [conleche_grind, streamRulesShape] =>
      vcgen [streamRulesShape.eq_def] <;> finish
  | cons r rs ih =>
    intro cs
    cases cs with
    | nil =>
      intro _ hs _
      sym only [conleche_grind, streamRulesShape] =>
        vcgen [streamRulesShape.eq_def] <;> finish
    | cons c cs =>
      intro _ hs _
      sym only [conleche_grind, streamRulesShape] =>
        vcgen [streamRulesShape.eq_def, ih cs] <;> finish

/-- The records' K flags: the check reads no state, at the cached
driver as at the pure one. -/
theorem streamKCheck_run {p : BlockShape} :
    ∀ {recs : List RecShape} {out : List (ConstantVal × TargetMajor × List Expr)}
      {s s' : CState} {u : PUnit},
      streamKCheck (m := CheckCM) p recs out s = .ok (u, s') →
      s' = s ∧ streamKCheck (m := CheckM) p recs out = .ok ()
  | [], _, _, _, _, h => by
    simp only [streamKCheck, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨h.2.symm, rfl⟩
  | _ :: _, [], _, _, _, h => by
    simp only [streamKCheck, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨h.2.symm, rfl⟩
  | rc :: rcs, g :: gs, s, s', u, h => by
    unfold streamKCheck at h ⊢
    by_cases hr : (p.noRules && !rc.rules.isEmpty) = true
    · simp [hr, Bind.bind, StateT.bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
        StateT.lift, liftM, monadLift, MonadLift.monadLift, instMonadExceptOfMonadExceptOf] at h
    simp only [hr, Bool.false_eq_true, reduceIte] at h ⊢
    by_cases hk : (rc.isK == recKExpected p g.2.1) = true
    · simp only [hk, Bool.not_true, reduceIte, pure, StateT.pure, Except.pure, Bind.bind,
        StateT.bind, Except.bind, Bool.false_eq_true, bind_pure_comp, pure_bind] at h ⊢
      exact streamKCheck_run h
    · simp only [Bool.not_eq_true] at hk
      simp [hk, Bind.bind, StateT.bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
        StateT.lift, liftM, monadLift, MonadLift.monadLift, instMonadExceptOfMonadExceptOf] at h

/-- The stored recursors' checks, simulated. -/
theorem streamRecCheckS_spec (henv : EnvWF env)
    {rc : RecShape} {g : ConstantVal × TargetMajor × List Expr} {s₀ : CState}
    (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers (streamRecCheck (pureOps (.verified lim)) (mkFEnv env) rc g)) :
    ⦃fun st => st = s₀⦄
      streamRecCheck (sharedOpsC .verified (mkFEnv env)) (mkFEnv env) rc g
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧
      streamRecCheck (pureOps (.verified lim)) (mkFEnv env) rc g = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, streamRecCheck.eq_1] =>
    vcgen [streamRecCheck, streamRulesShapeS_spec (cfg := (.verified lim)) (env := env),
      streamRecCompareS_spec (lim := lim) henv] <;> finish

theorem streamRecsCheckS_spec (henv : EnvWF env) :
    ∀ (recs : List RecShape) (out : List (ConstantVal × TargetMajor × List Expr))
      {s₀ : CState}, CSOK (.verified lim) false env s₀ →
      (Tot → Answers (streamRecsCheck (pureOps (.verified lim)) (mkFEnv env) recs out)) →
      ⦃fun st => st = s₀⦄
        streamRecsCheck (sharedOpsC .verified (mkFEnv env)) (mkFEnv env) recs out
      ⦃fun v s' => CSOK (.verified lim) false env s' ∧
        streamRecsCheck (pureOps (.verified lim)) (mkFEnv env) recs out = .ok v; FailsOnly Tot⦄ := by
  intro recs
  induction recs with
  | nil =>
    intro out _ hs _
    sym only [conleche_grind, streamRecsCheck] =>
      vcgen [streamRecsCheck.eq_def] <;> finish
  | cons rc rcs ih =>
    intro out
    cases out with
    | nil =>
      intro _ hs _
      sym only [conleche_grind, streamRecsCheck] =>
        vcgen [streamRecsCheck.eq_def] <;> finish
    | cons g gs =>
      intro _ hs _
      sym only [conleche_grind, streamRecsCheck] =>
        vcgen [streamRecsCheck.eq_def, streamRecCheckS_spec (lim := lim) henv, ih gs] <;> finish

/-! ## 3. The assembly -/

/-- The seeds' parameters: every OUTSIDE class's, moved to the walk's
representation. -/
theorem mem_classSeeds {ctx : NestCtx} {holes : List Expr} {Ms : List TargetMajor}
    {s : NestKey × Nat} (h : s ∈ classSeeds ctx holes Ms) :
    ∃ M ∈ Ms, M.member = none ∧ s = nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc := by
  simp only [classSeeds, List.mem_filterMap] at h
  obtain ⟨M, hM, hs⟩ := h
  split at hs
  · rename_i hn
    exact ⟨M, hM, Option.isNone_iff_eq_none.mp hn, (Option.some.inj hs).symm⟩
  · exact nomatch hs

/-- The rule-less recursors' environment the rule stage infers at. -/
@[expose] def ruleEnv (p : BlockShape) (Ms : List TargetMajor) (cvGs : List ConstantVal)
    (recCls : List Nat) (env : Env) : Env :=
  consBlockRecsBare p 0 ((cvGs.zip recCls).map fun (cv, c) => (cv, (Ms.getD c default).nIdx)) env

theorem classFeR_mkFEnv (p : BlockShape) (Ms : List TargetMajor) (cvGs : List ConstantVal)
    (recCls : List Nat) (env : Env) :
    classFeR p Ms cvGs recCls (mkFEnv env) = mkFEnv (ruleEnv p Ms cvGs recCls env) :=
  consBlockRecsBareF_mkFEnv p 0 _ env

/-- **The rule-less generated recursors' environment is well formed**:
every recursor's generated type passed `classConstOk`. -/
theorem envWF_ruleEnv {env₂ : Env} (henv₂ : EnvWF env₂) {p : BlockShape} {g : ClassGen}
    {k : Nat} {cvRis : List ConstantVal} {cls : List Nat} {cvGs : List ConstantVal}
    (h : classRecTysOk (pureOps cfg) (mkFEnv env₂) g k p.recs cvRis cls = .ok cvGs)
    (Ms : List TargetMajor) (recCls : List Nat) :
    EnvWF (ruleEnv p Ms cvGs recCls env₂) := by
  obtain ⟨hlenG, hallG⟩ := classRecTysOk_run h
  have key : ∀ c ∈ (cvGs.zip recCls).map (fun (x : ConstantVal × Nat) => (x.1, (Ms.getD x.2 default).nIdx)),
      classConstOk (pureOps cfg) (mkFEnv env₂) c.1 = .ok () := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    obtain ⟨i, hi⟩ := List.getElem?_of_mem (List.of_mem_zip hx).1
    have hil : i < p.recs.length := by
      rw [← hlenG]; exact (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨c, cvG, -, hcvG, ⟨R⟩⟩ := hallG i _ (List.getElem?_eq_getElem hil)
    rw [hi] at hcvG
    obtain rfl := Option.some.inj hcvG
    exact R.hcv
  refine envWF_consBlockRecsBare henv₂ (fun c hc => ?_) (fun c hc => ?_)
  · exact classConstOk_typeWF (key c hc)
  · exact classConstOk_litShapeAt (key c hc)
grind_pattern [conleche_grind] envWF_ruleEnv =>
  classRecTysOk (pureOps cfg) (mkFEnv env₂) g k p.recs cvRis cls, ruleEnv p Ms cvGs recCls env₂

theorem listAll_targetMajScoped {nP : Nat} {Ms : List TargetMajor}
    (h : ListAll (ClassMajScoped nP) Ms) : ListAll TargetMajScoped Ms :=
  fun M hM => (h M hM).1

/-- The formers' types are closed (stated eta-reduced, as the stage's
unfolding leaves them). -/
theorem allWS_types {formers : List ConstantVal} (hT : ListAll TyClosed formers) :
    AllWS 0 (formers.map ConstantVal.type) := by
  intro t ht
  obtain ⟨cv, hcv, rfl⟩ := List.mem_map.mp ht
  exact hT cv hcv

/-- **The generated recursor stage at the cached driver, simulated**:
from an invariant state of the constructors' environment to a residue,
on the pass's classes (scoped, `ClassMajScoped`) and table. -/
theorem genRecCheckS_spec {env₂ : Env}
    (henv₂ : EnvWF env₂) {p : BlockShape} {nestedBit : Bool} {params : List Expr}
    {tbl : List NestCtorNf} {rd : ClassRead} {Ms₀ : List TargetMajor}
    (hMs₀ : ListAll (ClassMajScoped p.nP) Ms₀) {block : List ConstantInfo}
    (hT : ListAll TyClosed p.formers) {s₀ : CState} (hs : CSOK (.verified lim) false env₂ s₀)
    (hG : Tot → Answers (genRecCheck (pureOps (.verified lim)) (mkFEnv env₂) p nestedBit params tbl rd Ms₀ block)) :
    ⦃fun s => s = s₀⦄
      genRecCheckC .verified (mkFEnv env₂) p nestedBit params tbl rd Ms₀ block
    ⦃fun v s' => DeclStateOK lim s' ∧
      genRecCheck (pureOps (.verified lim)) (mkFEnv env₂) p nestedBit params tbl
        rd Ms₀ block = .ok v; FailsOnly Tot⦄ := by
  -- the parts at the shared operations, and the cached rule stage at the overlay,
  -- which answers as the pushed rule-less recursors do
  unfold genRecCheckC
  simp only [classStreamRecsC_eq, classesNfsC_eq, classesCtorsC_eq, classFormerTyC_eq,
    ClassGen.prefixBindersC_eq, classRecTysOkC_eq, classRecsRulesOkC_eq,
    classRecsRulesOk_classFeROvl .verified (fe := mkFEnv env₂) rfl]
  simp only [classFeR_mkFEnv, mkFEnv_env]
  -- `gen`: the pure side, evaluated bind by bind, through eleven binds and three guards
  sym only [conleche_grind, genRecCheck.eq_1, unwrapOr.eq_1, unwrapOr.eq_2, classFeR_mkFEnv, mkFEnv_env,
      listAll_targetMajScoped hMs₀, → csok_levels, → CSOKAll.levels] =>
    vcgen [genRecCheck, unwrapOr, flushC, targetRecPinsS_spec (cfg := (.verified lim)) (env := env₂),
      classStreamRecsS_spec (lim := lim) henv₂, classesNfsS_spec (lim := lim) henv₂ (allWS_types hT),
      classesCtorsS_spec (lim := lim) henv₂ (allWS_types hT),
      classFormerTysS_spec (lim := lim) henv₂,
      classRecTysOkS_spec (lim := lim) henv₂, classRecsRulesOkS_spec (lim := lim) (envT := env₂)] <;>
      finish (gen := 12)

/-- **The generated recursor stage at the cached driver** is reproduced
by the pure stage. -/
theorem genRecCheckS_run {env₂ : Env}
    (henv₂ : EnvWF env₂) {p : BlockShape} {nestedBit : Bool} {params : List Expr}
    {tbl : List NestCtorNf} {rd : ClassRead} {Ms₀ : List TargetMajor}
    (hMs₀ : ∀ M ∈ Ms₀, ClassMajScoped p.nP M) {block : List ConstantInfo}
    (hT : ∀ cv ∈ p.formers, WScoped 0 cv.type)
    {s₀ : CState} (hs : CSOK (.verified lim) false env₂ s₀) {out : List (ConstantVal × TargetMajor × List
        Expr)}
    {s' : CState}
    (h : genRecCheckC .verified (mkFEnv env₂) p nestedBit params tbl rd Ms₀ block
      s₀ = .ok (out, s')) :
    DeclStateOK lim s' ∧ genRecCheck (pureOps (.verified lim)) (mkFEnv env₂) p nestedBit params tbl
      rd Ms₀ block = .ok out :=
  triple_iff_run.mp (triple_sound (genRecCheckS_spec (lim := lim) henv₂ hMs₀ hT hs False.elim)) out s' h

/-! ## The install after the pass, at the cached driver -/

/-- Each generated recursor passed a constant's check. -/
theorem genRecCheck_outShape {fe : FEnv} {env : Env} {p : BlockShape} {nestedBit : Bool}
    {params : List Expr} {tbl : List NestCtorNf} {rd : ClassRead} {Ms₀ : List TargetMajor} {block : List ConstantInfo}
    {out : List (ConstantVal × TargetMajor × List Expr)} (hfe : fe = mkFEnv env)
    (h : genRecCheck (pureOps cfg) fe p nestedBit params tbl rd Ms₀ block
      = .ok out) : ∀ o ∈ out, LitShapeAt o.1 := by
  subst hfe
  obtain ⟨R⟩ := genRecCheck_run h
  obtain ⟨hlenG, hallG⟩ := classRecTysOk_run R.hcvGs
  obtain ⟨hlenO, hallO⟩ := classRecsRulesOk_run R.hrules
  intro o ho
  obtain ⟨i, hi⟩ := List.getElem?_of_mem ho
  have hil : i < out.length := (List.getElem?_eq_some_iff.mp hi).1
  have hir : i < p.recs.length := by
    rw [← hlenG]; omega
  obtain ⟨c, cvG, hc, hG, ⟨T⟩⟩ := hallG i _ (List.getElem?_eq_getElem hir)
  obtain ⟨rhss, hoi, -⟩ := hallO i cvG c hG hc
  rw [hi] at hoi
  obtain rfl := Option.some.inj hoi
  exact classConstOk_litShapeAt T.hcv

/-- **The stored family's environment is well-formed**: every stored
recursor type is a checked generated constant's (`classConstOk`), every
stored rule a generated rule closed, at the recursor's level parameters
and resolved at the rule-less recursors' environment (`classRuleOk`), and
an outside class's `.nested` datum reads off the stored type
(`genStage_nestedRead`, at the block's canonical parameters and the
classes' checked parameters). -/
theorem genRecCheck_outFacts {env₂ : Env} {p : BlockShape}
    {nestedBit : Bool} {params : List Expr} {tbl : List NestCtorNf} {rd : ClassRead}
    {Ms₀ : List TargetMajor} {block : List ConstantInfo}
    {out : List (ConstantVal × TargetMajor × List Expr)}
    (h : genRecCheck (pureOps cfg) (mkFEnv env₂) p nestedBit params tbl rd Ms₀
      block = .ok out) (hpl : params.length = p.nP)
    (hMs₀ : ∀ M ∈ Ms₀, ClassOutParams p.nP M) :
    (∀ t ∈ out, t.1.type.hasFvar = false ∧
      t.1.type.allLevelParamsDefined t.1.levelParams = true ∧
      t.1.type.constsResolve env₂ = true ∧
      t.1.type.looseBVarsBounded 0 = true ∧
      ∀ rhs ∈ t.2.2, rhs.hasFvar = false ∧
        rhs.allLevelParamsDefined t.1.levelParams = true ∧
        rhs.constsResolve (consBlockRecsBare p 0 (out.map fun t => (t.1, t.2.1.nIdx)) env₂)
          = true ∧
        rhs.looseBVarsBounded 0 = true) ∧
    (∀ i t, out[i]? = some t → t.2.1.member = none →
      NestedRead (·.constsResolve env₂) t.1.levelParams t.1.type (p.majorIdxAt i)
        (p.rulePrefixAt i) t.2.1.nPc t.2.1.lvls
        (t.2.1.ds.map (Expr.abstractPrefix (p.rulePrefixAt i) 0))) := by
  obtain ⟨R⟩ := genRecCheck_run h
  have hcvGs := R.hcvGs
  have hrules := R.hrules
  obtain ⟨hlenG, hallG⟩ := classRecTysOk_run hcvGs
  obtain ⟨hlenO, hallO⟩ := classRecsRulesOk_run hrules
  -- every stored entry: a generated constant, its class, its rules
  have hat : ∀ (i : Nat) (o : ConstantVal × TargetMajor × List Expr), out[i]? = some o →
      ∃ rc c cvG, rd.recCls[i]? = some c ∧ R.cvGs[i]? = some cvG ∧
        o = (cvG, R.Ms.getD c default, o.2.2) ∧
        Nonempty (ClassRecTyRun cfg (mkFEnv env₂) R.g p.k rc c cvG) ∧
        classRulesOk (pureOps cfg) (mkFEnv env₂)
          (classFeR p R.Ms R.cvGs rd.recCls (mkFEnv env₂)) R.g
          (classRecOf rd.recCls R.cvGs) cvG
          c (R.ctors.getD c []) = .ok o.2.2 := by
    intro i o ho
    have hil : i < p.recs.length := by
      have := (List.getElem?_eq_some_iff.mp ho).1; rw [hlenO] at this; omega
    obtain ⟨c, cvG, hc, hG, T⟩ := hallG i p.recs[i] (List.getElem?_eq_getElem hil)
    obtain ⟨rhss, hoi, hr⟩ := hallO i cvG c hG hc
    rw [ho] at hoi
    obtain rfl := Option.some.inj hoi
    exact ⟨_, c, cvG, hc, hG, rfl, T, hr⟩
  have hbare : out.map (fun t => (t.1, t.2.1.nIdx))
      = (R.cvGs.zip rd.recCls).map fun q => (q.1, (R.Ms.getD q.2 default).nIdx) := by
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_map]
    cases ho : out[i]? with
    | none =>
      have : (R.cvGs.zip rd.recCls)[i]? = none := by
        rw [List.getElem?_eq_none_iff] at ho ⊢; simp only [List.length_zip]; omega
      simp [this]
    | some o =>
      obtain ⟨rc, c, cvG, hc, hG, ho', -, -⟩ := hat i o ho
      have hz : (R.cvGs.zip rd.recCls)[i]? = some (cvG, c) :=
        List.getElem?_zip_eq_some.mpr ⟨hG, hc⟩
      rw [ho']
      simp [hz]
  have hfeR : classFeR p R.Ms R.cvGs rd.recCls (mkFEnv env₂)
      = mkFEnv (consBlockRecsBare p 0 (out.map fun t => (t.1, t.2.1.nIdx)) env₂) := by
    unfold classFeR
    rw [consBlockRecsBareF_mkFEnv, hbare]
  refine ⟨fun o ho => ?_, fun i t ht hm => genStage_nestedRead R hpl hMs₀ ht hm⟩
  obtain ⟨i, hoi⟩ := List.getElem?_of_mem ho
  obtain ⟨rc, c, cvG, -, -, ho', ⟨T⟩, hr⟩ := hat i o hoi
  obtain ⟨g1, g2, g3, g4⟩ := classConstOk_typeWF T.hcv
  rw [ho']
  refine ⟨g1, g2, g3, g4, fun rhs hrhs => ?_⟩
  obtain ⟨hlenR, hallR⟩ := classRulesOk_run hr
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hrhs
  have hjl : j < (R.ctors.getD c []).length := by
    have := (List.getElem?_eq_some_iff.mp hj).1; rw [hlenR] at this; exact this
  obtain ⟨gen, rhs', hrhs', -, ⟨Q⟩⟩ := hallR j _ (List.getElem?_eq_getElem hjl)
  rw [hj] at hrhs'
  obtain rfl := Option.some.inj hrhs'
  have hres := Q.hres
  rw [hfeR] at hres
  simp only [constsResolveF_eq] at hres
  refine ⟨by rw [Q.hout]; exact Q.hfv, Q.hlp, hres, by rw [Q.hout]; exact Q.hbv⟩

theorem genRecCheck_recsWF {env₂ : Env} (henv₂ : EnvWF env₂) {p : BlockShape}
    {nestedBit : Bool} {params : List Expr} {tbl : List NestCtorNf} {rd : ClassRead}
    {Ms₀ : List TargetMajor} {block : List ConstantInfo}
    {out : List (ConstantVal × TargetMajor × List Expr)}
    (h : genRecCheck (pureOps cfg) (mkFEnv env₂) p nestedBit params tbl rd Ms₀
      block = .ok out) (hpl : params.length = p.nP)
    (hMs₀ : ∀ M ∈ Ms₀, ClassOutParams p.nP M) :
    EnvWF (consBlockRecsT p 0 out env₂) := by
  obtain ⟨R⟩ := genRecCheck_run h
  refine envWF_consBlockRecsT henv₂ (genRecCheck_outFacts h hpl hMs₀).1
    (genRecCheck_outFacts h hpl hMs₀).2 (fun i t ht j rhs ctor hrhs hctor => ?_)
    (genRecCheck_outShape rfl h)
  have hr : (tgtRs out)[i]? = some (t.1, t.2.2, t.2.1.nIdx, t.2.1.ctors) := by
    simp [tgtRs, List.getElem?_map, ht]
  exact genStageRuleBinds R hr hctor hrhs

/-- **The rule-less generated recursors' environment is well-formed** (where the stream's
recursors are compared): every type a checked generated constant's. -/
theorem genRecCheck_bareWF {env₂ : Env} (henv₂ : EnvWF env₂) {p : BlockShape}
    {nestedBit : Bool} {params : List Expr} {tbl : List NestCtorNf} {rd : ClassRead}
    {Ms₀ : List TargetMajor} {block : List ConstantInfo}
    {out : List (ConstantVal × TargetMajor × List Expr)}
    (h : genRecCheck (pureOps cfg) (mkFEnv env₂) p nestedBit params tbl rd Ms₀
      block = .ok out) :
    EnvWF (consBlockRecsBare p 0 (out.map fun t => (t.1, t.2.1.nIdx)) env₂) := by
  obtain ⟨R⟩ := genRecCheck_run h
  obtain ⟨hlenG, hallG⟩ := classRecTysOk_run R.hcvGs
  obtain ⟨hlenO, hallO⟩ := classRecsRulesOk_run R.hrules
  -- every generated recursor passed a constant's check
  have hok : ∀ o ∈ out, classConstOk (pureOps cfg) (mkFEnv env₂) o.1 = .ok () := by
    intro o ho
    obtain ⟨i, hi⟩ := List.getElem?_of_mem ho
    have hil : i < out.length := (List.getElem?_eq_some_iff.mp hi).1
    have hir : i < p.recs.length := by
      rw [← hlenG]; omega
    obtain ⟨c, cvG, hc, hG, ⟨T⟩⟩ := hallG i _ (List.getElem?_eq_getElem hir)
    obtain ⟨rhss, hoi, -⟩ := hallO i cvG c hG hc
    rw [hi] at hoi
    obtain rfl := Option.some.inj hoi
    exact T.hcv
  refine envWF_consBlockRecsBare henv₂ (fun c hc => ?_) (fun c hc => ?_)
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    exact classConstOk_typeWF (hok t ht)
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    exact classConstOk_litShapeAt (hok t ht)

/-- The stream's recursor constants, checked at the constructors'
environment: each type closed, at its level parameters, resolving. -/
theorem classStreamRecs_typeWF {env : Env} :
    ∀ {recs : List RecShape} {cvs : List ConstantVal},
      classStreamRecs (pureOps cfg) (mkFEnv env) recs = .ok cvs →
      ∀ rc ∈ recs, rc.cvR.type.hasFvar = false ∧
        rc.cvR.type.allLevelParamsDefined rc.cvR.levelParams = true ∧
        rc.cvR.type.constsResolve env = true ∧
        rc.cvR.type.looseBVarsBounded 0 = true
  | [], _, _ => fun rc h => nomatch h
  | rc :: rcs, cvs, h => by
    unfold classStreamRecs at h
    obtain ⟨u, hu, h⟩ := exceptBind_ok h
    obtain ⟨xs, hxs, -⟩ := exceptBind_ok h
    cases u
    intro rc' hrc'
    rcases List.mem_cons.mp hrc' with rfl | hm
    · rw [checkConstantValF_eq] at hu
      exact checkConstantVal_typeWF hu
    · exact classStreamRecs_typeWF hxs rc' hm

/-- Each generated recursor is its record's constant at the generated
type. -/
theorem genRecCheck_outCv {fe : FEnv} {p : BlockShape} {nestedBit : Bool} {params : List Expr}
    {tbl : List NestCtorNf} {rd : ClassRead} {Ms₀ : List TargetMajor} {block : List ConstantInfo}
    {out : List (ConstantVal × TargetMajor × List Expr)}
    (h : genRecCheck (pureOps cfg) fe p nestedBit params tbl rd Ms₀ block
      = .ok out) :
    out.length = p.recs.length ∧
    ∀ (i : Nat) (rc : RecShape) (o : ConstantVal × TargetMajor × List Expr),
      p.recs[i]? = some rc → out[i]? = some o → o.1 = { rc.cvR with type := o.1.type } := by
  obtain ⟨R⟩ := genRecCheck_run h
  obtain ⟨hlenG, hallG⟩ := classRecTysOk_run R.hcvGs
  obtain ⟨hlenO, hallO⟩ := classRecsRulesOk_run R.hrules
  refine ⟨?_, fun i rc o hrc ho => ?_⟩
  · have hge : p.recs.length ≤ rd.recCls.length := by
      cases hp : p.recs.length with
      | zero => exact Nat.zero_le _
      | succ n =>
        obtain ⟨c, -, hc, -⟩ := hallG n p.recs[n] (List.getElem?_eq_getElem (by omega))
        have := (List.getElem?_eq_some_iff.mp hc).1
        omega
    rw [hlenO, hlenG]
    exact Nat.min_eq_left hge
  obtain ⟨c, cvG, hc, hG, ⟨T⟩⟩ := hallG i rc hrc
  obtain ⟨rhss, hoi, -⟩ := hallO i cvG c hG hc
  rw [ho] at hoi
  obtain rfl := Option.some.inj hoi
  have := T.hcvG
  simp only
  rw [this]

/-- The records' pins: no recursor takes a reserved name. -/
theorem targetRecPins_unreserved {p : BlockShape} {block : List ConstantInfo}
    (h : targetRecPins (m := CheckM) p block = .ok ()) :
    ∀ rc ∈ p.recs, reservedRecName rc.cvR.name = false := by
  unfold targetRecPins at h
  by_cases h1 : blockRecLpsOk p = true
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : blockRecNamesUnreserved p = true
    · intro rc hrc
      have := List.all_eq_true.mp h2 rc hrc
      exact eq_of_beq (by simpa using this)
    · simp [h2, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp [h1, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

/-- No generated recursor takes a reserved name. -/
theorem genRecCheck_out_unreserved {fe : FEnv} {p : BlockShape} {nestedBit : Bool}
    {params : List Expr} {tbl : List NestCtorNf} {rd : ClassRead} {Ms₀ : List TargetMajor} {block : List ConstantInfo}
    {out : List (ConstantVal × TargetMajor × List Expr)}
    (h : genRecCheck (pureOps cfg) fe p nestedBit params tbl rd Ms₀ block
      = .ok out) :
    ∀ o ∈ out, reservedRecName o.1.name = false := by
  obtain ⟨R⟩ := genRecCheck_run h
  obtain ⟨hlen, hcv⟩ := genRecCheck_outCv h
  intro o ho
  obtain ⟨i, hi⟩ := List.getElem?_of_mem ho
  have hil : i < p.recs.length := by
    have := (List.getElem?_eq_some_iff.mp hi).1; omega
  have hrc : p.recs[i]? = some p.recs[i] := List.getElem?_eq_getElem hil
  rw [hcv i _ o hrc hi]
  exact targetRecPins_unreserved R.pins _ (List.getElem_mem hil)

/-- **The stream's recursors are well formed**: each record's type
is the record's, checked as a constant at the constructors' environment
(`classStreamRecs`); each stored right-hand side is the generated one or
passed `ruleAgree`'s guards; an auxiliary recursor's stored type reads
its firing data (`streamNestedOk`). -/
theorem streamRecs_recsWF {env₂ : Env} (henv₂ : EnvWF env₂) {p : BlockShape}
    {nestedBit : Bool} {params : List Expr} {tbl : List NestCtorNf} {rd : ClassRead}
    {Ms₀ : List TargetMajor} {block : List ConstantInfo}
    {out : List (ConstantVal × TargetMajor × List Expr)}
    (h : genRecCheck (pureOps cfg) (mkFEnv env₂) p nestedBit params tbl rd Ms₀
      block = .ok out) (hpl : params.length = p.nP)
    (hMs₀ : ∀ M ∈ Ms₀, ClassOutParams p.nP M)
    (hS : streamRecsCheck (pureOps cfg)
      (mkFEnv (consBlockRecsBare p 0 (out.map fun t => (t.1, t.2.1.nIdx)) env₂)) p.recs (p.ruleOut out)
        = .ok ()) :
    EnvWF (consBlockRecsT p 0 (streamRecs p.recs out) env₂) := by
  obtain ⟨hF, hN⟩ := genRecCheck_outFacts h hpl hMs₀
  obtain ⟨hlenO, hcv⟩ := genRecCheck_outCv h
  obtain ⟨R⟩ := genRecCheck_run h
  have hstream := classStreamRecs_typeWF R.hcvRis
  obtain ⟨-, hallS₀⟩ := streamRecsCheck_inv hS
  have hallS : ∀ (i : Nat) (rc : RecShape) (g : ConstantVal × TargetMajor × List Expr),
      p.recs[i]? = some rc → out[i]? = some g →
      streamNestedOk rc.cvR.type rc.mI rc.rP (generatedFire g.2.1 rc.rP) = true ∧
        (rc.rules = [] ∨ streamRecCheck (pureOps cfg)
          (mkFEnv (consBlockRecsBare p 0 (out.map fun t => (t.1, t.2.1.nIdx)) env₂)) rc g
            = .ok ()) :=
    fun i rc g hrc hg => streamRecCheck_of_ruleOut (p := p)
      (hallS₀ i rc _ hrc (by rw [ruleOut_getElem?, hg]; rfl))
  have hnames : (streamRecs p.recs out).map (·.1.name) = out.map (·.1.name) :=
    streamRecs_map_name hlenO
  -- resolution at the generated bare cons transfers to the stored bare cons
  have hresG : ∀ e : Expr,
      e.constsResolve (consBlockRecsBare p 0 (out.map fun t => (t.1, t.2.1.nIdx)) env₂) = true →
      e.constsResolve (consBlockRecsBare p 0
        ((streamRecs p.recs out).map fun t => (t.1, t.2.1.nIdx)) env₂) = true :=
    fun e he => Expr.constsResolve_of_find
      (isSome_consBlockRecsBare_bare (fun _ hn => hn)
        (by simp only [List.map_map, Function.comp_def]; exact hnames.symm)) he
  have hshS : ∀ t ∈ streamRecs p.recs out, LitShapeAt t.1 := by
    intro t ht
    obtain ⟨i, hti⟩ := List.getElem?_of_mem ht
    obtain ⟨rc, g, hrc, hg, rfl⟩ := streamRecs_getElem? hti
    have hgcv := hcv i rc g hrc hg
    have hrcS : LitShapeAt rc.cvR :=
      litShapeAt_of_reservedRec (targetRecPins_unreserved R.pins rc (List.mem_of_getElem? hrc))
    have e : ({ g.1 with type := rc.cvR.type } : ConstantVal) = rc.cvR := by rw [hgcv]
    show LitShapeAt ({ g.1 with type := rc.cvR.type } : ConstantVal)
    rw [e]
    exact hrcS
  refine envWF_consBlockRecsT henv₂ (fun t ht => ?_) (fun i t ht hm => ?_)
    (fun i t ht j rhs ctor hrhs hctor => ?_) hshS
  · obtain ⟨i, hti⟩ := List.getElem?_of_mem ht
    obtain ⟨rc, g, hrc, hg, rfl⟩ := streamRecs_getElem? hti
    have hgcv := hcv i rc g hrc hg
    obtain ⟨g1, g2, g3, g4, grhs⟩ := hF g (List.mem_of_getElem? hg)
    obtain ⟨s1, s2, s3, s4⟩ := hstream rc (List.mem_of_getElem? hrc)
    have hlps : g.1.levelParams = rc.cvR.levelParams := by rw [hgcv]
    refine ⟨s1, by simp only; rw [hlps]; exact s2, s3, s4, fun rhs hrhs => ?_⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrhs
    obtain hnil | hchk := (hallS i rc g hrc hg).2
    · rw [hnil] at hr; exact nomatch hr
    obtain ⟨-, -, hcmp⟩ := streamRecCheck_inv hchk
    obtain ⟨-, hrules⟩ := streamRecCompare_inv hcmp
    obtain ⟨hlenR, hallR⟩ := streamRulesCheck_inv hrules
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hr
    obtain ⟨gk, hgk⟩ : ∃ gk, g.2.2[k]? = some gk := by
      have := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rcases (hallR k r gk hk hgk).2 with heq | hag
    · obtain ⟨r1, r2, r3, r4⟩ := grhs gk (List.mem_of_getElem? hgk)
      rw [heq]
      exact ⟨r1, r2, hresG _ r3, r4⟩
    · obtain ⟨a1, a2, -, a4, a5, -⟩ := ruleAgree_inv hag
      refine ⟨a2, a4, hresG _ ?_, a1⟩
      simpa [constsResolveF_eq] using a5
  · obtain ⟨rc, g, hrc, hg, rfl⟩ := streamRecs_getElem? ht
    have hgcv := hcv i rc g hrc hg
    obtain ⟨n1, n2, n3, -, -, -, -, -, -, -, n4⟩ := hN i g hg hm
    have hn := (hallS i rc g hrc hg).1
    have hmI : p.majorIdxAt i = rc.mI := by
      simp only [BlockShape.majorIdxAt, List.getD_eq_getElem?_getD, hrc, Option.getD_some]
    have hrP : p.rulePrefixAt i = rc.rP := by
      simp only [BlockShape.rulePrefixAt, List.getD_eq_getElem?_getD, hrc, Option.getD_some]
    simp only at hm
    simp only [generatedFire, auxRuleFire] at hn
    rw [hm] at hn
    obtain ⟨pre, dom, body, D, e1, e2, e3⟩ := streamNestedOk_read hn
    have hlps : g.1.levelParams = rc.cvR.levelParams := by rw [hgcv]
    refine ⟨n1, ?_, ?_, pre, dom, body, D, ?_, e2, ?_, n4⟩
    · simp only; rw [hlps]; rw [hlps] at n2; exact n2
    · simp only; rw [hlps]; rw [hlps] at n3; exact n3
    · simp only; rw [hmI]; exact e1
    · rw [hmI, hrP]; exact e3
  · obtain ⟨rc, g, hrc, hg, rfl⟩ := streamRecs_getElem? ht
    simp only at hrhs hctor
    rw [List.getElem?_map] at hrhs
    obtain ⟨r, hr, rfl⟩ : ∃ r, rc.rules[j]? = some r ∧ r.rhs = rhs := by
      cases h0 : rc.rules[j]? with
      | none => rw [h0] at hrhs; exact nomatch hrhs
      | some r => rw [h0] at hrhs; exact ⟨r, rfl, Option.some.inj hrhs⟩
    obtain hnil | hchk := (hallS i rc g hrc hg).2
    · rw [hnil] at hr; exact nomatch hr
    obtain ⟨hshape, -, hcmp⟩ := streamRecCheck_inv hchk
    obtain ⟨-, hrules⟩ := streamRecCompare_inv hcmp
    obtain ⟨hlenR, hallR⟩ := streamRulesCheck_inv hrules
    have hnf := streamRulesShape_inv hshape j r ctor hr hctor
    obtain ⟨gk, hgk⟩ : ∃ gk, g.2.2[j]? = some gk := by
      have := (List.getElem?_eq_some_iff.mp hr).1
      exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have htg : (tgtRs out)[i]? = some (g.1, g.2.2, g.2.1.nIdx, g.2.1.ctors) := by
      simp [tgtRs, List.getElem?_map, hg]
    have hrP : p.rulePrefixAt i = rc.rP := by
      simp only [BlockShape.rulePrefixAt, List.getD_eq_getElem?_getD, hrc, Option.getD_some]
    refine ⟨(genStageRuleBinds R htg hctor hgk).1, ?_⟩
    rw [hrP, ← hnf]
    exact (hallR j r gk hr hgk).1

variable {Tot : Prop}

theorem tot_step {α β : Type} {x : CheckM α} {f : α → CheckM β} {a : α} (hx : x = .ok a)
    (hG : Tot → Answers (x >>= f)) : Tot → Answers (f a) := fun ht => by
  obtain ⟨v, hv⟩ := hG ht
  rw [hx] at hv
  exact ⟨v, hv⟩

theorem tot_first {α β : Type} {x : CheckM α} {f : α → CheckM β}
    (hG : Tot → Answers (x >>= f)) : Tot → Answers x := fun ht => Answers.of_bind (hG ht)

theorem ofExcept_spec {s₀ : CState} {e : Except CheckError PUnit}
    (hG : Tot → Answers (ofExcept e : CheckM PUnit)) :
    ⦃fun s => s = s₀⦄ (ofExcept e : CheckCM PUnit)
    ⦃fun v s' => s' = s₀ ∧ e = .ok v; FailsOnly Tot⦄ := by
  refine triple_tot_iff_run.mpr ⟨fun v s' hr => ?_, fun err hr => fun ht => ?_⟩
  · cases e with
    | error e' => simp [ofExcept, throw, throwThe, MonadExceptOf.throw, StateT.lift, liftM, monadLift,
        MonadLift.monadLift, instMonadExceptOfMonadExceptOf, Bind.bind, StateT.bind, Except.bind] at hr
    | ok u =>
      simp only [ofExcept, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
      obtain ⟨-, rfl⟩ := hr
      exact ⟨rfl, rfl⟩
  · cases e with
    | error e' => 
      obtain ⟨v, hv⟩ := hG ht
      simp [ofExcept, throw, throwThe, MonadExceptOf.throw] at hv
    | ok u =>
      simp [ofExcept, pure, StateT.pure, Except.pure] at hr

theorem streamKCheckS_spec {p : BlockShape} :
    ∀ (recs : List RecShape) (out : List (ConstantVal × TargetMajor × List Expr)) {s₀ : CState},
      (Tot → Answers (streamKCheck (m := CheckM) p recs out)) →
      ⦃fun s => s = s₀⦄ streamKCheck (m := CheckCM) p recs out
      ⦃fun _ s' => s' = s₀ ∧ streamKCheck (m := CheckM) p recs out = .ok (); FailsOnly Tot⦄ := by
  intro recs
  induction recs with
  | nil =>
    intro out _ _
    sym only [conleche_grind, streamKCheck.eq_1, streamKCheck.eq_2] =>
      vcgen [streamKCheck.eq_def] <;> finish
  | cons rc rcs ih =>
    intro out _ _
    cases out with
    | nil =>
      sym only [conleche_grind, streamKCheck.eq_1, streamKCheck.eq_2] =>
        vcgen [streamKCheck.eq_def] <;> finish
    | cons g gs =>
      sym only [conleche_grind, streamKCheck.eq_1, streamKCheck.eq_2] =>
        vcgen [streamKCheck.eq_def, ih] <;> finish


theorem flushC_spec {s₀ : CState} :
    ⦃fun s => s = s₀⦄ flushC ⦃fun _ s' => s' = s₀.flushed; FailsOnly Tot⦄ :=
  triple_tot_iff_run.mpr ⟨fun v s' hr => by rw [flushC_run] at hr; injection hr with hr; exact (congrArg Prod.snd hr).symm,
    fun e hr => by rw [flushC_run] at hr; exact nomatch hr⟩

theorem checkBlockTablesS_spec (env : Env) (Q : List ProjTable) {s₀ : CState}
    (hG : Tot → Answers (checkBlockTables (m := CheckM) env Q)) :
    ⦃fun s => s = s₀⦄ checkBlockTables (m := CheckCM) env Q
    ⦃fun _ s' => s' = s₀ ∧ checkBlockTables (m := CheckM) env Q = .ok (); FailsOnly Tot⦄ := by
  refine triple_tot_iff_run.mpr ⟨fun v s' hr => ?_, fun err hr ht => ?_⟩
  · obtain ⟨h1, h2⟩ := checkBlockTablesS_run env Q hr
    exact ⟨h1, h2⟩
  · obtain ⟨⟨⟩, hv⟩ := hG ht
    rw [checkBlockTablesS_ok env Q hv s₀] at hr
    exact nomatch hr

theorem checkBlockBoundS_spec {env : Env} (henv : EnvWF env) {p : BlockShape}
    (hzT : ∀ x ∈ p.members, WScoped 0 x.cvT.type) {s₀ : CState}
    (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers (checkBlockBound (pureOps (.verified lim)) env p)) :
    ⦃fun s => s = s₀⦄ checkBlockBoundC .verified (mkFEnv env) p
    ⦃fun _ s' => CSOK (.verified lim) false env s' ∧
      checkBlockBound (pureOps (.verified lim)) env p = .ok (); FailsOnly Tot⦄ := by
  unfold checkBlockBoundC
  unfold checkBlockBound at hG
  by_cases hb : p.boundedProp = true
  · rw [ite_eq_left hb] at hG ⊢
    rw [checkBlockCtorsC_eq]
    exact triple_tot_imp (checkBlockCtorsS_spec (lim := lim) henv
      (fun x hx => ws0_hasFvar (hzT x hx)) hs hG) fun _ _ ⟨h₁, h₂⟩ =>
        ⟨h₁, by unfold checkBlockBound; rw [ite_eq_left hb]; exact h₂⟩
  · rw [ite_eq_right hb] at hG ⊢
    exact triple_tot_pure ⟨hs, by unfold checkBlockBound; rw [ite_eq_right hb]; rfl⟩

/-- **The install after the pass, at k members, at the cached driver**: it answers where the pure
`checkBlockTail` does, with its answer. -/
theorem checkBlockTailS_spec
    {env₁ : Env} (henv₁ : EnvWF env₁) {block : List ConstantInfo}
    {p : BlockShape}
    {kinds : List (List (List NestFieldKind))} {params : List Expr}
    {rd : ClassRead} {Ms₀ : List TargetMajor} {tbl : Array NestCtorNf} {Q : List ProjTable}
    (hT : ∀ cv ∈ p.formers, WScoped 0 cv.type)
    (henv₂ : EnvWF (consBlockCtors p.nP p.ctorGroups env₁))
    (hMs₀ : ∀ M ∈ Ms₀, ClassMajScoped p.nP M)
    {s₀ : CState} (hs : CSOK (.verified lim) false env₁ s₀)
    (hG : Tot → Answers (checkBlockTail (pureOps (.verified lim)) block
      ⟨env₁, p, kinds, params, rd, Ms₀, tbl⟩ Q)) :
    ⦃fun s => s = s₀⦄ checkBlockTailS .verified block ⟨mkFEnv env₁, p, kinds, params, rd, Ms₀, tbl⟩ Q
    ⦃fun _ s' => DeclStateOK lim s' ∧
      checkBlockTail (pureOps (.verified lim)) block ⟨env₁, p, kinds, params, rd, Ms₀, tbl⟩ Q = .ok ();
      FailsOnly Tot⦄ := by
  have hzT : ∀ x ∈ p.members, WScoped 0 x.cvT.type :=
    fun x hx => hT x.cvT (List.mem_map_of_mem hx)
  unfold checkBlockTailS
  dsimp only
  simp only [streamRecsCheckC_eq, checkBlockIdxSortsC_eq, mkFEnv_env, consBlockCtorsF_mkFEnv,
    checkBlockTablesC_eq, blockIsRecC_eq, mkFEnv_findTable?]
  unfold checkBlockTail at hG ⊢
  dsimp only at hG ⊢
  refine triple_tot_bind (ofExcept_spec (tot_first hG)) fun uF sF hrF hQF => ?_
  obtain ⟨rfl, hfl⟩ := hQF
  have hG₁ := tot_step (x := ofExcept (blockFlagsCheck p (blockIsRec p) Ms₀ fun n => (env₁.findTable? n).isSome)) (by rw [hfl]; rfl) hG
  refine triple_tot_bind (checkBlockBoundS_spec henv₁ hzT hs (tot_first hG₁)) fun uB sB hrB hQB => ?_
  obtain ⟨hsB, gB⟩ := hQB
  have hG₂ := tot_step gB hG₁
  refine triple_tot_bind (checkBlockIdxSortsS_spec (lim := lim) henv₁ hzT hsB (tot_first hG₂)) fun isorts sS hrS hQS => ?_
  obtain ⟨hsS, g₀⟩ := hQS
  have hG₃ := tot_step g₀ hG₂
  refine triple_tot_bind flushC_spec fun u2 sC hrC hQC => ?_
  obtain rfl := hQC
  refine triple_tot_bind (genRecCheckS_spec (lim := lim) henv₂ hMs₀ hT (flushC_csok hsS.declState) (tot_first hG₃)) fun out s₃ hr₃ hQ₃ => ?_
  obtain ⟨hs₃, hF₃⟩ := hQ₃
  have hG₄ := tot_step hF₃ hG₃
  have henv₃ := genRecCheck_bareWF henv₂ hF₃
  have hovl : (mkFEnv (consBlockCtors p.nP p.ctorGroups env₁)).ovl = [] := rfl
  have hf : ((mkFEnv (consBlockCtors p.nP p.ctorGroups env₁)).overlay
      (blockRecInfosBare p 0 (out.map fun t => (t.1, t.2.1.nIdx))).reverse).find?
      = (mkFEnv (consBlockRecsBare p 0 (out.map fun t => (t.1, t.2.1.nIdx))
          (consBlockCtors p.nP p.ctorGroups env₁))).find? := by
    rw [bareOvl_find? hovl, consBlockRecsBareF_mkFEnv]
  have htb : ((mkFEnv (consBlockCtors p.nP p.ctorGroups env₁)).overlay
      (blockRecInfosBare p 0 (out.map fun t => (t.1, t.2.1.nIdx))).reverse).findTable?
      = (mkFEnv (consBlockRecsBare p 0 (out.map fun t => (t.1, t.2.1.nIdx))
          (consBlockCtors p.nP p.ctorGroups env₁))).findTable? := by
    rw [bareOvl_findTable? hovl, consBlockRecsBareF_mkFEnv]
  have he : ((mkFEnv (consBlockCtors p.nP p.ctorGroups env₁)).overlay
      (blockRecInfosBare p 0 (out.map fun t => (t.1, t.2.1.nIdx))).reverse).env
      = (mkFEnv (consBlockRecsBare p 0 (out.map fun t => (t.1, t.2.1.nIdx))
          (consBlockCtors p.nP p.ctorGroups env₁))).env := by
    rw [bareOvl_env hovl, consBlockRecsBareF_mkFEnv]
  rw [sharedOpsC_congr hf htb, streamRecsCheck_congr hf he]
  refine triple_tot_bind (streamKCheckS_spec p.recs out (tot_first hG₄)) fun uK sK hrK hQK => ?_
  obtain ⟨rfl, hKp⟩ := hQK
  have hG₅ := tot_step hKp hG₄
  refine triple_tot_bind flushC_spec fun u3 s₃' hr3 hQ3 => ?_
  obtain rfl := hQ3
  refine triple_tot_bind (streamRecsCheckS_spec (lim := lim) henv₃ p.recs (p.ruleOut out)
    (flushC_csok hs₃) (tot_first hG₅)) fun u4 s₄' hr4 hQ4 => ?_
  obtain ⟨hs₄', hF₄⟩ := hQ4
  have hG₆ := tot_step hF₄ hG₅
  refine triple_tot_bind flushC_spec fun u5 s₄ hr5 hQ5 => ?_
  obtain rfl := hQ5
  refine triple_tot_imp (checkBlockTablesS_spec _ Q hG₆) fun u6 s₆ ⟨hs6, hT6⟩ => ?_
  refine ⟨hs6 ▸ hs₄'.declState.flushed, ?_⟩
  simp only [Bind.bind, Except.bind, pure, Except.pure]
  rw [show ofExcept (m := CheckM) (blockFlagsCheck p (blockIsRec p) Ms₀ fun n => (env₁.findTable? n).isSome) = .ok () by
    rw [hfl]; rfl]
  simp only [Except.bind]
  rw [gB]
  simp only [Except.bind]
  rw [g₀]
  simp only [Except.bind]
  have g₃ : checkBlockRec (pureOps (.verified lim)) (consBlockCtors p.nP p.ctorGroups env₁) p
      (blockNestedBit p kinds) params tbl.toList rd Ms₀ block = .ok out := hF₃
  rw [g₃]
  simp only [Except.bind]
  rw [hKp]
  simp only [Except.bind]
  rw [hF₄]
  exact hT6


/-- **The install after the pass, at k members, at the cached driver**,
is reproduced by the pure `checkBlockTail`. -/
theorem checkBlockTailS_run
    {env₁ : Env} (henv₁ : EnvWF env₁) {block : List ConstantInfo}
    {p : BlockShape}
    {kinds : List (List (List NestFieldKind))} {params : List Expr}
    {rd : ClassRead} {Ms₀ : List TargetMajor} {tbl : Array NestCtorNf} {Q : List ProjTable}
    (hT : ∀ cv ∈ p.formers, WScoped 0 cv.type)
    (henv₂ : EnvWF (consBlockCtors p.nP p.ctorGroups env₁))
    (hMs₀ : ∀ M ∈ Ms₀, ClassMajScoped p.nP M)
    {s₀ : CState} (hs : CSOK (.verified lim) false env₁ s₀) {u : Unit} {s' : CState}
    (h : checkBlockTailS .verified block
      ⟨mkFEnv env₁, p, kinds, params, rd, Ms₀, tbl⟩ Q
      s₀ = .ok (u, s')) :
    DeclStateOK lim s' ∧
    checkBlockTail (pureOps (.verified lim)) block ⟨env₁, p, kinds, params, rd, Ms₀, tbl⟩ Q
        = .ok () :=
  triple_iff_run.mp (triple_sound (checkBlockTailS_spec (lim := lim) henv₁ hT henv₂ hMs₀ hs
    False.elim)) u s' h

/-- **One pass at k members, at the cached driver**: it answers where the pure `checkBlockPass`
does, with its answer: the formers' environment is the index over the pure one, the memo state
is an invariant state of it, the formers' and the constructors' types are fvar-free, the classes
scoped. -/
theorem checkBlockPassS_spec {env : Env} (henv : EnvWF env)
    {p₀ : BlockShape} (hdecl : ∀ ms ∈ p₀.members, MemberDeclaredWF env ms) {isRec : Bool}
    {s₀ : CState} (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers (checkBlockPass (pureOps (.verified lim)) env p₀ isRec)) :
    ⦃fun s => s = s₀⦄ checkBlockPassS .verified (mkFEnv env) p₀ isRec
    ⦃fun q s' => ∃ env₁ : Env, q.env₁ = mkFEnv env₁ ∧ CSOK (.verified lim) false env₁ s' ∧ EnvWF env₁ ∧
      (∀ cv ∈ q.p.formers, WScoped 0 cv.type) ∧
      (∀ ctorList ∈ q.p.memberCtors, ∀ c ∈ ctorList, WScoped 0 c.1.type) ∧
      (∀ ctorList ∈ q.p.memberCtors, ∀ c ∈ ctorList, env₁.find? c.1.name = none) ∧
      EnvWF (consBlockCtors q.p.nP q.p.ctorGroups env₁) ∧
      (∀ M ∈ q.cls, ClassMajScoped q.p.nP M) ∧ q.params.length = q.p.nP ∧
      checkBlockPass (pureOps (.verified lim)) env p₀ isRec
        = .ok ⟨env₁, q.p, q.kinds, q.params, q.rd, q.cls, q.tbl⟩; FailsOnly Tot⦄ := by
  unfold checkBlockPassS
  simp only [checkBlockIndsC_eq, checkBlockCtorsC_eq, checkBlockClassesC_eq, blockNestCtxC_eq,
    checkBlockPositivityC_eq, nestSeedsC_eq, classSeedsC_eq]
  simp only [bind_assoc, pure_bind]
  have hGu := hG
  unfold checkBlockPass at hGu
  refine triple_tot_bind (checkBlockIndsS_spec (lim := lim) henv hs (tot_first hGu)) fun r₁ s₁ hr₁ hQ₁ => ?_
  obtain ⟨hs₁, hF₁p⟩ := hQ₁
  obtain ⟨env₁, p₁⟩ := r₁
  obtain ⟨henv₁, hTf⟩ := direct_block_inds_wf henv hdecl hF₁p
  have hmem := checkBlockInds_members hF₁p
  have hfor : p₁.formers = p₀.formers := by
    show p₁.members.map _ = p₀.members.map _
    rw [hmem]
  have hwT : ∀ cv ∈ p₁.formers, WScoped 0 cv.type := fun cv hcv =>
    WScoped.of_not_hasFvar (hTf cv (hfor ▸ hcv))
  have hMc : ∀ ms ∈ p₁.members, ms.cvT.type.hasFvar = false :=
    fun ms hms => hTf _ (hfor ▸ List.mem_map_of_mem hms)
  have hG₁ := tot_step hF₁p hGu
  try simp only at hG₁ ⊢
  refine triple_tot_bind flushC_spec fun uB sB hrB hQB => ?_
  obtain rfl := hQB
  simp only [mkFEnv_find?_fun, mkFEnv_env]
  rw [checkBlockCtorsC_eq]
  refine triple_tot_bind (checkBlockCtorsS_spec (lim := lim) henv₁ hMc (flushC_csok hs₁.declState) (tot_first hG₁)) fun u₂ s₂ hr₂ hQ₂ => ?_
  cases u₂
  obtain ⟨hs₂, hF₂p⟩ := hQ₂
  obtain ⟨_, hF₂r⟩ := checkBlockCtors_inv hF₂p
  have hG₂ := tot_step hF₂p hG₁
  try simp only at hG₂ ⊢
  refine triple_tot_bind (blockNestCtxS_spec₂ henv₁ p₁ hMc hwT hs₂ (tot_first hG₂)) fun rc sX hrX hQX => ?_
  obtain ⟨hsX, gX, hctx, hholes, hpar, hlen, hh, hnP⟩ := hQX
  have hG₃ := tot_step gX hG₂
  rcases rc with ⟨ctx, holes⟩
  dsimp only at hctx hholes hpar hlen hh hnP ⊢
  try simp only at hG₃ ⊢
  have hpl : ctx.params.length = p₁.nP := by rw [hlen, hnP]
  refine triple_tot_bind (checkBlockClassesS_spec (lim := lim) henv₁ hpl hpar hsX (tot_first hG₃)) fun rcl sL hrL hQL => ?_
  obtain ⟨hsL, gL, hMsc⟩ := hQL
  have hG₄ := tot_step gL hG₃
  rcases rcl with ⟨rd, Ms⟩
  try simp only at hG₄ ⊢
  refine triple_tot_bind (checkBlockPositivityS_spec (lim := lim) henv₁ p₁ hMc hwT
    (checkBlockCtors_types hF₂p) hsL (tot_first hG₄)) fun rK sK hrK hQK => ?_
  obtain ⟨hsK, gK⟩ := hQK
  have hG₅ := tot_step gK hG₄
  obtain ⟨outs, pos⟩ := rK
  try simp only at hG₅ ⊢
  have hpar' : ∀ x ∈ ctx.params, WScoped (ctx.hiAt 0) x := fun x hx =>
    WScoped.mono (by rw [← hnP]; simp [NestCtx.hiAt]) (hpar x hx)
  refine triple_tot_bind (nestSeedsS_spec (lim := lim) henv₁ hctx _ pos hsK (fun k hk x hx => by
      obtain ⟨M, hM, hMn, rfl⟩ := mem_classSeeds hk
      exact (nestSeedOf_ds hh hlen (fun y hy => Expr.fvarB_le (by
        rw [hnP]; exact (((hMsc M hM).2.1 hMn).2 y hy).2)) x hx).2 (fun y hy => (hholes y hy).1)
        hpar') (tot_first hG₅)) fun st sT hrT hQT => ?_
  obtain ⟨hsT, gT⟩ := hQT
  refine triple_tot_pure ⟨env₁, rfl, hsT, henv₁, hwT, checkBlockCtors_types hF₂p, checkBlockCtors_fresh hF₂r,
    direct_block_ctors_wf henv₁ hF₂r, hMsc, hpl, ?_⟩
  unfold checkBlockPass
  simp only [Bind.bind, Except.bind, pure, Except.pure]
  rw [hF₁p]
  simp only [Except.bind]
  rw [hF₂p]
  simp only [Except.bind]
  rw [gX]
  simp only [Except.bind]
  rw [gL]
  simp only [Except.bind]
  rw [gK]
  simp only [Except.bind]
  rw [gT]



/-- `checkBlockPassS_spec` read as a run. -/
theorem checkBlockPassS_run {env : Env} (henv : EnvWF env)
    {p₀ : BlockShape} (hdecl : ∀ ms ∈ p₀.members, MemberDeclaredWF env ms) {isRec : Bool}
    {s₀ : CState} (hs : CSOK (.verified lim) false env s₀)
    {q : BlockPass FEnv} {s' : CState}
    (h : checkBlockPassS .verified (mkFEnv env) p₀ isRec s₀ = .ok (q, s')) :
    ∃ env₁ : Env, q.env₁ = mkFEnv env₁ ∧ CSOK (.verified lim) false env₁ s' ∧ EnvWF env₁ ∧
      (∀ cv ∈ q.p.formers, WScoped 0 cv.type) ∧
      (∀ ctorList ∈ q.p.memberCtors, ∀ c ∈ ctorList, WScoped 0 c.1.type) ∧
      (∀ ctorList ∈ q.p.memberCtors, ∀ c ∈ ctorList, env₁.find? c.1.name = none) ∧
      EnvWF (consBlockCtors q.p.nP q.p.ctorGroups env₁) ∧
      (∀ M ∈ q.cls, ClassMajScoped q.p.nP M) ∧ q.params.length = q.p.nP ∧
      checkBlockPass (pureOps (.verified lim)) env p₀ isRec
        = .ok ⟨env₁, q.p, q.kinds, q.params, q.rd, q.cls, q.tbl⟩ :=
  triple_iff_run.mp (triple_sound (checkBlockPassS_spec (lim := lim) henv hdecl hs False.elim)) q s' h

/-- A member's reduction is its pure original at the cached operations. -/
theorem reduceMemberS_eq (env : Env) (ms : MemberShape) (nP : Nat) :
    reduceMemberS .verified (mkFEnv env) ms nP =
      reduceMember (sharedOpsC .verified (mkFEnv env)) env ms nP := by
  simp only [reduceMemberS, reduceMember, reducedFormerC_eq, checkConstantValC_eq,
    checkConstantValF_eq, mkFEnv_env]
  rfl

/-- `reducedFormerS_spec`, its result scoped. -/
theorem reducedFormerWS_spec (henv : EnvWF env) {cv : ConstantVal} {n : Nat} {s₀ : CState}
    (hw : WScoped 0 cv.type) (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers (reducedFormer (pureOps (.verified lim)) env cv n)) :
    ⦃fun s => s = s₀⦄ reducedFormer (sharedOpsC .verified (mkFEnv env)) env cv n
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧
      reducedFormer (pureOps (.verified lim)) env cv n = .ok v ∧ WScoped 0 v.type; FailsOnly Tot⦄ :=
  triple_tot_imp (reducedFormerS_spec (lim := lim) henv hw hs hG)
    fun _ _ ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, WScoped.of_not_hasFvar h₃⟩

/-- A member's reduction at the cached operations simulates its pure original. -/
theorem reduceMemberS_spec (henv : EnvWF env) {nP : Nat} {ms : MemberShape} {s₀ : CState}
    (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers (reduceMember (pureOps (.verified lim)) env ms nP)) :
    ⦃fun s => s = s₀⦄ reduceMemberS .verified (mkFEnv env) ms nP
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧
      reduceMember (pureOps (.verified lim)) env ms nP = .ok v; FailsOnly Tot⦄ := by
  rw [reduceMemberS_eq]
  sym only [conleche_grind, reduceMember] =>
    vcgen [reduceMember, reducedFormerWS_spec (lim := lim) henv, checkConstantValS_spec (lim := lim) henv,
      defeqS_spec (lim := lim) henv] <;> finish

theorem reduceMembersS_spec {env : Env} (henv : EnvWF env) {nP : Nat} :
    ∀ (l : List MemberShape) {s₀ : CState}, DeclStateOK lim s₀ →
      (Tot → Answers (reduceMembers (pureOps (.verified lim)) env nP l)) →
      ⦃fun s => s = s₀⦄ reduceMembersS .verified (mkFEnv env) nP l
      ⦃fun l' s' => DeclStateOK lim s' ∧ reduceMembers (pureOps (.verified lim)) env nP l = .ok l';
        FailsOnly Tot⦄
  | [], s₀, hs, hG => by
    unfold reduceMembersS
    exact triple_tot_pure ⟨hs, rfl⟩
  | ms :: rest, s₀, hs, hG => by
    unfold reduceMembersS
    unfold reduceMembers at hG
    refine triple_tot_bind flushC_spec fun u0 sA hr0 hQ0 => ?_
    obtain rfl := hQ0
    refine triple_tot_bind (reduceMemberS_spec (lim := lim) henv (flushC_csok hs) (tot_first hG))
      fun m' s₁ hrm hQm => ?_
    obtain ⟨hs₁, g₁⟩ := hQm
    have hG₁ := tot_step g₁ hG
    refine triple_tot_bind (reduceMembersS_spec henv rest hs₁.declState (tot_first hG₁))
      fun r' s₂ hrr hQr => ?_
    obtain ⟨hs₂, g₂⟩ := hQr
    refine triple_tot_pure ⟨hs₂, ?_⟩
    unfold reduceMembers
    simp only [Bind.bind, Except.bind, g₁, g₂]
    rfl



theorem reduceMembersS_run (henv : EnvWF env) {nP : Nat} {l l' : List MemberShape} {s₀ s' : CState}
    (hs : DeclStateOK lim s₀) (h : reduceMembersS .verified (mkFEnv env) nP l s₀ = .ok (l', s')) :
    DeclStateOK lim s' ∧ reduceMembers (pureOps (.verified lim)) env nP l = .ok l' :=
  triple_iff_run.mp (triple_sound (reduceMembersS_spec (lim := lim) henv l hs False.elim)) l' s' h

/-- **The uniform install at k members, at the cached driver**: it answers where the pure
`checkBlock` does, with its answer. -/
theorem checkBlockKS_spec
    {env : Env} (henv : EnvWF env) {block : List ConstantInfo} {p₀ : BlockShape}
    (hd : ∀ ms ∈ p₀.members, ms.declared = ms.cvT)
    {s₀ : CState} (hwf : DeclStateOK lim s₀)
    (hG : Tot → Answers (checkBlock (pureOps (.verified lim)) env block p₀)) :
    ⦃fun s => s = s₀⦄ checkBlockKS .verified (mkFEnv env) block p₀
    ⦃fun feOut s' => DeclStateOK lim s' ∧ feOut = mkFEnv feOut.env ∧
      checkBlock (pureOps (.verified lim)) env block p₀ = .ok feOut.env; FailsOnly Tot⦄ := by
  unfold checkBlockKS
  rw [blockTablesC_eq, blockIsRecC_eq, blockConstantsC_eq]
  unfold checkBlock at hG
  by_cases hnd : (p₀.allCtors.map (·.1.name)).Nodup ∧ p₀.memberNames.Nodup
  case neg =>
    refine triple_tot_iff_run.mpr ⟨fun v s' hr => ?_, fun e hr ht => ?_⟩
    · rw [ite_eq_right hnd] at hr; exact absurd hr throwC_bind_ok
    · obtain ⟨v, hv⟩ := hG ht
      rw [ite_eq_right hnd] at hv
      exact nomatch hv
  rw [ite_eq_left hnd]
  rw [ite_eq_left hnd] at hG
  by_cases hbool : boolTrueName ∉ p₀.memberNames ∧ boolFalseName ∉ p₀.memberNames
  case neg =>
    refine triple_tot_iff_run.mpr ⟨fun v s' hr => ?_, fun e hr ht => ?_⟩
    · rw [ite_eq_right hbool] at hr; exact absurd hr throwC_bind_ok
    · obtain ⟨v, hv⟩ := hG ht
      rw [ite_eq_right hbool] at hv
      exact nomatch hv
  rw [ite_eq_left hbool]
  rw [ite_eq_left hbool] at hG
  simp only [bind_assoc, pure_bind] at hG ⊢
  refine triple_tot_bind (reduceMembersS_spec (lim := lim) henv p₀.members hwf (tot_first hG))
    fun ms s₁ hrm hQm => ?_
  obtain ⟨hs₁, g₁⟩ := hQm
  obtain ⟨hAt, -⟩ := ConLeche.reduceMembers_inv hd g₁
  have hG₁ := tot_step g₁ hG
  refine triple_tot_bind flushC_spec fun u0 sA hr0 hQ0 => ?_
  obtain rfl := hQ0
  refine triple_tot_bind (checkBlockPassS_spec (lim := lim) henv (fun m hm => (hAt m hm).declaredWF)
    (flushC_csok hs₁) (tot_first hG₁)) fun r s₂ hrP hQP => ?_
  obtain ⟨fe₁, p, kinds, params, rd, Ms₀, tbl⟩ := r
  obtain ⟨env₁, hq₁, hs₂, henv₁, hT, -, -, henv₂, hMs₀, hpl, g₂⟩ := hQP
  simp only at hq₁ hs₂ henv₁ hT henv₂ hMs₀ hpl g₂
  subst hq₁
  have hG₂ := tot_step g₂ hG₁
  cases hQ₀ : blockTables p₀ p₀.projMembers with
  | none =>
    refine triple_tot_iff_run.mpr ⟨fun v s' hr => ?_, fun e hr ht => ?_⟩
    · obtain ⟨Q, sQ, hQ, -⟩ := bindC_ok hr
      exact nomatch hQ
    · obtain ⟨v, hv⟩ := hG₂ ht
      simp only [hQ₀, unwrapOr, Bind.bind, Except.bind] at hv
      exact nomatch hv
  | some Q₀ =>
  simp only [hQ₀, unwrapOr, Bind.bind, Except.bind, pure, Except.pure] at hG₂
  simp only [unwrapOr]
  refine triple_tot_bind (x := (pure Q₀ : CheckCM _)) (triple_tot_pure (a := Q₀)
    (Q := fun v s' => v = Q₀ ∧ s' = s₂) ⟨rfl, rfl⟩) fun Q sQ hrQ hQQ => ?_
  obtain ⟨rfl, rfl⟩ := hQQ
  refine triple_tot_bind (checkBlockTailS_spec (lim := lim) henv₁ hT henv₂ hMs₀ hs₂ (tot_first hG₂))
    fun u₃ s₃ hrT hQT => ?_
  obtain ⟨hwfO, g₃⟩ := hQT
  refine triple_tot_pure ⟨hwfO, by rw [pushDelta_mkFEnv, mkFEnv_env], ?_⟩
  unfold checkBlock
  simp only [ite_eq_left hnd, ite_eq_left hbool, Bind.bind, Except.bind, g₁, g₂, hQ₀, unwrapOr,
    pure, Except.pure, g₃]
  rw [pushDelta_mkFEnv, mkFEnv_env]



/-- `checkBlockKS_spec` read as a run. -/
theorem checkBlockKS_run
    {env : Env} (henv : EnvWF env) {block : List ConstantInfo} {p₀ : BlockShape}
    (hd : ∀ ms ∈ p₀.members, ms.declared = ms.cvT)
    {s₀ : CState} (hwf : DeclStateOK lim s₀) {feOut : FEnv} {s' : CState}
    (h : checkBlockKS .verified (mkFEnv env) block p₀ s₀ = .ok (feOut, s')) :
    DeclStateOK lim s' ∧ feOut = mkFEnv feOut.env ∧
    checkBlock (pureOps (.verified lim)) env block p₀ = .ok feOut.env :=
  triple_iff_run.mp (triple_sound (checkBlockKS_spec (lim := lim) henv hd hwf False.elim)) feOut s' h

variable {allow : Bool} {pins : List NatOpPinSet}

/-- The inductive-block dispatch of the cached driver: a RECOGNISED block goes to `checkBlockKS`,
every other one is rejected with `readBlock`'s error; it answers where the pure `checkDeclKind`
does, with its answer. -/
theorem checkModeledOrNativeSF_spec {env : Env} (henv : EnvWF env)
    {block : List ConstantInfo} {nP : Nat}
    (hok : indParamsOk nP block = true)
    {s₀ : CState} (hwf : DeclStateOK lim s₀)
    (hG : Tot → Answers (checkDeclKind (pureOps (.verified lim)) allow pins env (.indDecl block nP))) :
    ⦃fun s => s = s₀⦄
      (match readBlock nP block with
        | .ok p => do
          let fe' ← checkBlockKS .verified (mkFEnv env) block p
          match blockReadsOkC fe'.find? p with
          | .ok _ => pure fe'
          | .error e => throw e
        | .error e => throw e : CheckCM FEnv)
    ⦃fun feOut s' => DeclStateOK lim s' ∧ feOut = mkFEnv feOut.env ∧
      checkDeclKind (pureOps (.verified lim)) allow pins env (.indDecl block nP) = .ok feOut.env;
      FailsOnly Tot⦄ := by
  have hGd : Tot → Answers (if indParamsOk nP block = true then
          (match readBlock nP block with
            | .ok p => do
              let env' ← checkBlock (pureOps (.verified lim)) env block p
              match blockReadsOk env'.find? p with
              | .ok _ => pure env'
              | .error e => throw e
            | .error e => throw e : CheckM Env)
        else throw (CheckError.invalid "number of parameters mismatch")) := hG
  simp only [ite_eq_left hok] at hGd
  have hpost : checkDeclKind (pureOps (.verified lim)) allow pins env (.indDecl block nP) =
      (if indParamsOk nP block = true then
          (match readBlock nP block with
            | .ok p => do
              let env' ← checkBlock (pureOps (.verified lim)) env block p
              match blockReadsOk env'.find? p with
              | .ok _ => pure env'
              | .error e => throw e
            | .error e => throw e : CheckM Env)
        else throw (CheckError.invalid "number of parameters mismatch")) := rfl
  rw [hpost]
  simp only [ite_eq_left hok]
  cases hfp : readBlock nP block with
  | ok p =>
    rw [hfp] at hGd
    simp only at hGd ⊢
    refine triple_tot_bind (checkBlockKS_spec (lim := lim) henv (ConLeche.readBlock_declared hfp) hwf
      (tot_first hGd)) fun fe' s₁ hrk hQk => ?_
    obtain ⟨hres, hfe, hF⟩ := hQk
    have hGe := tot_step hF hGd
    have hfind : fe'.find? = fe'.env.find? := by
      funext n; rw [hfe]; exact mkFEnv_find? _ n
    rw [hfind, blockReadsOkC_eq]
    cases hb : blockReadsOk fe'.env.find? p with
    | error e =>
      simp only [hb] at hGe
      refine triple_tot_iff_run.mpr ⟨fun v s' hr => ?_, fun e' hr ht => ?_⟩
      · simp only [hb] at hr; exact nomatch hr
      · obtain ⟨v, hv⟩ := hGe ht
        exact nomatch hv
    | ok u =>
      simp only [hb]
      refine triple_tot_pure ⟨hres, hfe, ?_⟩
      simp only [hF, bind, Except.bind, hb, pure, Except.pure]
  | error e =>
    rw [hfp] at hGd
    refine triple_tot_iff_run.mpr ⟨fun v s' hr => ?_, fun e' hr ht => ?_⟩
    · exact nomatch hr
    · obtain ⟨v, hv⟩ := hGd ht
      exact nomatch hv


/-- `checkModeledOrNativeSF_spec` read as a run. -/
theorem checkModeledOrNativeSF_run {env : Env} (henv : EnvWF env)
    {block : List ConstantInfo} {nP : Nat}
    (hok : indParamsOk nP block = true)
    {s₀ : CState} (hwf : DeclStateOK lim s₀)
    {feOut : FEnv} {s' : CState}
    (h : (match readBlock nP block with
          | .ok p => do
            let fe' ← checkBlockKS .verified (mkFEnv env) block p
            match blockReadsOkC fe'.find? p with
            | .ok _ => pure fe'
            | .error e => throw e
          | .error e => throw e) s₀ =
      .ok (feOut, s')) :
    DeclStateOK lim s' ∧ feOut = mkFEnv feOut.env ∧
    checkDeclKind (pureOps (.verified lim)) allow pins env (.indDecl block nP) =
      .ok feOut.env :=
  triple_iff_run.mp (triple_sound (checkModeledOrNativeSF_spec (lim := lim) (allow := allow) (pins := pins)
    henv hok hwf False.elim)) feOut s' h

end ConLeche.Cached
