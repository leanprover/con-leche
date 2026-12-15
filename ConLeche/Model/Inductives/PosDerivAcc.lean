module

public import ConLeche.Model.Inductives.PosOcc
public import ConLeche.Model.Rules.Motive
import ConLeche.Verify.InferLemmas
import ConLeche.Semantics.EvalKit
import ConLeche.Verify.Rules.Bridge
public import ConLeche.Semantics.EvalClose
public import ConLeche.Semantics.Inductives.OpenTele
public import ConLeche.Verify.Inductives.PosNodes
public import ConLeche.Verify.EnvExt.Reads
public import ConLeche.Verify.Inductives.ClassGenScope
import ConLeche.Verify.Abstract
import ConLeche.Verify.Leaves

public section

/-!
# The positivity derivation is accessible in the holes, on values (task NOTERM, L5 Cont/Pos)

The value form of `PosDerivAcc.lean`'s induction (`posD_acc`, `memberCtorD_acc`): every judgment
of a positivity derivation `PosD` reads accessibly in the holes, by induction on the
derivation, never on the run.  Readings are `evalF M φ e` over LEVEL-indexed frames
(`NestPosAcc.lean`, `Semantics/Inductives/HoleAcc.lean`), so:

* the context `Δa`, `Sat`, `CtxOkP` and the reading premise go: a field's frames are a set `P`
  of free-variable valuations at which the subject's leaves are placed and the subject is a graded
  type (`FrameDom`, the old `CtxOkP ∧ denote … = some ea ∧ GradedTy`);
* under a binder opened at level `d` the frames are `underDom P d A` and the relation
  `R.underBoth d A` (`FrameDom.open`, `HoleRelA.underBoth`): no position shifts, so the old
  `shiftQ`/`liftM`/`HoleRelA.drop` bookkeeping goes;
* the whnf step is the value-level reduction soundness (`RedSound`, L3's `Rules.red_sound`)
  read at graded types (never the point), `whnf_stepS`;
* the two inductive steps the Nest lane left: the Π domain's reading is hole-free
  (`constOnF_of_nestOcc`) and the Π bound's mention bookkeeping (`invOnF_forallE_dom`,
  `mentPS_forallE_body`), both in `PosOcc.lean`.

The root: `memberCtorD_acc` — a member constructor's walked telescope is `PiAccThen` along a
root hole relation, its result's indices hole-free (`ResultIdxConst`).  At the datum's
accessibility relation (`LfpDatum.holeRelAS_accRel`) this is, through
`teleAccF_of_piAccThen`, the `htele` input of `LfpDatum.fitAcc_of_teleAccF` (Block's
`hfitAcc`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name NestCtx NestHole NestFieldKind pureOps ρ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## The vocabulary -/

section Vocab

variable (M : Name → List Nat → V) (φ : Name → Nat)

/-- **The reduction soundness the whnf step reads** (L3's `Rules.red_sound` at the model). -/
@[expose] def RedSound (env : Env) : Prop :=
  ∀ {d : Nat} {e e' : Expr}, ConLeche.Rules.Red env d e e' → Rules.RedSem M φ d e e'

/-- **The frames of a walked subject**: its leaves placed, it a graded type. -/
@[expose] def FrameDom (P : (Nat → V) → Prop) (e : Expr) : Prop :=
  ∀ σ, P σ → FvarsOk M φ σ e ∧ WellDenotedTy M φ σ ρ₀ e

/-- **What a field proves of its OUTPUT** (the old `OutOk`): scoped, bvar-closed, hole-free at
an ordinary kind, and reading as the input at the frames. -/
@[expose] def OutOk (ctx : NestCtx) (prog : List NestHole) (dep : Nat) (P : (Nat → V) → Prop)
    (k : NestFieldKind) (nf e : Expr) : Prop :=
  nf.looseBVarsBounded 0 = true ∧ Expr.WScoped dep nf ∧
  (k = .ordinary → nf.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) ∧
  ∀ σ, P σ → evalF M φ nf σ = evalF M φ e σ

/-- **The walked fields' outputs, field by field** (the old `OutTele`), each under the earlier
input domains opened at their levels. -/
inductive OutTele (M : Name → List Nat → V) (φ : Name → Nat) (ctx : NestCtx)
    (prog : List NestHole) :
    List NestFieldKind → List Expr → Nat → ((Nat → V) → Prop) → Expr → Prop where
  | nil {d P e} : OutTele M φ ctx prog [] [] d P e
  | cons {k ks nd nds d P A B} :
    OutOk M φ ctx prog d P k nd A →
    OutTele M φ ctx prog ks nds (d + 1) (underDom P d (evalF M φ A))
      (B.instantiate1 (.fvar d A)) →
    OutTele M φ ctx prog (k :: ks) (nd :: nds) d P (.forallE A B)

/-- **What a telescope walk leaves at its result** (the old `ResultAt`): the opened rest is the
result, the relation agrees off the holes, the result is scoped at its depth. -/
@[expose] def ResultAt (ctx : NestCtx) (prog : List NestHole) (D : Nat) (res : Expr) :
    FrameRel V → Expr → Prop :=
  fun R r => r = res ∧ R.AgreesOff (fun l => ctx.nP ≤ l ∧ l < ctx.hiAt prog.length) ∧
    Expr.WScoped D res

variable (w : Nat) (ctx : NestCtx)

/-- **What a field derivation proves** (the old `AccJ` at `field`). -/
@[expose] def FieldAcc (ok : Prop) (prog : List NestHole) (dep : Nat) (e : Expr)
    (k : NestFieldKind) (nf : Expr) : Prop :=
  (k.flat = false → ok) → ctx.hiAt prog.length ≤ dep → Frame dep e →
  ∀ {P : (Nat → V) → Prop} {R : FrameRel V}, FrameDom M φ P e → HoleRelA w ctx prog P R →
    AccConcl w ctx prog nf R (evalF M φ e)

/-- **What a telescope derivation proves** (the old `AccJ` at `tele`). -/
@[expose] def TeleAccJ (ok : Prop) (prog : List NestHole) (base nF j : Nat) (cur : Expr)
    (ks : List NestFieldKind) (nds : List Expr) (res : Expr) : Prop :=
  ((∃ k ∈ ks, k.flat = false) → ok) → ctx.hiAt prog.length ≤ base + j →
  Frame (base + j) cur →
  ∀ {P : (Nat → V) → Prop} {R : FrameRel V}, FrameDom M φ P cur → HoleRelA w ctx prog P R →
    PiAccThen M φ w ctx prog (ResultAt ctx prog (base + j + nF) res) nF (base + j) nds R cur

end Vocab

/-! ## The steps -/

section Steps

variable {M : Name → List Nat → V} {φ : Name → Nat}

/-- **The whnf step**: the reduct is framed, adds no leaf, and at every frame of the subject is
a graded type of the same value (a type is never the point). -/
theorem whnf_stepS {env : Env} (hred : RedSound M φ env) {dep : Nat} {e wt : Expr}
    (hw : (pureOps .verified).whnf env dep e = .ok wt) (hfr : Frame dep e)
    {P : (Nat → V) → Prop} (hP : FrameDom M φ P e) :
    Frame dep wt ∧ LeavesSub wt e ∧ FrameDom M φ P wt ∧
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
theorem FrameDom.open {P : (Nat → V) → Prop} {dep : Nat} {a b : Expr}
    (hfr : Frame dep (.forallE a b)) (hP : FrameDom M φ P (.forallE a b)) :
    FrameDom M φ (underDom P dep (evalF M φ a)) (b.instantiate1 (.fvar dep a)) ∧
      FrameDom M φ P a := by
  obtain ⟨hfa, hwb, -, -, hsa, hsb⟩ := Rules.Frame.binder (Or.inr rfl) hfr
  have hfb := hwb.fvarsBelow
  refine ⟨?_, fun σ hσ => ⟨(hP σ hσ).1.of_subset hsa, (WD_forallE_hoist (hP σ hσ).2.1).1⟩⟩
  rintro _ ⟨σ, x, rfl, hσ, hx⟩
  obtain ⟨hTa, hTb⟩ := WD_forallE_hoist (hP σ hσ).2.1
  refine ⟨FvarsOk.open ((hP σ hσ).1.of_subset hsa) ((hP σ hσ).1.of_subset hsb) hfa.1 hwb hx hTa,
    ?_⟩
  have := hTb x hx
  exact ⟨(WD_open hfb x ρ₀).mpr this.1, by rw [eval_open hfb]; exact this.2⟩

/-- A field's conclusion moves along an equation of readings on the relation's frames. -/
theorem AccConcl.of_eqOn {w : Nat} {ctx : NestCtx} {prog : List NestHole} {nf : Expr}
    {R : FrameRel V} {P : (Nat → V) → Prop} (hdom : ∀ σ σ', R σ σ' → P σ ∧ P σ')
    {a b : (Nat → V) → V} (heq : ∀ σ, P σ → a σ = b σ) (h : AccConcl w ctx prog nf R b) :
    AccConcl w ctx prog nf R a := by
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
    {R : FrameRel V} (hR : HoleRelA w ctx prog P R) {wt : Expr} {i : Nat} {ty : Expr}
    (hfn : wt.getAppFn = .fvar i ty)
    (hfree : ∀ x ∈ wt.getAppArgs, x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false)
    (hQ : HoleQ ctx prog i wt.getAppArgs.length) :
    AccConcl w ctx prog wt R (evalF M φ wt) := by
  have hspine := Expr.mkAppN_getApp wt
  rw [hfn] at hspine
  have hrd : evalF M φ wt = holeAppF i (wt.getAppArgs.map (evalF M φ)) := by
    rw [← evalF_mkAppN_fvar, hspine]
  have hcs : ∀ e ∈ wt.getAppArgs.map (evalF M φ), ConstOnF R e := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    exact constOnF_of_nestOcc hR.agree (hfree x hx)
  have hQ' : HoleQ ctx prog i (wt.getAppArgs.map (evalF M φ)).length := by
    rw [List.length_map]; exact hQ
  rw [hrd]
  exact ⟨fun hw => PtOnF.holeApp (hR.ptFree hw) hQ', _, AccOnF.holeApp hQ' hcs,
    SizeOnF.const (unitSet_mem_tg w), InvOnF.const _ _⟩

variable {w : Nat} {ctx : NestCtx}

end Steps

open ConLeche.SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS teleNth)
open ConLeche (PosD PosJ PosTree closeTelescope ScB)
open ConLeche.Verify (Res res_forall res_open res_abstract1)
universe u

/-- **The frames of the walk under its first `i` fields**: the input frames, extended by each
opened domain in turn (the frames `OutTele` reads its `i`-th output at). -/
inductive chainS (M : Name → List Nat → V) (φ : Name → Nat) :
    Expr → Nat → ((Nat → V) → Prop) → Nat → (Nat → V) → Prop where
  | zero {e d P σ} : P σ → chainS M φ e d P 0 σ
  | succ {A B d P i σ} :
    chainS M φ (B.instantiate1 (.fvar d A)) (d + 1) (underDom P d (evalF M φ A)) i σ →
    chainS M φ (.forallE A B) d P (i + 1) σ


/-! ## 1. One recursive field -/

/-- The domains `bs` framed at their opening levels `dep, dep + 1, …`. -/
@[expose] def FramesAt (dep : Nat) (bs : List Expr) : Prop :=
  ∀ m (h : m < bs.length), Frame (dep + m) bs[m]

theorem FramesAt.cons {dep : Nat} {a : Expr} {bs : List Expr} (ha : Frame dep a)
    (hbs : FramesAt (dep + 1) bs) : FramesAt dep (a :: bs) := by
  intro m hm
  cases m with
  | zero => simpa using ha
  | succ m =>
    have := hbs m (by simpa using hm)
    rw [show dep + 1 + m = dep + (m + 1) by omega] at this
    simpa using this

inductive FieldLeaf (env : Env) (ctx : NestCtx) (prog : List NestHole) (ts : List PosTree)
    (w : Expr) : NestFieldKind → Prop where
  | member {k i ty} :
    (k = .recursive (i - ctx.nP) ∨ k = .reflexive (i - ctx.nP)) →
    w.getAppFn = .fvar i ty → ctx.nP ≤ i → i < ctx.hiAt 0 →
    w.getAppArgs.length = ctx.nIdxs.getD (i - ctx.nP) 0 →
    (∀ x ∈ w.getAppArgs, x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) →
    FieldLeaf env ctx prog ts w k
  | progress {i ty h} :
    w.getAppFn = .fvar i ty → ctx.hiAt 0 ≤ i → i < ctx.hiAt prog.length →
    prog.reverse[i - ctx.hiAt 0]? = some h → w.getAppArgs.length = h.nIdx →
    (∀ x ∈ w.getAppArgs, x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) →
    FieldLeaf env ctx prog ts w .inProgress
  | nested {b n us nPc nI L cty grp anc kids} :
    w.getAppFn = .const n us → ctx.names.contains n = false →
    ConLeche.nestContainer ctx n = some (nPc, L) → w.getAppArgs.length = nPc + nI →
    ConLeche.nestInstType (m := ConLeche.CheckM) ctx (pureOps .verified) env (ctx.hiAt prog.length)
      ⟨n, us, w.getAppArgs.take nPc⟩ = .ok (nI, cty) →
    (∀ x ∈ w.getAppArgs.drop nPc, x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) →
    (∀ x ∈ w.getAppArgs.take nPc, x.bvarB = 0 ∧ Expr.WScoped (ctx.hiAt prog.length) x) →
    n ∈ grp.map (·.1) → PosTree.node prog anc ⟨n, us, w.getAppArgs.take nPc⟩ grp kids ∈ ts →
    FieldLeaf env ctx prog ts w (.nested b)

structure FieldMeaning (env : Env) (dep : Nat) (e : Expr) (bs : List Expr) (w : Expr) : Prop where
  closed : ConLeche.EnvWF env → e.looseBVarsBounded 0 = true →
    (∀ x ∈ bs, x.looseBVarsBounded 0 = true) ∧ w.looseBVarsBounded 0 = true
  read : ∀ {U : Type u} [SetTheory U] {M : Name → List Nat → U} {φ : Name → Nat}
    {P : (Nat → U) → Prop}, RedSound M φ env → Frame dep e → FrameDom M φ P e →
    (closeTelescope bs dep w).looseBVarsBounded 0 = true ∧
    Expr.WScoped dep (closeTelescope bs dep w) ∧
    FramesAt dep bs ∧ Frame (dep + bs.length) w ∧ CloseOk closeTelescope dep bs w ∧
    ∀ σ, P σ →
      evalF M φ e σ = piTele (openTele M φ ρ₀ σ dep bs) (fun as => eval M φ (setFs σ dep as) ρ₀ w) ∧
      ∀ as, FitsS (openTele M φ ρ₀ σ dep bs) as →
        FvarsOk M φ (setFs σ dep as) w ∧ WellDenotedTy M φ (setFs σ dep as) ρ₀ w

section Walk

variable {env : Env} {ctx : NestCtx} {prog : List NestHole} {ts : List PosTree}
  {dep : Nat} {e w : Expr} {k : NestFieldKind}

@[expose] def PreservesRes (env : Env) : Prop :=
  ∀ d e w, (pureOps .verified).whnf env d e = .ok w → Res env e → Res env w

/-! ## The walk keeps its frame -/

/-- The walk's whnf keeps the frame and adds no leaf. -/
theorem frame_whnf (hwf : ConLeche.EnvWF env) {dep : Nat} {e w : Expr}
    (hw : (pureOps .verified).whnf env dep e = .ok w) (hfr : Frame dep e) :
    Frame dep w ∧ LeavesSub w e := by
  have hw' : ConLeche.whnf .verified false env dep e = .ok w := hw
  have hsub := ConLeche.whnf_fvarLeaves hwf hw'
  exact ⟨⟨ConLeche.whnf_WScoped hwf hw' hfr.1, ConLeche.whnf_looseBVars hwf hw' hfr.2.1,
    fun l hl => hfr.2.2 l (hsub l hl)⟩, hsub⟩

private theorem frame_close {a b nd nb : Expr} (hf : Frame dep (.forallE a b))
    (ha : Frame dep nd ∧ LeavesSub nd a)
    (hb : Frame (dep + 1) nb ∧ LeavesSub nb (b.instantiate1 (.fvar dep a))) :
    Frame dep (.forallE nd (nb.abstract1 dep)) ∧
      LeavesSub (.forallE nd (nb.abstract1 dep)) (.forallE a b) := by
  have hsub : LeavesSub (.forallE nd (nb.abstract1 dep)) (.forallE a b) := by
    intro l hl
    simp only [Expr.fvarLeaves, List.mem_append] at hl ⊢
    rcases hl with hl | hl
    · exact Or.inl (ha.2 l hl)
    have ⟨hl₁, hl₂⟩ := Expr.fvarLeaves_abstract1_lt nb 0 hb.1.1 l hl
    rcases Expr.fvarLeaves_instantiate1 b 0 (hb.2 l hl₁) with h | h
    · exact Or.inr h
    simp only [Expr.fvarLeaves, List.mem_cons] at h
    rcases h with rfl | h
    · exact absurd hl₂ (by simp)
    exact Or.inl h
  refine ⟨⟨?_, ?_, fun l hl => hf.2.2 l (hsub l hl)⟩, hsub⟩
  · simp only [Expr.WScoped]
    exact ⟨ha.1.1, ConLeche.WScoped.abstract1 0 hb.1.1⟩
  · exact Bool.and_eq_true_iff.mpr
      ⟨ha.1.2.1, ConLeche.looseBVarsBounded_abstract1 nb 0 hb.1.2.1⟩

/-- **What a derivation keeps of its input's frame**: a field's output framed at its depth with
the input's leaves; a telescope's one output per field, its result bvar-closed, and its closed
normal form framed with the input's leaves. -/
structure WalkField (env : Env) (ctx : NestCtx) (prog : List NestHole) (ts : List PosTree)
    (d : Nat) (e : Expr) (k : NestFieldKind) (nd : Expr) : Prop where
  resolve : PreservesRes env → Res env e → Res env nd ∧ ∀ t ∈ ts, ∀ x ∈ t.key.ds, Res env x
  frame : ConLeche.EnvWF env → Frame d e → Frame d nd ∧ LeavesSub nd e
  scope : ConLeche.EnvWF env → ctx.hiAt prog.length ≤ d → ScB d e →
    ScB d nd ∧ (k = .ordinary → nd.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false)
  out : ∀ {U : Type u} [SetTheory U] {M : Name → List Nat → U} {φ : Name → Nat}
    {P : (Nat → U) → Prop}, RedSound M φ env → ctx.hiAt prog.length ≤ d →
    Frame d e → FrameDom M φ P e → OutOk M φ ctx prog d P k nd e
  shape : k ≠ .ordinary → ∃ bs w, nd = closeTelescope bs d w ∧
    FieldMeaning.{u} env d e bs w ∧ FieldLeaf env ctx prog ts w k ∧
    ∀ x ∈ bs, x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false

theorem FieldLeaf.nonordinary (h : FieldLeaf env ctx prog ts w k) : k ≠ .ordinary := by
  cases h with
  | member hk => rcases hk with rfl | rfl <;> simp
  | progress | nested => simp

theorem WalkField.leaf (hw : (pureOps .verified).whnf env dep e = .ok w)
    (hl : FieldLeaf env ctx prog ts w k)
    (hs : ∀ t ∈ ts, ∀ x ∈ t.key.ds, x ∈ w.getAppArgs) : WalkField.{u} env ctx prog ts dep e k w := by
  refine ⟨fun hr he => ⟨hr _ _ _ hw he, fun t ht x hx =>
    ConLeche.Verify.res_getAppArgs (hr _ _ _ hw he) x (hs t ht x hx)⟩, fun wf => frame_whnf wf hw,
    fun wf _ he => ⟨?_, fun hk => (hl.nonordinary hk).elim⟩,
    ?_, fun _ => ⟨[], w, rfl, ⟨?_, ?_⟩, hl, fun _ hx => nomatch hx⟩⟩
  · exact ⟨ConLeche.whnf_WScoped wf hw he.1, ConLeche.whnf_looseBVars wf hw he.2⟩
  · intro U _ M φ P hred _ hf hP
    have ⟨hwf, _, _, he⟩ := whnf_stepS hred hw hf hP
    exact ⟨hwf.2.1, hwf.1, fun hk => (hl.nonordinary hk).elim, fun σ hσ => (he σ hσ).symm⟩
  · exact fun wf he => ⟨fun _ hx => (nomatch hx), ConLeche.whnf_looseBVars wf hw he⟩
  · intro U _ M φ P hred hfr hP
    have ⟨hfw, _, hPw, heq⟩ := whnf_stepS hred hw hfr hP
    refine ⟨hfw.2.1, hfw.1, fun m hm => absurd hm (Nat.not_lt_zero _), hfw, trivial,
      fun σ hσ => ⟨?_, fun as hfit => ?_⟩⟩
    · rw [heq σ hσ]
      simp only [evalF, openTele, piTele_nil, setFs_nil]
    · cases as with
      | nil => simpa using hPw σ hσ
      | cons _ _ => exact hfit.elim

theorem WalkField.pi {dep₀ : Nat} {a b nb : Expr}
    (hw : (pureOps .verified).whnf env dep₀ e = .ok (.forallE a b))
    (ha : a.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false)
    (ih : WalkField.{u} env ctx prog ts (dep₀ + 1) (b.instantiate1 (.fvar dep₀ a)) k nb) :
    WalkField.{u} env ctx prog ts dep₀ e k (.forallE a (nb.abstract1 dep₀)) := by
  refine ⟨?_, ?_, ?_, ?_, fun hk => ?_⟩
  · intro hr he
    have ⟨haR, hbR⟩ := res_forall.mp (hr _ _ _ hw he)
    have ⟨hn, hs⟩ := ih.resolve hr (res_open haR hbR)
    exact ⟨res_forall.mpr ⟨haR, res_abstract1 dep₀ nb 0 hn⟩, hs⟩
  · intro wf he
    have ⟨hf, hs⟩ := frame_whnf wf hw he
    have ⟨hfa, hwb, hbb, hLb, _, _⟩ := Rules.Frame.binder (Or.inr rfl) hf
    have ⟨hn, hn'⟩ := frame_close hf ⟨hfa, fun _ h => h⟩
      (ih.frame wf (Rules.Frame.open hfa hwb hbb hLb))
    exact ⟨hn, fun l h => hs l (hn' l h)⟩
  · intro wf hhi he
    have ⟨haB, hbB⟩ := Bool.and_eq_true_iff.mp (ConLeche.whnf_looseBVars wf hw he.2)
    have hwW := ConLeche.whnf_WScoped wf hw he.1
    simp only [Expr.WScoped] at hwW
    have ⟨⟨hnbW, hnbB⟩, hord⟩ := ih.scope wf (by omega)
      ⟨Expr.WScoped.instantiate1 hwW.1 0 hwW.2, ConLeche.looseBVarsBounded_instantiate1 b 0 hbB⟩
    have hdep : ¬ (ctx.nP ≤ dep₀ ∧ dep₀ < ctx.hiAt prog.length) := by omega
    refine ⟨⟨?_, Bool.and_eq_true_iff.mpr ⟨haB, ConLeche.looseBVarsBounded_abstract1 _ 0 hnbB⟩⟩,
      fun hk => ?_⟩
    · simp only [Expr.WScoped]; exact ⟨hwW.1, ConLeche.WScoped.abstract1 0 hnbW⟩
    · simp only [Expr.nestOcc, nestOcc_abstract1 hdep, ha, hord hk, Bool.or_self]
  · intro U _ M φ P hred hhi hf hP
    have ⟨hfw, _, hPw, heq⟩ := whnf_stepS hred hw hf hP
    have ⟨hPb, _⟩ := FrameDom.open hfw hPw
    have ⟨hfa, hwb, hbb, hLb, _, _⟩ := Rules.Frame.binder (Or.inr rfl) hfw
    have ⟨hnbB, hnbW, hnbO, hnbr⟩ := ih.out hred (by omega) (Rules.Frame.open hfa hwb hbb hLb) hPb
    have hpi := (show evalF M φ (.forallE a b) =
        piF dep₀ (evalF M φ a) (evalF M φ (b.instantiate1 (.fvar dep₀ a))) from
      evalF_forallE hwb.fvarsBelow)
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
  obtain ⟨bs, w, rfl, hp, hl, hbs⟩ := ih.shape hk
  refine ⟨a :: bs, w, rfl, ⟨?_, ?_⟩, hl, List.forall_mem_cons.mpr ⟨ha, hbs⟩⟩
  · intro wf he
    have ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp (ConLeche.whnf_looseBVars wf hw he)
    have ⟨ht, hw⟩ := hp.closed wf (ConLeche.looseBVarsBounded_instantiate1 b 0 hb)
    exact ⟨List.forall_mem_cons.mpr ⟨ha, ht⟩, hw⟩
  · intro U _ M φ P hred hfr hP
    have ⟨hfw, _, hPw, heq⟩ := whnf_stepS hred hw hfr hP
    have ⟨hPb, _⟩ := FrameDom.open hfw hPw
    have ⟨hfa, hwb, hbb, hLb, _, _⟩ := Rules.Frame.binder (Or.inr rfl) hfw
    have ⟨hnbB, hnbW, hFs, hFw, hok, hval⟩ := hp.read hred (Rules.Frame.open hfa hwb hbb hLb) hPb
    refine ⟨?_, ?_, FramesAt.cons hfa hFs, by simpa [Nat.add_assoc, Nat.add_comm 1] using hFw,
      ⟨hnbB, hnbW.fvarsBelow, hok⟩, fun σ hσ => ⟨?_, ?_⟩⟩
    · exact Bool.and_eq_true_iff.mpr ⟨hfa.2.1, ConLeche.looseBVarsBounded_abstract1 _ 0 hnbB⟩
    · simp only [closeTelescope, Expr.WScoped]
      exact ⟨hfa.1, ConLeche.WScoped.abstract1 0 hnbW⟩
    · rw [heq σ hσ]
      simp only [evalF, eval_forallE, openTele, piTele_cons]
      refine piV_congr fun x hx => ?_
      rw [← eval_open hwb.fvarsBelow x ρ₀ (ty := a)]
      have h := (hval (setF σ dep₀ x) ⟨σ, x, rfl, hσ, hx⟩).1
      simp only [evalF] at h
      rw [h]
      rfl
    · intro as hfit
      cases as with
      | nil => exact hfit.elim
      | cons x as =>
        rw [setFs_cons]
        exact (hval (setF σ dep₀ x) ⟨σ, x, rfl, hσ, hfit.1⟩).2 as hfit.2

@[expose] def FieldDomain (d : Nat) (e : Expr) (i : Nat) : Prop :=
    ∀ {U : Type u} [SetTheory U] {M : Name → List Nat → U} {φ : Name → Nat}
      {P : (Nat → U) → Prop}, Frame d e → FrameDom M φ P e →
      Frame (d + i) (openDomE e d i) ∧ FrameDom M φ (chainS M φ e d P i) (openDomE e d i)

structure WalkTele (env : Env) (ctx : NestCtx) (prog : List NestHole) (ts : List PosTree)
    (d n : Nat) (e : Expr) (ks : List NestFieldKind) (nds : List Expr) (res : Expr) : Prop where
  length : nds.length = n
  resolve : PreservesRes env → Res env e → Res env res ∧ (∀ x ∈ nds, Res env x) ∧
    ∀ t ∈ ts, ∀ x ∈ t.key.ds, Res env x
  frame : ConLeche.EnvWF env → Frame d e → res.looseBVarsBounded 0 = true ∧
    Frame d (closeTelescope nds d res) ∧ LeavesSub (closeTelescope nds d res) e
  scope : ConLeche.EnvWF env → ctx.hiAt prog.length ≤ d → ScB d e →
    res.looseBVarsBounded 0 = true ∧ ∀ x ∈ nds, x.looseBVarsBounded 0 = true
  out : ∀ {U : Type u} [SetTheory U] {M : Name → List Nat → U} {φ : Name → Nat}
    {P : (Nat → U) → Prop}, RedSound M φ env → ctx.hiAt prog.length ≤ d →
    Frame d e → FrameDom M φ P e → OutTele M φ ctx prog ks nds d P e
  get : ∀ i, i < n → ∃ k nd us, ks[i]? = some k ∧ nds[i]? = some nd ∧
    (∀ t ∈ us, t ∈ ts) ∧ WalkField.{u} env ctx prog us (d + i) (openDomE e d i) k nd ∧
    (ScB d e → ScB (d + i) (openDomE e d i)) ∧
    FieldDomain.{u} d e i

private theorem openScB {a b : Expr} (h : ScB dep (.forallE a b)) :
    ScB dep a ∧ ScB (dep + 1) (b.instantiate1 (.fvar dep a)) := by
  have hw := h.1
  simp only [Expr.WScoped] at hw
  have ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h.2
  exact ⟨⟨hw.1, ha⟩, Expr.WScoped.instantiate1 hw.1 0 hw.2,
    ConLeche.looseBVarsBounded_instantiate1 b 0 hb⟩

theorem WalkTele.cons {a b nd res : Expr} {ks : List NestFieldKind} {nds : List Expr}
    {us : List PosTree} {n : Nat}
    (h : WalkField.{u} env ctx prog ts dep a k nd)
    (ht : WalkTele.{u} env ctx prog us (dep + 1) n (b.instantiate1 (.fvar dep a)) ks nds res) :
    WalkTele.{u} env ctx prog (ts ++ us) dep (n + 1) (.forallE a b) (k :: ks) (nd :: nds) res := by
  refine ⟨by simp [ht.length], ?_, ?_, ?_, ?_, ?_⟩
  · intro hr he
    have ⟨ha, hb⟩ := res_forall.mp he
    have ⟨hr', hall, hu⟩ := ht.resolve hr (res_open ha hb)
    have ⟨hd, hs⟩ := h.resolve hr ha
    exact ⟨hr', List.forall_mem_cons.mpr ⟨hd, hall⟩, List.forall_mem_append.mpr ⟨hs, hu⟩⟩
  · intro wf he
    have ⟨ha, hw, hb, hl, _, _⟩ := Rules.Frame.binder (Or.inr rfl) he
    have ⟨hr, hn⟩ := ht.frame wf (Rules.Frame.open ha hw hb hl)
    exact ⟨hr, frame_close he (h.frame wf ha) hn⟩
  · intro wf hi he
    have ⟨ha, hb⟩ := openScB he
    have ⟨hr, hall⟩ := ht.scope wf (by omega) hb
    exact ⟨hr, List.forall_mem_cons.mpr ⟨(h.scope wf hi ha).1.2, hall⟩⟩
  · intro U _ M φ P hred hi hf hP
    have ⟨ha, hw, hb, hl, _, _⟩ := Rules.Frame.binder (Or.inr rfl) hf
    have ⟨hPb, hPa⟩ := FrameDom.open hf hP
    exact .cons (h.out hred hi ha hPa) (ht.out hred (by omega) (Rules.Frame.open ha hw hb hl) hPb)
  intro i hi
  cases i with
  | zero =>
    refine ⟨k, nd, ts, rfl, rfl, fun _ hx => List.mem_append_left _ hx, h,
      fun he => (openScB he).1, ?_⟩
    intro U _ M φ P hf hd
    refine ⟨(Rules.Frame.binder (Or.inr rfl) hf).1, fun σ hσ => ?_⟩
    cases hσ with | zero hx => exact (FrameDom.open hf hd).2 σ hx
  | succ i =>
    have ⟨k', nd', us', hk, hn, hs, hr, hb, hm⟩ := ht.get i (by omega)
    refine ⟨k', nd', us', hk, hn, fun _ hx => List.mem_append_right _ (hs _ hx), ?_⟩
    rw [show dep + (i + 1) = dep + 1 + i by omega]
    refine ⟨hr, fun he => hb (openScB he).2, ?_⟩
    intro U _ M φ P hf hd
    have ⟨ha, hw, hbb, hl, _, _⟩ := Rules.Frame.binder (Or.inr rfl) hf
    have ⟨hf', hd'⟩ := hm (Rules.Frame.open ha hw hbb hl) (FrameDom.open hf hd).1
    refine ⟨?_, fun σ hσ => ?_⟩
    · rw [show dep + (i + 1) = dep + 1 + i by omega]; exact hf'
    cases hσ with | succ hx => exact hd' σ hx

/-- **A frame's constructors, each derived and TYPED** (with the
constructor's inference at the frame's depth). -/
@[expose] def WalkCtors (env : Env) (ctx : NestCtx) (prog : List NestHole) (hi : Nat)
    (us : List ConLeche.Level) (ds : List Expr) (names : List Name) (holes : List Expr)
    (cs : List (ConLeche.ConstantVal × Nat)) (ts : List PosTree) : Prop :=
  ∀ x ∈ cs, ∃ crest ks nds cur ts' ty sv,
    ConLeche.nestCrest names us ds holes (x.1.type.instantiateLevelParams x.1.levelParams us)
      = some crest ∧ (pureOps .verified).inferType env hi crest = .ok ty ∧
    (pureOps .verified).ensureSort env hi ty = .ok sv ∧
    PosD (pureOps .verified) env ctx (.tele prog hi x.2 0 crest ks nds cur) ts' ∧
    WalkTele.{u} env ctx prog ts' hi x.2 crest ks nds cur ∧ ∀ t ∈ ts', t ∈ ts

theorem posD_walk {J : PosJ} (h : PosD (pureOps .verified) env ctx J ts) : match J with
    | .field pr d _ e k nd => WalkField.{u} env ctx pr ts d e k nd
    | .tele pr base n j cur ks nds res => WalkTele.{u} env ctx pr ts (base + j) n cur ks nds res
    | .ctors pr hi us ds names holes cs => WalkCtors.{u} env ctx pr hi us ds names holes cs ts
    | .frame pr us ds grp => ∃ cs, ConLeche.groupCtors ctx ds.length (grp.map (·.1)) = some cs ∧
      WalkCtors.{u} env ctx ((ConLeche.grpNews us ds (ctx.hiAt pr.length) grp).reverse ++ pr)
        (ctx.hiAt pr.length + grp.length) us ds (grp.map (·.1))
        (ConLeche.grpHoles (ctx.hiAt pr.length) grp) cs ts
    | .seed _ => True := by
  induction h with
  | const hw hocc =>
    refine ⟨fun hr he => ⟨?_, fun _ h => nomatch h⟩, fun wf he => ?_, fun wf _ he => ?_, ?_,
      fun hk => (hk rfl).elim⟩
    · split
      · exact hr _ _ _ hw he
      · exact he
    · split
      · exact frame_whnf wf hw he
      · exact ⟨he, fun _ h => h⟩
    · split
      · exact ⟨⟨ConLeche.whnf_WScoped wf hw he.1, ConLeche.whnf_looseBVars wf hw he.2⟩,
          fun _ => hocc⟩
      · rename_i h
        exact ⟨he, fun _ => by simpa using h⟩
    · intro U _ M φ P hred _ hf hP
      split
      · have ⟨hwf, _, _, heq⟩ := whnf_stepS hred hw hf hP
        exact ⟨hwf.2.1, hwf.1, fun _ => hocc, fun σ hσ => (heq σ hσ).symm⟩
      · rename_i hne
        exact ⟨hf.2.1, hf.1, fun _ => by simpa using hne, fun _ _ => rfl⟩
  | pi hw _ ha _ ih => exact WalkField.pi hw ha ih
  | hole hw _ hfn hlo hhi hlen hfree =>
    exact WalkField.leaf hw (.member (by split <;> simp) hfn hlo hhi hlen hfree) (fun _ h => nomatch h)
  | frameHole hw _ hfn hlo hhi hk hfree har =>
    exact WalkField.leaf hw (.progress hfn hlo hhi hk har hfree) (fun _ h => nomatch h)
  | @contNew pr _ _ _ w n us L nPc nI cty grp ts hw _ hfn hnm hq hlen _ hidx hds
      hdsw hnI hhead _ _ _ =>
    have hm : (n, cty) ∈ grp := List.mem_of_getElem? (by rw [← List.head?_eq_getElem?]; exact hhead)
    exact WalkField.leaf hw (.nested hfn hnm hq hlen hnI hidx
      (fun x hx => ⟨(hds x hx).1, hdsw x hx⟩) (List.mem_map_of_mem (f := (·.1)) hm)
      (List.mem_singleton_self _)) (by
        intro t ht
        obtain rfl := List.mem_singleton.mp ht
        exact fun _ h => List.mem_of_mem_take h)
  | contHit hw _ hfn hnm hq hlen _ hidx hds hdsw hnI hmem _ _ =>
    exact WalkField.leaf hw (.nested hfn hnm hq hlen hnI hidx
      (fun x hx => ⟨(hds x hx).1, Expr.WScoped.mono
        (by simp only [NestCtx.hiAt]; omega) (hdsw x hx)⟩) hmem (List.mem_singleton_self _)) (by
          intro t ht
          obtain rfl := List.mem_singleton.mp ht
          exact fun _ h => List.mem_of_mem_take h)
  | teleNil =>
    exact ⟨rfl, fun _ he => ⟨he, (fun _ hx => nomatch hx), fun _ h => nomatch h⟩,
      fun _ he => ⟨he.2.1, he, fun _ h => h⟩,
      fun _ _ he => ⟨he.2, fun _ hx => nomatch hx⟩, fun _ _ _ _ => .nil,
      fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | teleCons _ _ ha hb => exact WalkTele.cons ha hb
  | frame _ _ _ _ _ _ _ hctors _ _ ih => exact ⟨_, hctors, ih⟩
  | ctorsNil => intro x hx; exact nomatch hx
  | @ctorsCons prog hi us ds names holes cv nF cs crest ty sv ks nds cur ts ts' _ hcrest hty hsort
      htele _ _ _ _ ih ihrest =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨crest, ks, nds, cur, ts, ty, sv, hcrest, hty, hsort, htele, ih,
        fun t ht => List.mem_append_left _ ht⟩
    · have ⟨c', k', n', cu', ts'', ty', u', h1, h2, h3, h4, hw, h5⟩ := ihrest x hx
      exact ⟨c', k', n', cu', ts'', ty', u', h1, h2, h3, h4, hw,
        fun t ht => List.mem_append_right _ (h5 t ht)⟩
  | seed => trivial

end Walk

end ConLeche.Model
