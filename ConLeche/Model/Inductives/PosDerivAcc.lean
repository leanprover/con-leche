module

public import ConLeche.Model.Inductives.PosOcc
public import ConLeche.Model.Rules.Motive
import ConLeche.Verify.InferLemmas
import ConLeche.Semantics.EvalKit
import ConLeche.Verify.Rules.Bridge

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
    AccConcl w ctx prog nf R (evalF M φ e) ∧ OutMent dep e nf ∧
      OutOk M φ ctx prog dep P k nf e

/-- **What a telescope derivation proves** (the old `AccJ` at `tele`). -/
@[expose] def TeleAccJ (ok : Prop) (prog : List NestHole) (base nF j : Nat) (cur : Expr)
    (ks : List NestFieldKind) (nds : List Expr) (res : Expr) : Prop :=
  ((∃ k ∈ ks, k.flat = false) → ok) → ctx.hiAt prog.length ≤ base + j →
  Frame (base + j) cur →
  ∀ {P : (Nat → V) → Prop} {R : FrameRel V}, FrameDom M φ P cur → HoleRelA w ctx prog P R →
    PiAccThen M φ w ctx prog (ResultAt ctx prog (base + j + nF) res) nF (base + j) nds R cur ∧
      OutTele M φ ctx prog ks nds (base + j) P cur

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

end ConLeche.Model
