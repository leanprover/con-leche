module

public import ConLeche.Model.Inductives.GenWalkRun
public import ConLeche.Semantics.EvalClose
public import ConLeche.Verify.EnvExt.Reads
public import ConLeche.Verify.Inductives.ClassGenScope
import ConLeche.Verify.InferLeaves
import ConLeche.Verify.Abstract
import ConLeche.Verify.Leaves
import ConLeche.Model.Inductives.NestPosOut

public section

/-!
# A recursive field's walk, read at its frames (task NOTERM, wave B, L5 Gen bulk, phase 4)

The value half of `posD_recShape` (`Verify/Inductives/GenWalkFacts.lean`), by induction on the
positivity derivation, never on the run: a recursive or reflexive field's walked normal form is
a closed telescope `closeTelescope bs dep w` of hole-free domains over the member hole applied
to hole-free indices, and the field's INPUT `e` reads, at every frame of a set `P` where `e` is
a placed, graded type, as `piTele` of the opened domains of the hole's value applied to the
indices' values, the leaf a graded type along every fit (`posD_walk`; the whnf steps by
`whnf_stepS`, the binders by `FrameDom.open`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS teleNth)
open ConLeche (Env Expr Name NestCtx NestHole NestFieldKind PosD PosJ PosTree pureOps ρ₀
  closeTelescope ScB)
open ConLeche.Verify (Res res_forall res_open res_abstract1)

universe w u

variable {V : Type w} [SetTheory V]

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

/-- **Hole-free pieces**: domains and leaf bvar-closed, the domains and the leaf's arguments
naming no member and no hole. -/
@[expose] def HoleFreeD (ctx : NestCtx) (prog : List NestHole) (bs : List Expr) (w : Expr) :
    Prop :=
  (∀ x ∈ bs, x.looseBVarsBounded 0 = true ∧
    x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) ∧
  w.looseBVarsBounded 0 = true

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
  resolve : PreservesRes env → Res env e → Res env nd
  frame : ConLeche.EnvWF env → Frame d e → Frame d nd ∧ LeavesSub nd e
  scope : ConLeche.EnvWF env → ctx.hiAt prog.length ≤ d → ScB d e →
    ScB d nd ∧ (k = .ordinary → nd.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false)
  shape : k ≠ .ordinary → ∃ bs w, nd = closeTelescope bs d w ∧
    FieldMeaning.{u} env d e bs w ∧ FieldLeaf env ctx prog ts w k ∧
    ∀ x ∈ bs, x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false

theorem FieldMeaning.holeFree {bs : List Expr} (hp : FieldMeaning env dep e bs w)
    (hwf : ConLeche.EnvWF env) (he : e.looseBVarsBounded 0 = true)
    (hf : ∀ x ∈ bs, x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) :
    HoleFreeD ctx prog bs w := by
  have ⟨hb, hw⟩ := hp.closed hwf he
  exact ⟨fun x hx => ⟨hb x hx, hf x hx⟩, hw⟩

theorem FieldLeaf.nonordinary (h : FieldLeaf env ctx prog ts w k) : k ≠ .ordinary := by
  cases h with
  | member hk => rcases hk with rfl | rfl <;> simp
  | progress | nested => simp

theorem WalkField.leaf (hw : (pureOps .verified).whnf env dep e = .ok w)
    (hl : FieldLeaf env ctx prog ts w k) : WalkField.{u} env ctx prog ts dep e k w := by
  refine ⟨fun hr => hr _ _ _ hw, fun wf => frame_whnf wf hw,
    fun wf _ he => ⟨?_, fun hk => (hl.nonordinary hk).elim⟩,
    fun _ => ⟨[], w, rfl, ⟨?_, ?_⟩, hl, fun _ hx => nomatch hx⟩⟩
  · exact ⟨ConLeche.whnf_WScoped wf hw he.1, ConLeche.whnf_looseBVars wf hw he.2⟩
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
  refine ⟨?_, ?_, ?_, fun hk => ?_⟩
  · intro hr he
    have ⟨haR, hbR⟩ := res_forall.mp (hr _ _ _ hw he)
    exact res_forall.mpr ⟨haR, res_abstract1 dep₀ nb 0 (ih.resolve hr (res_open haR hbR))⟩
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
  resolve : PreservesRes env → Res env e → Res env res ∧ ∀ x ∈ nds, Res env x
  frame : ConLeche.EnvWF env → Frame d e → res.looseBVarsBounded 0 = true ∧
    Frame d (closeTelescope nds d res) ∧ LeavesSub (closeTelescope nds d res) e
  scope : ConLeche.EnvWF env → ctx.hiAt prog.length ≤ d → ScB d e →
    res.looseBVarsBounded 0 = true ∧ ∀ x ∈ nds, x.looseBVarsBounded 0 = true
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
  refine ⟨by simp [ht.length], ?_, ?_, ?_, ?_⟩
  · intro hr he
    have ⟨ha, hb⟩ := res_forall.mp he
    have ⟨hr', hall⟩ := ht.resolve hr (res_open ha hb)
    exact ⟨hr', List.forall_mem_cons.mpr ⟨h.resolve hr ha, hall⟩⟩
  · intro wf he
    have ⟨ha, hw, hb, hl, _, _⟩ := Rules.Frame.binder (Or.inr rfl) he
    have ⟨hr, hn⟩ := ht.frame wf (Rules.Frame.open ha hw hb hl)
    exact ⟨hr, frame_close he (h.frame wf ha) hn⟩
  · intro wf hi he
    have ⟨ha, hb⟩ := openScB he
    have ⟨hr, hall⟩ := ht.scope wf (by omega) hb
    exact ⟨hr, List.forall_mem_cons.mpr ⟨(h.scope wf hi ha).1.2, hall⟩⟩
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
    refine ⟨fun hr he => ?_, fun wf he => ?_, fun wf _ he => ?_, fun hk => (hk rfl).elim⟩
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
  | pi hw _ ha _ ih => exact WalkField.pi hw ha ih
  | hole hw _ hfn hlo hhi hlen hfree =>
    exact WalkField.leaf hw (.member (by split <;> simp) hfn hlo hhi hlen hfree)
  | frameHole hw _ hfn hlo hhi hk hfree har =>
    exact WalkField.leaf hw (.progress hfn hlo hhi hk har hfree)
  | @contNew pr _ _ _ w n us L nPc nI cty grp ts hw _ hfn hnm hq hlen _ hidx hds
      hdsw hnI hhead _ _ _ =>
    have hm : (n, cty) ∈ grp := List.mem_of_getElem? (by rw [← List.head?_eq_getElem?]; exact hhead)
    exact WalkField.leaf hw (.nested hfn hnm hq hlen hnI hidx
      (fun x hx => ⟨(hds x hx).1, hdsw x hx⟩) (List.mem_map_of_mem (f := (·.1)) hm)
      (List.mem_singleton_self _))
  | contHit hw _ hfn hnm hq hlen _ hidx hds hdsw hnI hmem _ _ =>
    exact WalkField.leaf hw (.nested hfn hnm hq hlen hnI hidx
      (fun x hx => ⟨(hds x hx).1, Expr.WScoped.mono
        (by simp only [NestCtx.hiAt]; omega) (hdsw x hx)⟩) hmem (List.mem_singleton_self _))
  | teleNil =>
    exact ⟨rfl, fun _ he => ⟨he, fun _ hx => nomatch hx⟩,
      fun _ he => ⟨he.2.1, he, fun _ h => h⟩,
      fun _ _ he => ⟨he.2, fun _ hx => nomatch hx⟩, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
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

theorem eval_fieldHole {M : Name → List Nat → V} {φ : Name → Nat}
    {w ty : Expr} {i d : Nat} (hfn : w.getAppFn = .fvar i ty) (hi : i < d)
    (σ : Nat → V) (as : List V) :
    eval M φ (setFs σ d as) ρ₀ w =
      appList (σ i) (w.getAppArgs.map (eval M φ (setFs σ d as) ρ₀)) := by
  conv => lhs; rw [← Expr.mkAppN_getApp w]
  rw [eval_mkAppN_appList, hfn, eval_fvar, setFs_lt as hi]

/-! ## 3. At the root crest -/

/-- **A nonordinary field at the root crest**: the field's opened telescope, its leaf
and the interpretation at every fitting hole tuple and field spine. -/
theorem rootField_read {M₁ : Name → List Nat → V} {p : ConLeche.BlockShape} {env₁ : Env}
    {d : BlockData V} {ψ : Name → Nat} {ps : List V} {c j : Nat}
    (h : RootReads M₁ p env₁ d ψ ps c j) (hred : RedSound M₁ ψ env₁)
    (hd : d.nP + d.k = (rootCtx p env₁).hiAt 0)
    {ks : List NestFieldKind} {nds : List Expr} {cur : Expr} {ts : List PosTree}
    (htele : PosD (pureOps .verified) env₁ (rootCtx p env₁)
      (.tele [] ((rootCtx p env₁).hiAt 0) (d.nF c j) 0 (rootCrest p env₁ c j) ks nds cur) ts)
    (hfr : Frame ((rootCtx p env₁).hiAt 0) (rootCrest p env₁ c j))
    (hst : ((rootCrest p env₁ c j).stripPis (d.nF c j)).isSome = true)
    {i : Nat} (hi : i < d.nF c j) (hin : i < nds.length)
    (hne : ks[i]? ≠ some .ordinary) :
    ∃ k us bs w, ks[i]? = some k ∧ (∀ t ∈ us, t ∈ ts) ∧
      nds[i] = closeTelescope bs (d.nP + d.k + i) w ∧
      FieldLeaf env₁ (rootCtx p env₁) [] us w k ∧
      FramesAt (d.nP + d.k + i) bs ∧ Frame (d.nP + d.k + i + bs.length) w ∧
      CloseOk closeTelescope (d.nP + d.k + i) bs w ∧
      (∀ x ∈ bs,
        x.nestOcc (rootCtx p env₁).names (rootCtx p env₁).nP ((rootCtx p env₁).hiAt 0) = false) ∧
      ∀ (X : Nat → V), InTupleSpace (d.w ψ) d.k (d.toLfp.idx ψ ps) X → ∀ (fs : List V),
        FitsS (d.fields ψ c j ps (d.toLfp.holes ψ ps X)) fs →
      teleNth (d.fields ψ c j ps (d.toLfp.holes ψ ps X)) i (fs.take i) =
        piTele (openTele M₁ ψ ρ₀ (blockFrame d.nP d.k ps (d.toLfp.holes ψ ps X) (fs.take i))
          (d.nP + d.k + i) bs) (fun as =>
          eval M₁ ψ (setFs (blockFrame d.nP d.k ps (d.toLfp.holes ψ ps X) (fs.take i))
            (d.nP + d.k + i) as) ρ₀ w) ∧
      ∀ as, FitsS (openTele M₁ ψ ρ₀
          (blockFrame d.nP d.k ps (d.toLfp.holes ψ ps X) (fs.take i)) (d.nP + d.k + i) bs) as →
        FvarsOk M₁ ψ (setFs (blockFrame d.nP d.k ps (d.toLfp.holes ψ ps X) (fs.take i))
            (d.nP + d.k + i) as) w ∧
          WellDenotedTy M₁ ψ (setFs (blockFrame d.nP d.k ps (d.toLfp.holes ψ ps X) (fs.take i))
            (d.nP + d.k + i) as) ρ₀ w := by
  have ⟨k, nd, us, heq, hn, hs, H, _, hdom⟩ := (posD_walk.{w} htele).get i hi
  obtain ⟨bs, w, rfl, hp, hl, hbs⟩ := H.shape (fun hk => hne (hk ▸ heq))
  have ⟨hf, hd'⟩ := hdom hfr h.dom
  have ⟨_, _, hFs, hFw, hok, hv⟩ := hp.read hred hf hd'
  have hnd := Option.some.inj ((List.getElem?_eq_getElem hin).symm.trans hn)
  simp only [Nat.add_zero, ← hd] at hv hnd hFs hFw hok
  refine ⟨k, us, bs, w, heq, hs, hnd, hl, hFs, hFw, hok, hbs, fun X hX fs hfs => ?_⟩
  rw [rootReads_teleNth h hX hfs hi]
  exact hv _ (rootReads_openFits h hX hst hfs hi)

end ConLeche.Model
