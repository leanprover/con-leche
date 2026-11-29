module

public import ConLeche.Model.Inductives.ContFrameAccS
import ConLeche.Verify.Inductives.NestContInv
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.Leaves
import ConLeche.Verify.EnvWF
import ConLeche.Semantics.EvalKit
import ConLeche.Verify.Cached.Erase
import ConLeche.Verify.Inductives.NestScope

public section

/-!
# The concrete container kit, on values (task NOTERM, L5 Cont)

The value form of the container half of `PosDerivAcc.lean` (`ContOk`, `FrameAccJ`, the `ctors`
judgment's `CtorWalkedA`, `contNew_accD`, `keyAcc_of_frameD`/`contHit_acc`) and of `ContSem.lean`'s
coverage (`ContCover`, `ContBlockOk`): a `ContAccKitS m.M φ w ctx env` for nested blocks, over
`EnvModelS`'s recorded blocks (`LfpDatumS`).

* **the kit's `ok`** (`ContOkS`): coverage (`ContCoverS`: the walk's context reads the
  environment, every stored inductive but `Quot` off the block is a member of a recorded block,
  every recorded block read as `ContBlockOkS` says) and the walk context's sort at the level;
* **a frame's judgment** (`FrameJS`): at every recorded block holding the frame's head, along
  every hole relation of the walk's context at whose frames the key's parameters are placed and
  graded, the block at the level at the fitting pairs and the group's carriers accessible at
  the key's values (`FrameAccOutS`, `ContFrameAccS.lean`).  No depth: the key's parameters are
  read at the enclosing frame itself (`keyValsS`), so `FrameRel.drop`/`dropBase`/`unlift` go;
* **the `ctors` judgment** (`CtorsJS`): every constructor of the list, at the frames of a hole
  relation where its crest is a placed, graded type, walked (`CtorWalkedAS`: its telescope's
  `PiAccThenS` and `OutTeleS`, the `ctors` rule's facts);
* **the container rules** (`contNewS`, `contHitS`): the leaf (`accConclS_of_frameAccOutS`) at
  the frame's conclusion; a cache hit reads its frame's conclusion at the empty frame stack
  through the TRUNCATION of the frame holes (`truncS`, `FrameAccOutS.comap`) — the old
  `HoleRelA.extendEmpty`/`frameAccOut_unextend`/`KeyAcc` triple is one frame map;
* **the frame rule** is the kit's remaining input (`FrameStepS`): the frame's conclusion from its
  walked constructors.  `frameAccOutS_of` (`ContFrameAccS.lean`) reduces it to one constructor's
  accessibility (`FrameCtorAccS`) and the index sets agreeing along the relation; what produces
  those from `CtorWalkedAS` (the crest's reading as the recorded fields, `frameCrest_eq` +
  `eval_substFvars` + `LfpCtorReadsS`; the walk's bounds read no hole (U4); the frame's hole
  relation, `frameRelAS_holeRelAS`; the block's sort, N3) is the frontier of this lane.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche.SetTheory.Tower (FitsS TeleEq)
open ConLeche (Env Expr Name Level ConstantVal ConstantInfo IndCaps CheckM NestCtx NestKey NestHole
  NestFieldKind PosD PosJ PosTree pureOps ρ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## Syntactic and grading pieces -/

/-- The arguments' leaves are the application's. -/
theorem leaves_mkAppN_argS {l : Nat × Expr} :
    ∀ {xs : List Expr} {f x : Expr}, x ∈ xs → l ∈ x.fvarLeaves → l ∈ (Expr.mkAppN f xs).fvarLeaves
  | [], _, _, hx, _ => nomatch hx
  | y :: ys, f, x, hx, hl => by
    simp only [Expr.mkAppN]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact head (by simp [Expr.fvarLeaves, hl])
    · exact leaves_mkAppN_argS hx hl
where
  head : ∀ {xs : List Expr} {f : Expr}, l ∈ f.fvarLeaves → l ∈ (Expr.mkAppN f xs).fvarLeaves
    | [], _, h => h
    | y :: ys, f, h => by
      simp only [Expr.mkAppN]
      exact head (by simp [Expr.fvarLeaves, h])

theorem wScoped_mkAppNS {d : Nat} :
    ∀ (as : List Expr) {f : Expr}, Expr.WScoped d (Expr.mkAppN f as) →
      Expr.WScoped d f ∧ ∀ a ∈ as, Expr.WScoped d a
  | [], _, h => ⟨h, fun _ ha => nomatch ha⟩
  | a :: as, f, h => by
    obtain ⟨hfa, has⟩ := wScoped_mkAppNS as (f := .app f a) h
    simp only [Expr.WScoped] at hfa
    refine ⟨hfa.1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hfa.2
    · exact has x hx

/-- **Placed leaves move to a valuation agreeing below the scope.** -/
theorem FvarsOk.congr_σS {M : Name → List Nat → V} {φ : Name → Nat} {σ σ' : Nat → V} {d : Nat}
    (hσ : ∀ l, l < d → σ l = σ' l) {e : Expr} (hw : Expr.WScoped d e) (h : FvarsOk M φ σ e) :
    FvarsOk M φ σ' e := by
  intro l hl
  obtain ⟨hlt, hwl⟩ := Expr.WScoped_leaves e hw l hl
  have hfb : Expr.fvarsBelow d l.2 := (hwl.mono (Nat.le_of_lt hlt)).fvarsBelow
  obtain ⟨hm, hwd, hty⟩ := h l hl
  refine ⟨?_, ?_, ?_⟩
  · rw [← hσ _ hlt, ← eval_congr_σ hσ _ hfb]; exact hm
  · exact (WD_congr_σ hσ _ hfb).mp hwd
  · rw [← eval_congr_σ hσ _ hfb]; exact hty

/-- A container's context entry is a stored inductive. -/
theorem nestContainer_findS {ctx : NestCtx} {C : Name} {q : Nat × List (ConstantVal × Nat)}
    (h : ConLeche.nestContainer ctx C = some q) :
    ∃ cv caps, ctx.find? C = some (.indInfo cv caps) := by
  unfold ConLeche.nestContainer at h
  split at h
  · rename_i cv caps hf; exact ⟨cv, caps, hf⟩
  · exact nomatch h

/-! ## Coverage -/

/-- **A recorded block, as the container case reads it** (the old `ContBlockOk`): its level
parameters distinct (every declaration header checks it), and a container instance's parameter
and index counts its own (the old route read them off the recorded constructors and the N2 run,
`ContCover.idsLen`). -/
structure ContBlockOkS (env : Env) (ctx : NestCtx) (D : LfpDatumS V) : Prop where
  /-- at a block with a member (its former's level parameters are the block's) -/
  lpsNodup : ∀ mm, mm < D.k → D.lps.Nodup
  all : ∀ mm, mm < D.k → ∀ cv caps, env.find? (D.member mm) = some (.indInfo cv caps) →
    caps.all = D.names
  nP : ∀ c, c < D.k → ∀ nP' L, ConLeche.nestContainer ctx (D.member c) = some (nP', L) →
    nP' = D.nP
  nIdx : ∀ c, c < D.k → ∀ (hi : Nat) (us : List Level) (ds : List Expr) (nI : Nat) (cty : Expr),
    ds.length = D.nP →
    ConLeche.nestInstType (m := CheckM) ctx (pureOps .verified) env hi ⟨D.member c, us, ds⟩
      = .ok (nI, cty) → nI = D.nIdx c
  /-- the members distinct (a frame's holes are the members', one each) -/
  nodup : D.names.Nodup
  /-- the operator as wide as the members (no instance components) -/
  wid : D.N = D.k
  /-- every member's constructors, as a container frame reads them, are the recorded ones -/
  ctors : ∀ c, c < D.k → ∃ nP' L, ConLeche.nestContainer ctx (D.member c) = some (nP', L) ∧
    L.length = D.nctors c ∧ ∀ j (hj : j < L.length),
      ∃ iT, env.find? (D.ctorName c j) = some (.ctorInfo L[j].1 nP' L[j].2 iT)

/-- **Coverage** (the old `ContCover`). -/
structure ContCoverS {env : Env} (m : EnvModelS V env) (ctx : NestCtx) : Prop where
  find : ∀ n, ctx.find? n = env.find? n
  cover : ∀ n cv caps, env.find? n = some (.indInfo cv caps) → ctx.names.contains n = false →
    n ≠ ConLeche.quotName → ∃ D ∈ m.lfpBlocks, ∃ mm, mm < D.k ∧ D.member mm = n
  block : ∀ D ∈ m.lfpBlocks, ContBlockOkS env ctx D

/-- **What the container rules read** (the kit's `ok`, the old `ContOk`). -/
@[expose] def ContOkS {env : Env} (m : EnvModelS V env) (φ : Name → Nat) (w : Nat)
    (ctx : NestCtx) : Prop :=
  ContCoverS m ctx ∧ ctx.sort.eval φ = w

/-! ## The judgments -/

section Judgments

variable {env : Env} (m : EnvModelS V env) (φ : Name → Nat) (w : Nat) (ctx : NestCtx)

/-- **The members of a recorded block a frame's group holds.** -/
@[expose] def InGrpS (D : LfpDatumS V) (grp : List (Name × Expr)) (c : Nat) : Prop :=
  c < D.k ∧ D.member c ∈ grp.map (·.1)

/-- **The key's parameters, scoped below the frame's hole bound.** -/
@[expose] def KeyArgsOkS (ds : List Expr) (hi : Nat) : Prop :=
  ∀ x ∈ ds, x.looseBVarsBounded 0 = true ∧ Expr.WScoped hi x ∧ Expr.LeavesBounded x

/-- **A frame's conclusion** (the old `FrameAccJ`, see the module docstring). -/
@[expose] def FrameJS (prog : List NestHole) (us : List Level) (ds : List Expr)
    (grp : List (Name × Expr)) : Prop :=
  ContOkS m φ w ctx →
  ∀ D ∈ m.lfpBlocks, ∀ mm, mm < D.k → D.member mm = (grp.headD default).1 →
  us.length = D.lps.length → ds.length = D.nP → KeyArgsOkS ds (ctx.hiAt prog.length) →
  ∀ {P₀ : (Nat → V) → Prop} {R₀ : FrameRelS V}, HoleRelAS w ctx prog P₀ R₀ →
  (∀ σ, P₀ σ → ∀ x ∈ ds, FvarsOk m.M φ σ x ∧ WellDenoted m.M φ σ ρ₀ x) →
    (∀ σ σ', fitRelS D (keyLvS D φ us) (keyValsS m.M φ ds) R₀ σ σ' → ∀ c, InGrpS D grp c →
      ∀ is, FitsS (D.ids c (keyLvS D φ us) (keyValsS m.M φ ds σ)) is →
        D.w (keyLvS D φ us) = w) ∧
    FrameAccOutS D (keyLvS D φ us) (keyValsS m.M φ ds) w (HoleQS ctx prog) ctx.nP
      (fitRelS D (keyLvS D φ us) (keyValsS m.M φ ds) R₀) (InGrpS D grp)

/-- **What a frame's derivation leaves of one constructor** (the old `CtorWalkedA`): its level
parameters distinct, its crest framed, inferred to a sort and a placed graded type at the frames,
its telescope's derivation and the `ctors` rule's facts on its result, the walked fields
accessible along the relation and their outputs reading as the inputs. -/
@[expose] def CtorWalkedAS (prog : List NestHole) (hi : Nat) (us : List Level) (ds : List Expr)
    (names : List Name) (holes : List Expr) (P : (Nat → V) → Prop) (R : FrameRelS V)
    (x : ConstantVal × Nat) : Prop :=
  x.1.levelParams.Nodup ∧ ∃ crest : Expr, ∃ ks : List NestFieldKind, ∃ nds : List Expr,
    ∃ cur : Expr, ∃ ts : List PosTree,
    ConLeche.nestCrest names us ds holes (x.1.type.instantiateLevelParams x.1.levelParams us)
      = some crest ∧
    Frame hi crest ∧ FrameDomS m.M φ P crest ∧
    PosD (pureOps .verified) env ctx (.tele prog hi x.2 0 crest ks nds cur) ts ∧
    ((List.range x.2).any fun i => ks.getD i .ordinary != .ordinary &&
      ConLeche.structUsedLater (ConLeche.closeTelescope nds hi cur) 0 i) = false ∧
    ConLeche.nestResHead cur = true ∧
    cur.getAppArgs.all (fun a => !a.nestOcc ctx.names ctx.nP hi) = true ∧
    PiAccThenS m.M φ w ctx prog (ResultAtS ctx prog (hi + x.2) cur) x.2 hi nds R crest ∧
    OutTeleS m.M φ ctx prog ks nds hi P crest

/-- **The `ctors` judgment** (the old `AccJ` at `ctors`). -/
@[expose] def CtorsJS (prog : List NestHole) (hi : Nat) (us : List Level) (ds : List Expr)
    (names : List Name) (holes : List Expr) (cs : List (ConstantVal × Nat)) : Prop :=
  ContOkS m φ w ctx → ctx.hiAt prog.length = hi →
  ∀ {P : (Nat → V) → Prop} {R : FrameRelS V}, HoleRelAS w ctx prog P R →
  ∀ (Q : ConstantVal × Nat → Prop),
  (∀ (x : ConstantVal × Nat) (crest : Expr), Q x →
    ConLeche.nestCrest names us ds holes (x.1.type.instantiateLevelParams x.1.levelParams us)
      = some crest →
    (∃ ty u, (pureOps .verified).inferType env hi crest = .ok ty ∧
      (pureOps .verified).ensureSort env hi ty = .ok u) →
    Frame hi crest ∧ FrameDomS m.M φ P crest) →
  (∀ x ∈ cs, Q x) → ∀ x ∈ cs, CtorWalkedAS m φ w ctx prog hi us ds names holes P R x

/-- **The frame rule** (the kit's remaining input, see the module docstring): the `frame` rule's
premises and its walked constructors' judgment give the frame's conclusion. -/
@[expose] def FrameStepS : Prop :=
  ∀ {prog : List NestHole} {us : List Level} {ds : List Expr} {grp : List (Name × Expr)}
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
    CtorsJS m φ w ctx ((ConLeche.grpNews us ds (ctx.hiAt prog.length) grp).reverse ++ prog)
      (ctx.hiAt prog.length + grp.length) us ds (grp.map (·.1))
      (ConLeche.grpHoles (ctx.hiAt prog.length) grp) ctors →
    FrameJS m φ w ctx prog us ds grp

end Judgments

/-! ## The `ctors` rules -/

section Ctors

variable {env : Env} {m : EnvModelS V env} {φ : Name → Nat} {w : Nat} {ctx : NestCtx}

theorem ctorsNilS {prog : List NestHole} {hi : Nat} {us : List Level} {ds : List Expr}
    {names : List Name} {holes : List Expr} : CtorsJS m φ w ctx prog hi us ds names holes [] :=
  by intro _ _ _ _ _ _ _ _ _ hx; exact nomatch hx

/-- **One frame constructor walked** (the old `ctorsCons` case of `posD_acc`). -/
theorem ctorsConsS {prog : List NestHole} {hi : Nat} {us : List Level} {ds : List Expr}
    {names : List Name} {holes : List Expr} {cv : ConstantVal} {nF : Nat}
    {cs : List (ConstantVal × Nat)} {crest ty : Expr} {sv : Level} {ks : List NestFieldKind}
    {nds : List Expr} {cur : Expr} {ts : List PosTree}
    (hnd : ConLeche.Name.nodup cv.levelParams = true)
    (hcrest : ConLeche.nestCrest names us ds holes (cv.type.instantiateLevelParams cv.levelParams us)
      = some crest)
    (hty : (pureOps .verified).inferType env hi crest = .ok ty)
    (hsort : (pureOps .verified).ensureSort env hi ty = .ok sv)
    (htele : PosD (pureOps .verified) env ctx (.tele prog hi nF 0 crest ks nds cur) ts)
    (hu4 : ((List.range nF).any fun i => ks.getD i .ordinary != .ordinary &&
      ConLeche.structUsedLater (ConLeche.closeTelescope nds hi cur) 0 i) = false)
    (hres : ConLeche.nestResHead cur = true)
    (hidx : cur.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP hi) = true)
    (ihtele : TeleAccJS m.M φ w ctx (ContOkS m φ w ctx) prog hi nF 0 crest ks nds cur)
    (ihrest : CtorsJS m φ w ctx prog hi us ds names holes cs) :
    CtorsJS m φ w ctx prog hi us ds names holes ((cv, nF) :: cs) := by
  intro hok hhi P R hR Q hprem hQ x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · obtain ⟨hfr, hP⟩ := hprem (cv, nF) crest (hQ _ List.mem_cons_self) hcrest ⟨ty, sv, hty, hsort⟩
    have := ihtele (fun _ => hok) (by omega) hfr hP hR
    exact ⟨ConLeche.nodup_of_nameNodup hnd, crest, ks, nds, cur, _, hcrest, hfr, hP, htele, hu4,
      hres, hidx, this.1, this.2⟩
  · exact ihrest hok hhi hR Q hprem (fun y hy => hQ y (List.mem_cons_of_mem _ hy)) x hx

end Ctors

/-! ## The container rules -/

section Container

variable {env : Env} {m : EnvModelS V env} {φ : Name → Nat} {w : Nat} {ctx : NestCtx}

/-- **A recorded member's instance, counted** (coverage at a member): its level, parameter and
index counts are the block's. -/
theorem contHeadAt {D : LfpDatumS V} (hD : D ∈ m.lfpBlocks) {mm : Nat} (hmm : mm < D.k)
    {us : List Level} {nPc : Nat} {L : List (ConstantVal × Nat)} (hcov : ContCoverS m ctx)
    (hC : ConLeche.nestContainer ctx (D.member mm) = some (nPc, L))
    {hi : Nat} {ds : List Expr} {nI : Nat} {cty : Expr}
    (hnI : ConLeche.nestInstType (m := CheckM) ctx (pureOps .verified) env hi
      ⟨D.member mm, us, ds⟩ = .ok (nI, cty)) (hdl : ds.length = nPc) :
    us.length = D.lps.length ∧ ds.length = D.nP ∧ nI = D.nIdx mm := by
  have hblk := hcov.block D hD
  have hnP := hblk.nP mm hmm _ _ hC
  obtain ⟨cvC, capsC, tyC, hfind, -, hF⟩ := ConLeche.nestInstType_inv hnI
  obtain ⟨-, -, hRd, -, -⟩ := m.lfp_ok D hD
  obtain ⟨cv', caps', hf', hlps, -⟩ := hRd mm hmm
  rw [hcov.find, hf'] at hfind
  obtain ⟨rfl, rfl⟩ : cv' = cvC ∧ caps' = capsC := by simpa using hfind
  refine ⟨by rw [← hlps]; exact hF.lvls, by rw [hdl, hnP], ?_⟩
  exact hblk.nIdx mm hmm hi us ds nI cty (by rw [hdl, hnP]) hnI

/-- **A container instance's head, recorded** (coverage at the head). -/
theorem contHead {n : Name} {us : List Level} {nPc : Nat} {L : List (ConstantVal × Nat)}
    (hcov : ContCoverS m ctx) (hnm : ctx.names.contains n = false)
    (hC : ConLeche.nestContainer ctx n = some (nPc, L)) (hquot : n ≠ ConLeche.quotName)
    {hi : Nat} {ds : List Expr} {nI : Nat} {cty : Expr}
    (hnI : ConLeche.nestInstType (m := CheckM) ctx (pureOps .verified) env hi ⟨n, us, ds⟩
      = .ok (nI, cty)) (hdl : ds.length = nPc) :
    ∃ D ∈ m.lfpBlocks, ∃ mm, mm < D.k ∧ D.member mm = n ∧ us.length = D.lps.length ∧
      ds.length = D.nP ∧ nI = D.nIdx mm := by
  obtain ⟨cv, caps, hfc⟩ := nestContainer_findS hC
  rw [hcov.find] at hfc
  obtain ⟨D, hD, mm, hmm, rfl⟩ := hcov.cover n cv caps hfc hnm hquot
  exact ⟨D, hD, mm, hmm, rfl, contHeadAt hD hmm hcov hC hnI hdl⟩

/-- The `frame` rule's premises, inverted. -/
theorem posD_frame_invS {prog : List NestHole} {us : List Level} {ds : List Expr}
    {grp : List (Name × Expr)} {ts : List PosTree}
    (h : PosD (pureOps .verified) env ctx (.frame prog us ds grp) ts) :
    grp ≠ [] ∧ (ctx.names.contains (grp.headD default).1 = false ∧
      (grp.headD default).1 ≠ ConLeche.quotName) ∧
    (∀ p ∈ grp, ∃ nI, ConLeche.nestInstType (m := CheckM) ctx (pureOps .verified) env
      (ctx.hiAt prog.length) ⟨p.1, us, ds⟩ = .ok (nI, p.2)) ∧
    ∀ p ∈ grp.tail, (ConLeche.nestBlockOf ctx (grp.headD default).1).contains p.1 = true := by
  cases h with
  | frame hne hhd _ _ hinst hblk _ _ _ _ => exact ⟨hne, hhd, hinst, hblk⟩

/-- **A cached key's block** (the old `frame_keyBlock`): the frame's head is a member of a
recorded block, and so is the key's container, a group-mate (the frame's group is the head's
block, `nestFrameMates`). -/
theorem frame_keyBlockS (hcov : ContCoverS m ctx) {prog : List NestHole} {us : List Level}
    {ds : List Expr} {grp : List (Name × Expr)} {ts : List PosTree} {n : Name}
    (hmem : n ∈ grp.map (·.1))
    (hfrD : PosD (pureOps .verified) env ctx (.frame prog us ds grp) ts) :
    ∃ D ∈ m.lfpBlocks, ∃ mm, mm < D.k ∧ D.member mm = n ∧
      ∃ mm₀, mm₀ < D.k ∧ D.member mm₀ = (grp.headD default).1 := by
  obtain ⟨hne, hhd, hinst, hblk⟩ := posD_frame_invS hfrD
  obtain ⟨p₀, ps₀, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [List.headD_cons] at hhd hblk ⊢
  obtain ⟨nI₀, hnI₀⟩ := hinst p₀ List.mem_cons_self
  obtain ⟨cv₀, caps₀, -, hf₀c, -⟩ := ConLeche.nestInstType_inv hnI₀
  have hf₀ : env.find? p₀.1 = some (.indInfo cv₀ caps₀) := by rw [← hcov.find]; exact hf₀c
  obtain ⟨D, hD, mm₀, hmm₀, hn₀⟩ := hcov.cover p₀.1 cv₀ caps₀ hf₀ hhd.1 hhd.2
  refine ⟨D, hD, ?_⟩
  simp only [List.map_cons, List.mem_cons] at hmem
  rcases hmem with h | hmem
  · exact ⟨mm₀, hmm₀, hn₀.trans h.symm, mm₀, hmm₀, hn₀⟩
  · obtain ⟨p, hp, hpk⟩ := List.mem_map.mp hmem
    have hin' := hblk p (by simpa using hp)
    have hblkOf : ConLeche.nestBlockOf ctx p₀.1 = D.names := by
      unfold ConLeche.nestBlockOf
      rw [hf₀c]
      exact (hcov.block D hD).all mm₀ hmm₀ cv₀ caps₀ (by rw [hn₀]; exact hf₀)
    rw [hblkOf, List.contains_iff_mem] at hin'
    obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem hin'
    have hkN : D.names.length = D.k := (m.lfp_ok D hD).2.2.2.1.1
    refine ⟨i, by rw [hkN] at hi; exact hi, ?_, mm₀, hmm₀, hn₀⟩
    unfold LfpDatumS.member
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hpi, hpk]

/-- The key's arguments' facts, off a framed graded instance. -/
theorem keyArgs_of_frame {f : Expr} {args : List Expr} {dep hi : Nat}
    (hfr : Frame dep (Expr.mkAppN f args)) {ds : List Expr} (hsub : ∀ x ∈ ds, x ∈ args)
    (hds : ∀ x ∈ ds, x.bvarB = 0 ∧ x.fvarB ≤ hi) : KeyArgsOkS ds hi := by
  have hwsargs := (wScoped_mkAppNS _ hfr.1).2
  intro x hx
  refine ⟨ConLeche.Expr.bvarB_le (Nat.le_of_eq (hds x hx).1),
    ConLeche.WScoped.of_fvarsBelow (hwsargs x (hsub x hx)) (ConLeche.Expr.fvarB_le (hds x hx).2),
    fun l hl => hfr.2.2 l (leaves_mkAppN_argS (hsub x hx) hl)⟩

/-- The key's arguments are placed and graded where the instance is. -/
theorem keyArgs_graded {f : Expr} {args : List Expr} {P : (Nat → V) → Prop}
    (hP : FrameDomS m.M φ P (Expr.mkAppN f args)) {ds : List Expr} (hsub : ∀ x ∈ ds, x ∈ args) :
    ∀ σ, P σ → ∀ x ∈ ds, FvarsOk m.M φ σ x ∧ WellDenoted m.M φ σ ρ₀ x := by
  intro σ hσ x hx
  refine ⟨(hP σ hσ).1.of_subset fun l hl => leaves_mkAppN_argS (hsub x hx) hl, ?_⟩
  have := (hP σ hσ).2.1
  rw [WD_mkAppN_iff] at this
  exact this.2.1 x (hsub x hx)

/-- **A container instance whose frame is derived here** (the old `contNew_accD`): the frame's
conclusion at the walk's own relation (no depth to drop) and the leaf. -/
theorem contNewS {prog : List NestHole} {dep : Nat} {wt : Expr} {n : Name} {us : List Level}
    {L : List (ConstantVal × Nat)} {nPc nI : Nat} {cty : Expr} {grp : List (Name × Expr)}
    (hfn : wt.getAppFn = .const n us) (hnm : ctx.names.contains n = false)
    (hC : ConLeche.nestContainer ctx n = some (nPc, L)) (hlen : wt.getAppArgs.length = nPc + nI)
    (hquot : n ≠ ConLeche.quotName)
    (hidx : ∀ x ∈ wt.getAppArgs.drop nPc,
      x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false)
    (hds : ∀ x ∈ wt.getAppArgs.take nPc, x.bvarB = 0 ∧ x.fvarB ≤ ctx.hiAt prog.length)
    (hnI : ConLeche.nestInstType (m := CheckM) ctx (pureOps .verified) env (ctx.hiAt prog.length)
      ⟨n, us, wt.getAppArgs.take nPc⟩ = .ok (nI, cty))
    (hhead : grp.head? = some (n, cty))
    (ihf : FrameJS m φ w ctx prog us (wt.getAppArgs.take nPc) grp) (hok : ContOkS m φ w ctx)
    (hfr : Frame dep wt) {P : (Nat → V) → Prop} {R : FrameRelS V} (hP : FrameDomS m.M φ P wt)
    (hR : HoleRelAS w ctx prog P R) :
    AccConclS w ctx prog wt R (evalF m.M φ wt) := by
  have hspine := Expr.mkAppN_getApp wt
  rw [hfn] at hspine
  generalize hargs : wt.getAppArgs = args at hspine hlen hidx hds hnI ihf
  subst hspine
  have hdl : (args.take nPc).length = nPc := by rw [List.length_take]; omega
  obtain ⟨D, hD, mm, hmm, rfl, hul, hlenP, hnIe⟩ := contHead hok.1 hnm hC hquot hnI hdl
  have hsplit := List.take_append_drop nPc args
  rw [← hsplit] at hfr hP ⊢
  have hsubT : ∀ x ∈ args.take nPc, x ∈ args.take nPc ++ args.drop nPc :=
    fun x hx => List.mem_append_left _ hx
  have hhd : D.member mm = (grp.headD default).1 := by
    cases grp with
    | nil => simp at hhead
    | cons p ps =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      rw [List.headD_cons, hhead]
  obtain ⟨hwD, hacc⟩ := ihf hok D hD mm hmm hhd hul hlenP (keyArgs_of_frame hfr hsubT hds) hR
    (keyArgs_graded hP hsubT)
  have hgrp : InGrpS D grp mm := by
    refine ⟨hmm, ?_⟩
    cases grp with
    | nil => simp at hhead
    | cons p ps =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      exact List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩
  exact accConclS_of_frameAccOutS m hD hmm ((hok.1.block D hD).lpsNodup mm hmm) hul hlenP
    (by rw [List.length_drop]; omega) hR hP
    (fun x hx => constOnF_of_nestOcc hR.agree (hidx x hx))
    (fun σ σ' hr is hfi => hwD σ σ' hr mm hgrp is hfi)
    (hacc.mono fun c hc => hc ▸ hgrp)

/-! ### A cache hit: the truncation of the frame holes -/

/-- **The frame below the level `h`**, `∅` from `h` on. -/
@[expose] noncomputable def truncS (h : Nat) (σ : Nat → V) : Nat → V :=
  fun l => if l < h then σ l else empty

theorem truncS_lt {h : Nat} {σ : Nat → V} {l : Nat} (hl : l < h) : truncS h σ l = σ l := by
  unfold truncS; rw [ite_eq_left hl]

/-- **The truncated relation at the empty frame stack**: the frames' holes past the members' go,
so a hole relation of any frame stack is one of the empty stack once truncated (the old
`HoleRelA.extendEmpty`/`dropBase` pair). -/
theorem HoleRelAS.trunc {prog : List NestHole} {P : (Nat → V) → Prop} {R : FrameRelS V}
    (hR : HoleRelAS w ctx prog P R) :
    HoleRelAS w ctx [] (fun σ => ∃ σ', P σ' ∧ σ = truncS (ctx.hiAt 0) σ')
      (fun σ τ => ∃ σ' τ', R σ' τ' ∧ σ = truncS (ctx.hiAt 0) σ' ∧ τ = truncS (ctx.hiAt 0) τ') where
  dom := by
    rintro _ _ ⟨σ', τ', hr, rfl, rfl⟩
    exact ⟨⟨σ', (hR.dom σ' τ' hr).1, rfl⟩, ⟨τ', (hR.dom σ' τ' hr).2, rfl⟩⟩
  agree := by
    rintro _ _ ⟨σ', τ', hr, rfl, rfl⟩ l hl
    unfold truncS
    by_cases hlt : l < ctx.hiAt 0
    · rw [ite_eq_left hlt, ite_eq_left hlt]
      exact hR.agree σ' τ' hr l fun ⟨h1, _⟩ => hl ⟨h1, hlt⟩
    · rw [ite_eq_right hlt, ite_eq_right hlt]
  symm := by
    rintro _ _ ⟨σ', τ', hr, rfl, rfl⟩
    exact ⟨τ', σ', hR.symm σ' τ' hr, rfl, rfl⟩
  ptFree hw := by
    rintro _ _ ⟨σ', τ', hr, rfl, rfl⟩ i vs hq
    have hq' : HoleQS ctx prog i vs.length := by
      rcases hq with h | ⟨j, hk, hj, -⟩
      · exact Or.inl h
      · simp at hj
    have hlt : i < ctx.hiAt 0 := (holeQS_lt hq).2
    rw [truncS_lt hlt]
    exact hR.ptFree hw σ' τ' hr i vs hq'
  lrefl := by
    rintro _ _ ⟨σ', τ', hr, rfl, -⟩
    exact ⟨σ', σ', hR.lrefl σ' τ' hr, rfl, rfl⟩

/-- **A container instance whose frame is a cache hit** (the old `keyAcc_of_frameD` +
`contHit_acc`): the frame's conclusion at the empty frame stack, along the walk's relation
truncated below the frames (the key's parameters lie below them), carried back by the
truncation (`FrameAccOutS.comap`), and the leaf. -/
theorem contHitS {prog : List NestHole} {dep : Nat} {wt : Expr} {n : Name} {us : List Level}
    {L : List (ConstantVal × Nat)} {nPc nI : Nat} {cty : Expr} {grp : List (Name × Expr)}
    (hfn : wt.getAppFn = .const n us) (hnm : ctx.names.contains n = false)
    (hC : ConLeche.nestContainer ctx n = some (nPc, L)) (hlen : wt.getAppArgs.length = nPc + nI)
    (hquot : n ≠ ConLeche.quotName)
    (hidx : ∀ x ∈ wt.getAppArgs.drop nPc,
      x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false)
    (hds : ∀ x ∈ wt.getAppArgs.take nPc, x.bvarB = 0 ∧ x.fvarB ≤ ctx.hiAt 0)
    (hnI : ConLeche.nestInstType (m := CheckM) ctx (pureOps .verified) env (ctx.hiAt prog.length)
      ⟨n, us, wt.getAppArgs.take nPc⟩ = .ok (nI, cty))
    (hmem : n ∈ grp.map (·.1)) {ts : List PosTree}
    (hfrD : PosD (pureOps .verified) env ctx (.frame [] us (wt.getAppArgs.take nPc) grp) ts)
    (ihf : FrameJS m φ w ctx [] us (wt.getAppArgs.take nPc) grp) (hok : ContOkS m φ w ctx)
    (hfr : Frame dep wt) {P : (Nat → V) → Prop} {R : FrameRelS V} (hP : FrameDomS m.M φ P wt)
    (hR : HoleRelAS w ctx prog P R) :
    AccConclS w ctx prog wt R (evalF m.M φ wt) := by
  have hspine := Expr.mkAppN_getApp wt
  rw [hfn] at hspine
  generalize hargs : wt.getAppArgs = args at hspine hlen hidx hds hnI ihf hfrD
  subst hspine
  have hdl : (args.take nPc).length = nPc := by rw [List.length_take]; omega
  obtain ⟨D, hD, mm, hmm, rfl, mm₀, hmm₀, hhd0⟩ := frame_keyBlockS hok.1 hmem hfrD
  obtain ⟨hul, hlenP, hnIe⟩ := contHeadAt hD hmm hok.1 hC hnI hdl
  have hsplit := List.take_append_drop nPc args
  rw [← hsplit] at hfr hP ⊢
  have hsubT : ∀ x ∈ args.take nPc, x ∈ args.take nPc ++ args.drop nPc :=
    fun x hx => List.mem_append_left _ hx
  have hkey : KeyArgsOkS (args.take nPc) (ctx.hiAt 0) := keyArgs_of_frame hfr hsubT hds
  have hkey0 : KeyArgsOkS (args.take nPc) (ctx.hiAt ([] : List NestHole).length) := hkey
  -- the truncated relation, and the key's values at the truncation
  have hR0 := hR.trunc
  have hkp : ∀ σ : Nat → V, keyValsS m.M φ (args.take nPc) (truncS (ctx.hiAt 0) σ) =
      keyValsS m.M φ (args.take nPc) σ := fun σ =>
    List.map_congr_left fun x hx =>
      eval_congr_σ (fun l hl => truncS_lt hl) ρ₀ (hkey x hx).2.1.fvarsBelow
  have hgr0 : ∀ σ, (∃ σ', P σ' ∧ σ = truncS (ctx.hiAt 0) σ') → ∀ x ∈ args.take nPc,
      FvarsOk m.M φ σ x ∧ WellDenoted m.M φ σ ρ₀ x := by
    rintro _ ⟨σ', hσ', rfl⟩ x hx
    obtain ⟨h1, h2⟩ := keyArgs_graded hP hsubT σ' hσ' x hx
    have hag : ∀ l, l < ctx.hiAt 0 → σ' l = truncS (ctx.hiAt 0) σ' l :=
      fun l hl => (truncS_lt hl).symm
    exact ⟨FvarsOk.congr_σS hag (hkey x hx).2.1 h1,
      (WD_congr_σ hag ρ₀ (hkey x hx).2.1.fvarsBelow).mp h2⟩
  obtain ⟨hwD, hacc⟩ := ihf hok D hD mm₀ hmm₀ hhd0 hul hlenP hkey0 hR0 hgr0
  have hgrp : InGrpS D grp mm := ⟨hmm, hmem⟩
  -- the conclusion carried back along the truncation
  have hacc' := (FrameAccOutS.mono hacc (G' := fun c => c = mm) fun c hc => hc ▸ hgrp).comap
    (R := fitRelS D (keyLvS D φ us) (keyValsS m.M φ (args.take nPc)) R)
    (Q' := HoleQS ctx prog) (truncS (ctx.hiAt 0))
    (fun σ σ' hr => ⟨⟨σ, σ', hr.1, rfl, rfl⟩, by unfold KeyFitS; rw [hkp]; exact hr.2.1,
      by unfold KeyFitS; rw [hkp]; exact hr.2.2⟩)
    hkp (fun σ l hl => truncS_lt (by simp only [NestCtx.hiAt] at *; omega))
    (fun i n hq => by
      rcases hq with h | ⟨j, hk, hj, -⟩
      · exact Or.inl h
      · simp at hj)
    (fun σ o hQ => by
      have hlt : o.1 < ctx.hiAt 0 := (holeQS_lt hQ).2
      unfold HoldsF; rw [truncS_lt hlt])
  refine accConclS_of_frameAccOutS m hD hmm ((hok.1.block D hD).lpsNodup mm hmm) hul hlenP
    (by rw [List.length_drop]; omega) hR hP
    (fun x hx => constOnF_of_nestOcc hR.agree (hidx x hx))
    (fun σ σ' hr is hfi => hwD _ _ ⟨⟨σ, σ', hr.1, rfl, rfl⟩, by unfold KeyFitS; rw [hkp]; exact hr.2.1,
      by unfold KeyFitS; rw [hkp]; exact hr.2.2⟩ mm hgrp is (by rw [hkp]; exact hfi)) hacc'

end Container

/-! ## The frame rule, reduced -/

section FrameStep

variable {env : Env} (m : EnvModelS V env) (φ : Name → Nat) (w : Nat) (ctx : NestCtx)

/-- **What remains of the frame rule** (the reading half of the old `frameIterAcc`): at each
frame, from its walked constructors, at every recorded block holding its head and every hole
relation of the walk's context, the block at the level at the fitting pairs (N3, the old
`grp_sort`), the group's index sets agreeing along the relation (the container's index
telescope reads no hole, N2, the old `grp_idx_eq`), and every group constructor accessible
(`FrameCtorAccS`, the old `frameCtor_acc` over `walkTele_acc` and the crest's reading
`crest_read`). -/
@[expose] def FrameReadS : Prop :=
  ∀ {prog : List NestHole} {us : List Level} {ds : List Expr} {grp : List (Name × Expr)}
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
    CtorsJS m φ w ctx ((ConLeche.grpNews us ds (ctx.hiAt prog.length) grp).reverse ++ prog)
      (ctx.hiAt prog.length + grp.length) us ds (grp.map (·.1))
      (ConLeche.grpHoles (ctx.hiAt prog.length) grp) ctors →
    ContOkS m φ w ctx →
    ∀ D ∈ m.lfpBlocks, ∀ mm, mm < D.k → D.member mm = (grp.headD default).1 →
    us.length = D.lps.length → ds.length = D.nP → KeyArgsOkS ds (ctx.hiAt prog.length) →
    ∀ {P₀ : (Nat → V) → Prop} {R₀ : FrameRelS V}, HoleRelAS w ctx prog P₀ R₀ →
    (∀ σ, P₀ σ → ∀ x ∈ ds, FvarsOk m.M φ σ x ∧ WellDenoted m.M φ σ ρ₀ x) →
      (∀ σ σ', fitRelS D (keyLvS D φ us) (keyValsS m.M φ ds) R₀ σ σ' → ∀ c, InGrpS D grp c →
        ∀ is, FitsS (D.ids c (keyLvS D φ us) (keyValsS m.M φ ds σ)) is →
          D.w (keyLvS D φ us) = w) ∧
      (∀ σ σ', fitRelS D (keyLvS D φ us) (keyValsS m.M φ ds) R₀ σ σ' → ∀ c, InGrpS D grp c →
        D.idx (keyLvS D φ us) (keyValsS m.M φ ds σ) c =
          D.idx (keyLvS D φ us) (keyValsS m.M φ ds σ') c) ∧
      ∀ g j, InGrpS D grp g → j < D.nctors g →
        FrameCtorAccS D (keyLvS D φ us) (keyValsS m.M φ ds) w (HoleQS ctx prog) ctx.nP
          (fitRelS D (keyLvS D φ us) (keyValsS m.M φ ds) R₀) (InGrpS D grp) g j

variable {m φ w ctx}

/-- **The frame rule from its reading half** (the accessibility half of the old
`frameIterAcc`): `frameAccOutS_of` at the relation's fitting pairs. -/
theorem frameStepS_of (h : FrameReadS m φ w ctx) : FrameStepS m φ w ctx := by
  intro prog us ds grp ctors ts hne hhd hhdC hnd hinst hblk hgrp hctors hkty hwalk ih hok D hD mm
    hmm hhead hul hlenP hkey P₀ R₀ hR₀ hgr
  obtain ⟨hwD, hIs, hper⟩ := h hne hhd hhdC hnd hinst hblk hgrp hctors hkty hwalk ih hok D hD mm
    hmm hhead hul hlenP hkey hR₀ hgr
  have hC := (m.lfp_ok D hD).1
  exact ⟨hwD, frameAccOutS_of hC (fun c hc => Nat.lt_of_lt_of_le hc.1 hC.kN)
    (fun σ σ' hr => hr.2.1) (fun σ σ' ⟨hr, h1, h2⟩ => ⟨hR₀.symm σ σ' hr, h2, h1⟩)
    (fun σ σ' hr c hc => hIs σ σ' hr c hc) hper⟩

end FrameStep

/-! ## The kit -/

/-- **The concrete container kit** of a walk over a model's recorded blocks (see the module
docstring), given its frame rule. -/
def ContAccKitS.nested {env : Env} (m : EnvModelS V env) (φ : Name → Nat) (w : Nat)
    (ctx : NestCtx) (hframe : FrameStepS m φ w ctx) : ContAccKitS m.M φ w ctx env where
  ok := ContOkS m φ w ctx
  frameJ := FrameJS m φ w ctx
  ctorsJ := CtorsJS m φ w ctx
  seedJ _ := True
  contNew := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ hfn hnm hC hlen hquot hidx hds _ hnI hhead _ _ ihf hok _ hfr _ _
      hP hR
    exact contNewS hfn hnm hC hlen hquot hidx hds hnI hhead ihf hok hfr hP hR
  contHit := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ hfn hnm hC hlen hquot hidx hds _ hnI hmem hfrD ihf hok _ hfr _ _
      hP hR
    exact contHitS hfn hnm hC hlen hquot hidx hds hnI hmem hfrD ihf hok hfr hP hR
  frame := fun hne hhd hhdC hnd hinst hblk hgrp hctors hkty hwalk ih =>
    hframe hne hhd hhdC hnd hinst hblk hgrp hctors hkty hwalk ih
  ctorsNil := ctorsNilS
  ctorsCons := fun hnd hcrest hty hsort htele hu4 hres hidx _ ihtele ihrest =>
    ctorsConsS hnd hcrest hty hsort htele hu4 hres hidx ihtele ihrest
  seed := fun _ _ _ _ _ _ _ _ _ => trivial

/-- The nested kit's container premise is coverage and the walk context's sort at the level. -/
theorem ContAccKitS.nested_ok {env : Env} (m : EnvModelS V env) (φ : Name → Nat) (w : Nat)
    (ctx : NestCtx) (hframe : FrameStepS m φ w ctx) :
    (ContAccKitS.nested m φ w ctx hframe).ok = ContOkS m φ w ctx := by rfl

/-- The nested kit's constructor-list judgment is `CtorsJS`. -/
theorem ContAccKitS.nested_ctorsJ {env : Env} (m : EnvModelS V env) (φ : Name → Nat) (w : Nat)
    (ctx : NestCtx) (hframe : FrameStepS m φ w ctx) :
    (ContAccKitS.nested m φ w ctx hframe).ctorsJ = CtorsJS m φ w ctx := by rfl

/-- **A nested member constructor's fields as a `TeleAccF`** (`memberCtorD_teleAccF` at the
nested kit, the counterpart of the flat kit's use): the container premise is coverage and the
walk context's sort at the level, read only when some field's kind is not flat. -/
theorem memberCtorD_teleAccF_nested {env : Env} (m : EnvModelS V env) {φ : Name → Nat}
    {w : Nat} {ctx : NestCtx} (hread : FrameReadS m φ w ctx) (hred : RedSoundS m.M φ env)
    {nF : Nat} {crest cur : Expr} {ks : List NestFieldKind} {nds : List Expr} {ts : List PosTree}
    (htele : PosD (pureOps .verified) env ctx (.tele [] (ctx.hiAt 0) nF 0 crest ks nds cur) ts)
    (hhead : ConLeche.nestResHead cur = true)
    (hok : cur.getAppArgs.all (fun a => !a.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true)
    (hcov : (∃ k ∈ ks, k.flat = false) → ContOkS m φ w ctx) (hfr : Frame (ctx.hiAt 0) crest)
    {P : (Nat → V) → Prop} {R : FrameRelS V} (hP : FrameDomS m.M φ P crest)
    (hR : HoleRelAS w ctx [] P R)
    (hsm : ∀ mi, mi < nF → ∀ σ σ₀, underTeleF (fun l => evalF m.M φ (openDomE crest (ctx.hiAt 0) l))
      (ctx.hiAt 0) 0 mi R σ σ₀ → SmallAtS w (evalF m.M φ (openDomE crest (ctx.hiAt 0) mi) σ)) :
    ∃ Af : Nat → (Nat → V) → V,
      TeleAccF w Af (HoleQS ctx []) (fun l => evalF m.M φ (openDomE crest (ctx.hiAt 0) l))
        (ctx.hiAt 0) 0 nF R ∧
      (∀ (i : Nat) (nd : Expr), i < nF → nds[i]? = some nd →
        InvOnF (MentPS ctx.nP (ctx.hiAt 0) nd) (Af i)) ∧
      ResultIdxConstS m.M φ (underTeleF (fun l => evalF m.M φ (openDomE crest (ctx.hiAt 0) l))
        (ctx.hiAt 0) 0 nF R) (openRestE crest (ctx.hiAt 0) nF) :=
  memberCtorD_teleAccF (ContAccKitS.nested m φ w ctx (frameStepS_of hread)) hred htele hhead hok
    hcov hfr hP hR hsm

end ConLeche.Model
