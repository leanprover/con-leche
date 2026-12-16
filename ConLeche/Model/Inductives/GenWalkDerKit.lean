module

public import ConLeche.Model.Inductives.GenWalkProg
public import ConLeche.Model.Inductives.ContFrameRead
public import ConLeche.Model.Inductives.TargetCallTie
public import ConLeche.Model.Inductives.TargetNodeRb
import ConLeche.Model.Inductives.GenWalkOutRun
import ConLeche.Verify.Inductives.HoleImg
import ConLeche.Verify.Inductives.PosNodes
import ConLeche.Verify.Shift
import ConLeche.Semantics.EvalGen

public section

/-!
# A derived node's walk, the kit (task NOTERM, Gen bulk X6)

The pieces the derived nodes' walked-field reading (`GenWalkDerRun.lean`) shares:

* `posD_ctors_typed` — a frame's constructors, each derived and typed (the `ctors` rule, model
  free);
* `entryDs_readback`, `readback_erasedEq_substFvars` — a derived node's recorded parameters are
  its key read back; below a stack's holes the call's one substitution is the read-back, up to
  annotations;
* `openFits_evalTele` — a fit of a value telescope opens the telescope, field by field;
* `FrameAt.crestOpen` — a walked crest of a recorded container frame, at the frame's frame of
  one enclosing valuation and a tuple: framed, its frames' domains placed and graded, the datum's
  fields opening it, each field set the crest's opened domain.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq teleNth)
open ConLeche (Env Expr Name Level ConstantVal ConstantInfo CheckM NestCtx NestHole NestFieldKind
  PosD PosTree PosNodeOk pureOps ρ₀ closeTelescope)

universe w

variable {V : Type w} [SetTheory V]

/-! ## Syntax -/

/-- **A frame's constructors, each derived and TYPED** (with the
constructor's inference at the frame's depth). -/
theorem posD_ctors_typed {ops : ConLeche.CheckerOps CheckM} {env : Env} {ctx : NestCtx} :
    ∀ {J : ConLeche.PosJ} {ts : List PosTree}, PosD ops env ctx J ts → match J with
    | .ctors prog hi us ds names holes cs => ∀ x ∈ cs, ∃ crest ks nds cur ts' ty u,
        ConLeche.nestCrest names us ds holes (x.1.type.instantiateLevelParams x.1.levelParams us)
          = some crest ∧ ops.inferType env hi crest = .ok ty ∧
        ops.ensureSort env hi ty = .ok u ∧
        PosD ops env ctx (.tele prog hi x.2 0 crest ks nds cur) ts' ∧ ∀ t ∈ ts', t ∈ ts
    | .frame prog us ds grp => ∃ ctors, ConLeche.groupCtors ctx ds.length (grp.map (·.1))
          = some ctors ∧
        ∀ x ∈ ctors, ∃ crest ks nds cur ts' ty u,
          ConLeche.nestCrest (grp.map (·.1)) us ds (ConLeche.grpHoles (ctx.hiAt prog.length) grp)
            (x.1.type.instantiateLevelParams x.1.levelParams us) = some crest ∧
          ops.inferType env (ctx.hiAt prog.length + grp.length) crest = .ok ty ∧
          ops.ensureSort env (ctx.hiAt prog.length + grp.length) ty = .ok u ∧
          PosD ops env ctx (.tele ((ConLeche.grpNews us ds (ctx.hiAt prog.length) grp).reverse ++ prog)
            (ctx.hiAt prog.length + grp.length) x.2 0 crest ks nds cur) ts' ∧ ∀ t ∈ ts', t ∈ ts
    | _ => True := by
  intro J ts h
  induction h with
  | frame _ _ _ _ _ _ _ hctors _ _ ih => exact ⟨_, hctors, ih⟩
  | ctorsNil => intro x hx; exact nomatch hx
  | @ctorsCons prog hi us ds names holes cv nF cs crest ty sv ks nds cur ts ts' _ hcrest hty hsort
      htele _ _ _ _ _ ihrest =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨crest, ks, nds, cur, ts, ty, sv, hcrest, hty, hsort, htele,
        fun t ht => List.mem_append_left _ ht⟩
    · obtain ⟨c', k', n', cu', ts'', ty', u', h1, h2, h3, h4, h5⟩ := ihrest x hx
      exact ⟨c', k', n', cu', ts'', ty', u', h1, h2, h3, h4,
        fun t ht => List.mem_append_right _ (h5 t ht)⟩
  | _ => trivial

theorem replaceFVars_congr_belowD {f g : Nat → Option Expr} {d : Nat}
    (hfg : ∀ v, v < d → f v = g v) :
    ∀ (X : Expr), X.fvarsBelow d → X.replaceFVars f = X.replaceFVars g := by
  intro X
  induction X with
  | bvar i => intro _; rfl
  | fvar i ty _ =>
    intro h
    simp only [Expr.fvarsBelow] at h
    simp only [Expr.replaceFVars, hfg i h]
  | sort u => intro _; rfl
  | const n us => intro _; rfl
  | lit l => intro _; rfl
  | app f a ihf iha => intro h; simp only [Expr.replaceFVars, ihf h.1, iha h.2]
  | lam t body iht ihb => intro h; simp only [Expr.replaceFVars, iht h.1, ihb h.2]
  | forallE t body iht ihb => intro h; simp only [Expr.replaceFVars, iht h.1, ihb h.2]
  | letE t v body iht ihv ihb =>
    intro h; simp only [Expr.replaceFVars, iht h.1, ihv h.2.1, ihb h.2.2]
  | proj n i e ih => intro h; simp only [Expr.replaceFVars, ih h]

/-- **A derived node's recorded parameters are its key's read back**: the
kernel reads the key back under the constructor's frames (its group's
holes on top of its own frame stack), which is the key's read-back at
its occurrence. -/
theorem entryDs_readback {ops : ConLeche.CheckerOps ConLeche.CheckM} {env : Env} {ctx : NestCtx}
    {u : PosTree} (hok : PosNodeOk ops env ctx u) (X : List NestHole) :
    u.key.ds.map (·.replaceFVars (ConLeche.nestHoleImg ctx (X ++ u.anc)))
      = u.key.ds.map (nodeRb ctx u.occ) := by
  obtain ⟨-, -, -, -, hws, hanc⟩ := hok
  refine List.map_congr_left fun x hx => ?_
  rcases hanc with ⟨hao, -⟩ | ⟨han, hds⟩
  · have hb : x.fvarsBelow (ctx.hiAt u.anc.length) := by
      rw [hao]; exact Expr.WScoped.fvarsBelow (hws x hx).1
    rw [replaceFVars_congr_belowD (fun v hv => nestHoleImg_append X u.anc hv) x hb, nodeRb, hao]
  · have hb : x.fvarsBelow (ctx.hiAt 0) := Expr.WScoped.fvarsBelow (hds x hx).2
    have e1 : x.replaceFVars (ConLeche.nestHoleImg ctx (X ++ u.anc))
        = x.replaceFVars (ConLeche.nestHoleImg ctx []) := by
      rw [han, List.append_nil]
      have := replaceFVars_congr_belowD (fun v hv => nestHoleImg_append (ctx := ctx) X [] hv) x hb
      rwa [List.append_nil] at this
    have e2 : x.replaceFVars (ConLeche.nestHoleImg ctx u.occ) = x.replaceFVars (ConLeche.nestHoleImg ctx []) := by
      have := replaceFVars_congr_belowD (fun v hv => nestHoleImg_append (ctx := ctx) u.occ [] hv)
        x hb
      rwa [List.append_nil] at this
    rw [e1, nodeRb, e2]

/-- **The one substitution below the holes is the read-back**, up to the
variables' annotations. -/
theorem readback_erasedEq_substFvars {ctx : NestCtx} {prog : List NestHole} {fvsF : List Expr}
    {b D : Nat} (hb : ctx.hiAt prog.length ≤ b) {x : Expr}
    (hx : x.fvarsBelow (ctx.hiAt prog.length)) :
    Expr.ErasedEq (nodeRb ctx prog x) (Expr.substFvars b D (callSubst ctx prog fvsF) x) := by
  rw [nodeRb, substFvars_congr_below' hb x hx]
  refine Expr.replaceFVars_erasedEq_substFvars (fun v hv ty => ?_) x hx
  by_cases h1 : v < ctx.nP
  · rw [nestHoleImg_none_of_lt h1]
    simp only [callSubst, ite_eq_left h1, Option.getD_none]
    simp [Expr.ErasedEq]
  · obtain ⟨e, he⟩ := ConLeche.nestHoleImg_isSome (Nat.le_of_not_lt h1) prog hv
    simp only [callSubst, ite_eq_right h1, ite_eq_left hv, he, Option.getD_some]
    exact Expr.ErasedEq.rfl _


/-! ## A fit of a value telescope, opened -/

theorem openFits_evalTele {M : Name → List Nat → V} {φ : Name → Nat} :
    ∀ (n : Nat) {e : Expr} {d : Nat} {τ : Nat → V} {fs : List V},
      (e.stripPis n).isSome = true → e.fvarsBelow d →
      FitsS (evalTele M φ τ n ρ₀ e) fs →
      OpenFits M φ e d τ fs ∧ ∀ i, i < n →
        teleNth (evalTele M φ τ n ρ₀ e) i (fs.take i) =
          evalF M φ (openDomE e d i) (setFs τ d (fs.take i))
  | 0, e, d, τ, [], _, _, _ => ⟨by cases e <;> trivial, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | 0, _, _, _, _ :: _, _, _, hf => hf.elim
  | n + 1, .forallE A B, d, τ, [], _, _, hf => hf.elim
  | n + 1, .forallE A B, d, τ, a :: fs, hst, hfb, hf => by
    simp only [Expr.stripPis, Option.isSome_map] at hst
    obtain ⟨ha, hf⟩ := hf
    have hBb : B.fvarsBelow d := hfb.2
    obtain ⟨hT, -⟩ := evalTele_open (M := M) (φ := φ) (σ := τ) (d := d) a (dom := A) n 0 ρ₀ hBb hst
    rw [instE_zero] at hT
    have hst' : ((B.instantiate1 (.fvar d A)).stripPis n).isSome = true :=
      (evalTele_instantiate1 (M := M) (φ := φ) (σ := τ) (a := .fvar d A) rfl n B 0 ρ₀ hst).1
    have hfb' : (B.instantiate1 (.fvar d A)).fvarsBelow (d + 1) :=
      ConLeche.Expr.fvarsBelow_instantiate1 0 hBb
    have hf' : FitsS (evalTele M φ (setF τ d a) n ρ₀ (B.instantiate1 (.fvar d A))) fs := by
      rw [hT]; exact hf
    obtain ⟨hO, hN⟩ := openFits_evalTele n hst' hfb' hf'
    refine ⟨⟨ha, hO⟩, fun i hi => ?_⟩
    cases i with
    | zero => simp [evalTele, teleNth, openDomE, evalF]
    | succ i =>
      simp only [evalTele, List.take_succ_cons, teleNth, openDomE, setFs_cons]
      rw [← hT]
      exact hN i (by omega)
  | n + 1, .bvar _, _, _, _, hst, _, _ | n + 1, .fvar _ _, _, _, _, hst, _, _
  | n + 1, .sort _, _, _, _, hst, _, _ | n + 1, .const _ _, _, _, _, hst, _, _
  | n + 1, .app _ _, _, _, _, hst, _, _ | n + 1, .lam _ _, _, _, _, hst, _, _
  | n + 1, .letE _ _ _, _, _, _, hst, _, _ | n + 1, .lit _, _, _, _, hst, _, _
  | n + 1, .proj _ _ _, _, _, _, hst, _, _ => by simp [Expr.stripPis] at hst


/-! ## A walked crest of a container frame, opened at one frame -/

/-- **A walked crest, opened at the frame's frame of one enclosing valuation `σ₀` and a tuple
`Y`** (`FrameAt.crestRead`, `FrameAt.crestDom` at the one-frame relation): the crest is framed,
a frame set holding the frame's frame has the crest's domains placed and graded, a fit `fs` of the
datum's fields there opens the crest, and each field set is the crest's opened domain at the
frame holding the earlier fields. -/
theorem FrameAt.crestOpen {env : Env} {m : EnvModel V env} {ctx : NestCtx}
    {prog : List NestHole} {us : List Level} {ds : List Expr} {grp : List (Name × Expr)}
    {D : LfpDatum V} (F : FrameAt m ctx prog us ds grp D) (hoff : OffBase env m.M)
    (φ : Name → Nat) {g j : Nat} (hg : g < D.k) (hj : j < D.nctors g) {cv : ConstantVal}
    {nF : Nat} {iT : Name}
    (hfc : env.find? (D.ctorName g j) = some (.ctorInfo cv D.nP nF iT)) {crest ty : Expr}
    {u : Level} (hcl : (cv.type.instantiateLevelParams cv.levelParams us).hasFvar = false)
    (hbcl : (cv.type.instantiateLevelParams cv.levelParams us).looseBVarsBounded 0 = true)
    (hcr : ConLeche.nestCrest (grp.map (·.1)) us ds (ConLeche.grpHoles (ctx.hiAt prog.length) grp)
      (cv.type.instantiateLevelParams cv.levelParams us) = some crest)
    (hty : (pureOps .verified).inferType env (ctx.hiAt prog.length + grp.length) crest = .ok ty)
    (hsort : (pureOps .verified).ensureSort env (ctx.hiAt prog.length + grp.length) ty = .ok u)
    {σ₀ Y : Nat → V} (hgr : ∀ x ∈ ds, FvarsOk m.M φ σ₀ x ∧ WellDenoted m.M φ σ₀ ρ₀ x)
    (hfit : FitsS (D.params (keyLv D φ us)) (keyVals m.M φ ds σ₀))
    (hY : InTupleSpace (D.w (keyLv D φ us)) D.N
      (D.idx (keyLv D φ us) (keyVals m.M φ ds σ₀)) Y)
    {fs : List V} (hfs : FitsS (D.fields (keyLv D φ us) g j (keyVals m.M φ ds σ₀)
      (D.holes (keyLv D φ us) (keyVals m.M φ ds σ₀) Y)) fs) :
    nF = D.nF g j ∧ Frame (ctx.hiAt prog.length + grp.length) crest ∧
    ∃ P : (Nat → V) → Prop, P (frFrame m φ us ds grp D (ctx.hiAt prog.length) σ₀ Y) ∧
      FrameDom m.M φ P crest ∧
      OpenFits m.M φ crest (ctx.hiAt prog.length + grp.length)
        (frFrame m φ us ds grp D (ctx.hiAt prog.length) σ₀ Y) fs ∧
      ∀ i, i < D.nF g j →
        teleNth (D.fields (keyLv D φ us) g j (keyVals m.M φ ds σ₀)
          (D.holes (keyLv D φ us) (keyVals m.M φ ds σ₀) Y)) i (fs.take i) =
        evalF m.M φ (openDomE crest (ctx.hiAt prog.length + grp.length) i)
          (setFs (frFrame m φ us ds grp D (ctx.hiAt prog.length) σ₀ Y)
            (ctx.hiAt prog.length + grp.length) (fs.take i)) := by
  obtain ⟨hnF, hst, -, hTE⟩ := F.crestRead φ hg hj hfc hcr
  have hT := hTE σ₀ Y hfit hY
  let σ₁ : Nat → V := patch (ctx.hiAt prog.length)
    (fun i : Fin (ctx.hiAt prog.length) => σ₀ i.val) (fun _ => empty)
  have hσ₁ : ∀ l, l < ctx.hiAt prog.length → σ₁ l = σ₀ l := fun l hl => by
    simp [σ₁, patch, hl]
  have hk₁ : keyVals m.M φ ds σ₁ = keyVals m.M φ ds σ₀ := by
    unfold keyVals
    refine List.map_congr_left fun x hx => ?_
    exact eval_congr_σ hσ₁ ρ₀ (F.key x hx).2.1.fvarsBelow
  have hgr₁ : ∀ x ∈ ds, FvarsOk m.M φ σ₁ x ∧ WellDenoted m.M φ σ₁ ρ₀ x := fun x hx => by
    have hs := (F.key x hx).2.1
    exact ⟨FvarsOk.congr_σ (fun l hl => (hσ₁ l hl).symm) hs (hgr x hx).1,
      (WD_congr_σ (fun l hl => (hσ₁ l hl).symm) ρ₀ hs.fvarsBelow).mp (hgr x hx).2⟩
  have hfit₁ : FitsS (D.params (keyLv D φ us)) (keyVals m.M φ ds σ₁) := by
    rw [hk₁]; exact hfit
  have hY₁ : InTupleSpace (D.w (keyLv D φ us)) D.N
      (D.idx (keyLv D φ us) (keyVals m.M φ ds σ₁)) Y := by
    rw [hk₁]; exact hY
  let R₀ : FrameRel V := fun a b => a = σ₁ ∧ b = σ₁
  have hR₀ : HoleRelA 0 ctx prog (fun σ => σ = σ₁) R₀ :=
    { dom := fun _ _ h => ⟨h.1, h.2⟩
      agree := fun _ _ h _ _ => by rw [h.1, h.2]
      rrefl := fun _ _ h => ⟨h.2, h.2⟩
      ptFree := fun h => absurd rfl h
      lrefl := fun _ _ h => ⟨h.1, h.1⟩
      ptHit := fun _ _ h i vs _ hnp => by
        rw [h.1] at hnp; rw [h.2, appList_eq_pt_of_not_noPtPrefix hnp]; exact Subset.refl _
      defRel := ⟨ctx.hiAt prog.length, FrameRel.Def.eq_const _ σ₁, fun _ _ h j hj => by
        rw [h.1]; simp [σ₁, patch, Nat.not_lt_of_ge hj]⟩ }
  obtain ⟨hfr, hdom⟩ := F.crestDom hoff hR₀ (fun σ hσ => hσ ▸ hgr₁) hcl hbcl hcr hty hsort
  subst hnF
  have hfit' := (TeleEq.fitsS_iff hT).mp hfs
  obtain ⟨hO, hN⟩ := openFits_evalTele _ hst hfr.1.fvarsBelow hfit'
  have hfrEq : frFrame m φ us ds grp D (ctx.hiAt prog.length) σ₁ Y =
      frFrame m φ us ds grp D (ctx.hiAt prog.length) σ₀ Y := by
    funext l
    unfold frFrame
    by_cases hl : l < ctx.hiAt prog.length
    · rw [frameExt_lt hl, frameExt_lt hl, hσ₁ l hl]
    · rw [frameExt_ge (Nat.le_of_not_lt hl), frameExt_ge (Nat.le_of_not_lt hl), hk₁]
  refine ⟨rfl, hfr, _, ⟨σ₁, σ₁, _, ⟨⟨rfl, rfl⟩, hfit₁, hfit₁⟩, ⟨Y, hY₁, rfl⟩, hfrEq.symm⟩, hdom, hO,
    fun i hi => ?_⟩
  rw [teleNth_teleEq hT i hfs]
  exact hN i hi

end ConLeche.Model
