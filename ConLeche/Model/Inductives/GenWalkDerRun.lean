module

public import ConLeche.Model.Inductives.GenNodeListOpenRun
public import ConLeche.Model.Inductives.GenWalkDerSyn
import ConLeche.Model.Inductives.GenWalkDerRes
import ConLeche.Model.Inductives.GenWalkDerOwn
import ConLeche.Model.Inductives.GenWalkDomOutRun
import ConLeche.Verify.EnvBound
import ConLeche.Semantics.Inductives.BlockConsFind

public section

/-!
# The derived nodes' walked fields at the run (task NOTERM, Gen bulk X9)
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche.SetTheory (InTupleSpace TupleLe)
open ConLeche.SetTheory.Tower (TeleS FitsS teleNth ptAt mkTower ptAt_mkTower_mem)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal NestFieldKind NestCtx NestHole PosD
  PosTree PosNodeOk pureOps ρ₀ σ₀ BlockShape TargetMajor ClassGen ClassCtor ClassRead GenRecRun
  NestState mkFEnv closeTelescope openPisAtFvars ErasedEqs)

universe w

/-! ## Syntax: a closed telescope's decomposition, up to annotations -/

/-- **A closed telescope over a non-binder leaf decomposes uniquely up to annotations.** -/
theorem closeTelescope_erasedEq_inv :
    ∀ (bs bs' : List Expr) (d : Nat) (w w' : Expr),
      (∀ x ∈ bs, x.looseBVarsBounded 0 = true) → w.looseBVarsBounded 0 = true →
      (∀ x ∈ bs', x.looseBVarsBounded 0 = true) → w'.looseBVarsBounded 0 = true →
      (∀ a b, w ≠ .forallE a b) → (∀ a b, w' ≠ .forallE a b) →
      Expr.ErasedEq (closeTelescope bs d w) (closeTelescope bs' d w') →
      ErasedEqs bs bs' ∧ Expr.ErasedEq w w'
  | [], [], _, _, _, _, _, _, _, _, _, h => ⟨trivial, h⟩
  | [], _ :: _, _, w, _, _, _, _, _, hw, _, h => by
    exfalso
    simp only [closeTelescope] at h
    cases w <;> simp [Expr.ErasedEq] at h
    exact hw _ _ rfl
  | _ :: _, [], _, _, w', _, _, _, _, _, hw', h => by
    exfalso
    simp only [closeTelescope] at h
    cases w' <;> simp [Expr.ErasedEq] at h
    exact hw' _ _ rfl
  | a :: bs, a' :: bs', d, w, w', hb, hw, hb', hw', hnw, hnw', h => by
    simp only [closeTelescope, Expr.ErasedEq] at h
    obtain ⟨ha, hX⟩ := h
    have hC := ConLeche.closeTelescope_bounded bs (d + 1) w
      (fun x hx => hb x (List.mem_cons_of_mem _ hx)) hw
    have hC' := ConLeche.closeTelescope_bounded bs' (d + 1) w'
      (fun x hx => hb' x (List.mem_cons_of_mem _ hx)) hw'
    have hi := Expr.ErasedEq.instantiate1 (v := .fvar d a) (v' := .fvar d a) (k := 0) hX
      (Expr.ErasedEq.rfl _)
    have h1 := erasedEq_abstract1_instantiate1 (d := d) (ty := a) _ 0 hC
    have h2 := erasedEq_abstract1_instantiate1 (d := d) (ty := a) _ 0 hC'
    have hCC := (h1.symm.trans hi).trans h2
    obtain ⟨h3, h4⟩ := closeTelescope_erasedEq_inv bs bs' (d + 1) w w'
      (fun x hx => hb x (List.mem_cons_of_mem _ hx)) hw
      (fun x hx => hb' x (List.mem_cons_of_mem _ hx)) hw' hnw hnw' hCC
    exact ⟨⟨ha, h3⟩, h4⟩

/-- A leaf headed by a variable or a constant is no binder. -/
theorem ne_forallE_of_getAppFn {w f : Expr} (h : w.getAppFn = f)
    (hf : ∀ a b, f ≠ .forallE a b) : ∀ a b, w ≠ .forallE a b := by
  intro a b hw
  subst hw
  exact hf a b (by rw [← h]; rfl)

theorem erasedEqs_map₂ {f : Expr → Expr} (hf : ∀ {x y}, Expr.ErasedEq x y → Expr.ErasedEq (f x) (f y)) :
    ∀ {as bs : List Expr}, ErasedEqs as bs → ErasedEqs (as.map f) (bs.map f)
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨hf h1, erasedEqs_map₂ hf h2⟩

theorem erasedEqs_len : ∀ {as bs : List Expr}, ErasedEqs as bs → as.length = bs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h⟩ => by simp [erasedEqs_len h]

/-! ## A derived node's walked field, read at one valuation and hole tuple -/

section Read

variable {V : Type w} [SetTheory V]

/-- **A frame constructor's walked field at one enclosing valuation `σ` and tuple `Y`**
(`FrameAtS.crestOpen` and the telescope readings at the crest's frame): the field value lies in
the crest's opened domain at the frame holding the earlier fields, and per kind the walked
normal form's reading holds there. -/
theorem derRead {env₁ : Env} {m₁ : EnvModelS V env₁} (hoff₁ : OffBase env₁ m₁.M) {ctx : NestCtx}
    {u : PosTree} {D : LfpDatumS V}
    (F : FrameAtS m₁ ctx u.anc u.key.lvls u.key.ds u.grp D) (ψ : Name → Nat) {g j : Nat}
    (hg : g < D.k) (hj : j < D.nctors g) {cv : ConstantVal} {nF : Nat} {iT : Name}
    (hfc : env₁.find? (D.ctorName g j) = some (.ctorInfo cv D.nP nF iT)) {crest ty : Expr}
    {sv : Level} (hcl : (cv.type.instantiateLevelParams cv.levelParams u.key.lvls).hasFvar = false)
    (hbcl : (cv.type.instantiateLevelParams cv.levelParams u.key.lvls).looseBVarsBounded 0 = true)
    (hcr : ConLeche.nestCrest (u.grp.map (·.1)) u.key.lvls u.key.ds
      (ConLeche.grpHoles (ctx.hiAt u.anc.length) u.grp)
      (cv.type.instantiateLevelParams cv.levelParams u.key.lvls) = some crest)
    (hty : (pureOps .verified).inferType env₁ (derHi ctx u) crest = .ok ty)
    (hsort : (pureOps .verified).ensureSort env₁ (derHi ctx u) ty = .ok sv)
    {ks : List NestFieldKind} {nds : List Expr} {cur : Expr} {ts : List PosTree}
    (htele : PosD (pureOps .verified) env₁ ctx
      (.tele (derStk ctx u) (derHi ctx u) nF 0 crest ks nds cur) ts)
    {σ Y : Nat → V} (hgr : ∀ x ∈ u.key.ds, FvarsOk m₁.M ψ σ x ∧ WellDenoted m₁.M ψ σ ρ₀ x)
    (hfit : FitsS (D.params (keyLvS D ψ u.key.lvls)) (keyValsS m₁.M ψ u.key.ds σ))
    (hY : InTupleSpace (D.w (keyLvS D ψ u.key.lvls)) D.N
      (D.idx (keyLvS D ψ u.key.lvls) (keyValsS m₁.M ψ u.key.ds σ)) Y)
    {fs : List V} (hfs : FitsS (D.fields (keyLvS D ψ u.key.lvls) g j
      (keyValsS m₁.M ψ u.key.ds σ) (D.holes (keyLvS D ψ u.key.lvls) (keyValsS m₁.M ψ u.key.ds σ) Y))
      fs) {r1 : Nat} (hr1 : r1 < nF) (hin : r1 < nds.length) :
    nF = D.nF g j ∧
    fs.getD r1 empty ∈ˢ evalF m₁.M ψ (openDomE crest (derHi ctx u) r1)
      (setFs (frFrame m₁ ψ u.key.lvls u.key.ds u.grp D (ctx.hiAt u.anc.length) σ Y) (derHi ctx u)
        (fs.take r1)) ∧
    (∀ t, (ks[r1]? = some (.recursive t) ∨ ks[r1]? = some (.reflexive t)) →
      RecReadS m₁.M ψ ctx (ctx.hiAt (derStk ctx u).length) (derHi ctx u + r1)
        (fun τ => τ = setFs (frFrame m₁ ψ u.key.lvls u.key.ds u.grp D (ctx.hiAt u.anc.length) σ Y)
          (derHi ctx u) (fs.take r1)) t (nds[r1]'hin) (openDomE crest (derHi ctx u) r1)) ∧
    (ks[r1]? = some .inProgress → ∃ Pi : (Nat → V) → Prop,
      ProgReadS m₁.M ψ ctx (derStk ctx u) (derHi ctx u + r1) Pi (nds[r1]'hin)
        (openDomE crest (derHi ctx u) r1) ∧
      Pi (setFs (frFrame m₁ ψ u.key.lvls u.key.ds u.grp D (ctx.hiAt u.anc.length) σ Y)
        (derHi ctx u) (fs.take r1))) ∧
    (∀ b, ks[r1]? = some (.nested b) → ∃ Pi : (Nat → V) → Prop,
      NestReadS m₁.M ψ env₁ ctx (derStk ctx u) (derHi ctx u + r1) Pi ts (nds[r1]'hin)
        (openDomE crest (derHi ctx u) r1) ∧
      Pi (setFs (frFrame m₁ ψ u.key.lvls u.key.ds u.grp D (ctx.hiAt u.anc.length) σ Y)
        (derHi ctx u) (fs.take r1))) := by
  obtain ⟨hnF, hfr, P, hP, hdom, hO, hN⟩ := F.crestOpen hoff₁ ψ hg hj hfc hcl hbcl hcr hty hsort
    hgr hfit hY hfs
  subst hnF
  have hred : RedSoundS m₁.M ψ env₁ := redSoundS_of m₁ hoff₁ ψ
  have hSl : (derStk ctx u).length = u.grp.length + u.anc.length := by
    simp [derStk, ConLeche.grpNews]
  have hSTK : ctx.hiAt (derStk ctx u).length = derHi ctx u := by
    simp only [derHi, NestCtx.hiAt, hSl]; omega
  have hfr0 : Frame (derHi ctx u + 0) crest := by simpa [derHi] using hfr
  have hO' := OpenFits.take r1 hO
  have hlt : (fs.take r1).length = r1 := by
    simp only [List.length_take]; have := hfs.length_eq; omega
  refine ⟨rfl, ?_, fun t hk => ?_, fun hk => ?_, fun b hk => ?_⟩
  · have hm := hfs.getD_mem hr1 empty
    rw [hN r1 hr1] at hm
    simpa [derHi] using hm
  · have hT := tele_recTeleS hred htele (by simp only [derHi, NestCtx.hiAt]; omega) hfr0 hdom
    have h := recTele_at' hT hP (by simpa [derHi] using hO') hlt t hin hk
    simpa [derHi] using h
  · have hT := tele_progTeleS hred htele (by rw [hSTK]; simp) hfr0 hdom
    obtain ⟨Pi, hR, hcl'⟩ := progTele_get r1 hT hin hk
    exact ⟨Pi, by simpa [derHi] using hR, by
      simpa [derHi] using hcl' _ _ hP (by simpa [derHi] using hO') hlt⟩
  · have hT := tele_nestTeleS hred htele (by rw [hSTK]; simp) hfr0 hdom
    obtain ⟨Pi, hR, hcl'⟩ := nestTele_get r1 hT b hin hk
    exact ⟨Pi, by simpa [derHi] using hR, by
      simpa [derHi] using hcl' _ _ hP (by simpa [derHi] using hO') hlt⟩

end Read

/-! ## Small facts -/

section Facts

variable {V : Type w} [SetTheory V]

/-- **A class's member status is its inductive's membership** (the class majors' two arms). -/
theorem genCi_member_iff {env₁ envC : Env} {p : BlockShape} {nb : Bool} {pos : NestState}
    {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
    (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p nb pos block out) {c : Nat}
    (hc : c < out.length) :
    (genCi R.g R.rd c).member = none ↔ (genCi R.g R.rd c).ind ∉ p.memberNames := by
  obtain ⟨-, cls, -, -, M₀, nfs₀, -, hcl, -, -, hMs, -, -, ⟨CM⟩, -⟩ := genOut_cls R hc
  have hci : genCi R.g R.rd c = { M₀ with nfs := nfs₀ } := by
    simp only [genCi, genClsOf, GenRecRun.g, ConLeche.genRecGen, List.getD_eq_getElem?_getD,
      hcl, Option.getD_some, hMs]
  rw [hci]
  show M₀.member = none ↔ M₀.ind ∉ p.memberNames
  cases hmt : M₀.member with
  | none =>
    obtain ⟨-, hfi, -⟩ := CM.outside_of hmt
    refine ⟨fun _ hmem => ?_, fun _ => rfl⟩
    have := List.findIdx?_eq_none_iff.mp hfi _ hmem
    simp at this
  | some t =>
    obtain ⟨hfi, -⟩ := CM.member_of hmt
    obtain ⟨hlt', hget, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hfi
    refine ⟨fun h => (nomatch h), fun h => absurd ?_ h⟩
    have := beq_iff_eq.mp hget
    rw [← this]; exact List.getElem_mem _

/-- **An outside class's container, at the walk's context** (`targetCtorsOf` at the
constructors' environment read at the formers'). -/
theorem genRun_cont {env₁ : Env} {p₁ : BlockShape} {nb : Bool} {pos : NestState}
    {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
    {sortsss : List (List (List Level))}
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss)
    (R : GenRecRun .verified (mkFEnv env₁) env₁
      (mkFEnv (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) p₁ nb pos block out)
    (hfind : ∀ n, R.ctx.find? n = env₁.find? n) {c : Nat} (hc : c < out.length)
    (hm : (genCi R.g R.rd c).member = none) :
    ConLeche.nestContainer R.ctx (genCi R.g R.rd c).ind =
      some ((genCi R.g R.rd c).nPc, (genCi R.g R.rd c).ctors) := by
  have hnm := (genCi_member_iff R hc).mp hm
  obtain ⟨-, cls, -, -, M₀, nfs₀, -, hcl, -, -, hMs, -, -, ⟨CM⟩, -⟩ := genOut_cls R hc
  have hci : genCi R.g R.rd c = { M₀ with nfs := nfs₀ } := by
    simp only [genCi, genClsOf, GenRecRun.g, ConLeche.genRecGen, List.getD_eq_getElem?_getD,
      hcl, Option.getD_some, hMs]
  rw [hci] at hm hnm ⊢
  obtain ⟨_, -, -, hct, -, -, hinst, -⟩ := CM.outside_of hm
  obtain ⟨cvI, capsI, hfI⟩ := targetOutsideInst_find hinst
  rw [ConLeche.mkFEnv_find?] at hfI
  have hfI₁ := ConLeche.Semantics.consBlockCtors_find?_indInfo hfI
  rw [targetCtorsOf_mkFEnv, nestContainer_blockCtors hCtors hnm (by rw [hfI₁]; rfl),
    ← nestContainer_ctx hfind] at hct
  exact hct

/-- Below the parameters a node's true valuation is the prefix's. -/
theorem nlValS_lt_nP {envC : Env} (mC : EnvModelS V envC) (ctx : NestCtx) (ns : List PosTree)
    (ψ : Name → Nat) (xs : List V) (b : Nat) {v : Nat} (hv : v < ctx.nP) :
    nlValS mC ctx ns ψ xs b v = xs.getD v empty := by
  unfold nlValS nodeValS replVal
  rw [ConLeche.nestHoleImg_lt_nP hv]
  rfl

/-- Two stacks reading a level back alike give it one true value. -/
theorem nlValS_eq_of_img {envC : Env} (mC : EnvModelS V envC) (ctx : NestCtx)
    (ns : List PosTree) (ψ : Name → Nat) (xs : List V) {b b' l : Nat}
    (h : ConLeche.nestHoleImg ctx (ns.getD (b - 1) default).occ l =
      ConLeche.nestHoleImg ctx (ns.getD (b' - 1) default).occ l) :
    nlValS mC ctx ns ψ xs b l = nlValS mC ctx ns ψ xs b' l := by
  unfold nlValS nodeValS replVal
  rw [h]

theorem mkAppN_const_inj {N N' : Name} {lv lv' : List Level} {P P' : List Expr}
    (h : Expr.mkAppN (.const N lv) P = Expr.mkAppN (.const N' lv') P') :
    N = N' ∧ lv = lv' ∧ P = P' := by
  have h1 := congrArg Expr.getAppFn h
  have h2 := congrArg Expr.getAppArgs h
  rw [ConLeche.Expr.getAppFn_mkAppN, ConLeche.Expr.getAppFn_mkAppN] at h1
  rw [ConLeche.Expr.getAppArgs_mkAppN, ConLeche.Expr.getAppArgs_mkAppN] at h2
  simp only [Expr.getAppFn, Expr.const.injEq] at h1
  simp only [Expr.getAppArgs, List.nil_append] at h2
  exact ⟨h1.1, h1.2, h2⟩

/-- **A node's own group hole reads back as the group member at the key** (the frame's
constructors' stack). -/
theorem derStk_grpImg {ops : ConLeche.CheckerOps ConLeche.CheckM} {env : Env} {ctx : NestCtx}
    {u : PosTree} (hok : PosNodeOk ops env ctx u) {k : Nat} (hk : k < u.grp.length) :
    ConLeche.nestHoleImg ctx (derStk ctx u) (ctx.hiAt u.anc.length + k) =
      some (Expr.mkAppN (.const u.grp[k].1 u.key.lvls) (u.key.ds.map (nodeRb ctx u.occ))) := by
  have hSl : (derStk ctx u).length = u.grp.length + u.anc.length := by
    simp [derStk, ConLeche.grpNews]
  have hrev : (derStk ctx u).reverse = u.anc.reverse ++
      ConLeche.grpNews u.key.lvls u.key.ds (ctx.hiAt u.anc.length) u.grp := by
    simp [derStk]
  have hh : (derStk ctx u).reverse[u.anc.length + k]? = some
      { key := ⟨u.grp[k].1, u.key.lvls, u.key.ds⟩, base := ctx.hiAt u.anc.length,
        nIdx := u.grp[k].2.piBinders.1.length } := by
    rw [hrev, List.getElem?_append_right (by simp), List.length_reverse,
      Nat.add_sub_cancel_left]
    simp [ConLeche.grpNews, hk]
  have himg := ConLeche.nestHoleImg_frame (ctx := ctx) hh
  have hiE : ctx.hiAt (u.anc.length + k) = ctx.hiAt u.anc.length + k := by
    simp only [NestCtx.hiAt]; omega
  rw [hiE] at himg
  rw [himg]
  have hdrop : (derStk ctx u).drop ((derStk ctx u).length - (u.anc.length + k)) =
      (ConLeche.grpNews u.key.lvls u.key.ds (ctx.hiAt u.anc.length) u.grp).reverse.drop
        (u.grp.length - k) ++ u.anc := by
    rw [hSl, show u.grp.length + u.anc.length - (u.anc.length + k) = u.grp.length - k by omega]
    simp only [derStk]
    exact List.drop_append_of_le_length (by simp [ConLeche.grpNews])
  rw [hdrop]
  simp only
  rw [entryDs_readback hok _]

end Facts

end ConLeche.Model
