module

public import ConLeche.Model.Inductives.GenOpenBlk
import ConLeche.Model.Inductives.ContKey
import ConLeche.Verify.EnvBound
import ConLeche.Verify.CheckerF
import ConLeche.Verify.Cached.Erase
import ConLeche.Verify.Inductives.GenRecScoped
import ConLeche.Verify.Inductives.GenNodeFacts

public section

/-!
# An outside class's width at the block install's situation (task NOTERM, wave B, L5 Gen bulk,
phase 4 sub-lane J4)

`GenBlockOpen.wOut` (the old `genRun_outW`): an outside class holding an index has the block's
result sort as its width.  The class's major was checked (`TargetMajorRun.outside`):
`targetOutsideInst` reads its container's family telescope (`familyTelescope`: the stored type or
its reduct) at the major's levels, instantiated at its parameters, as `nIdx` binders over a sort
`sI` with `Level.isEquiv sI resSort`.  The family telescope's value is the recorded block's
(`familyInst`), a function space over the record's parameters and indices into `univ w`; along a
fit of both (the class is live and holds an index) the two universes coincide
(`piTele_univ_fitsS_of_eq`), so `w = sI` and `sI` is `resSort` (`Level.isEquiv_sound`):

* `piBody_instPisWith_sort` — the sort a telescope ends in survives instantiation;
* `outsideInst_width` — the record's width is the instance's sort along a fit;
* `genRun_wOut` — `GenBlockOpen.wOut` at the canonical outside data (`genOutDc`, …).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS FitsS_append)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal IndCaps BlockShape TargetMajor
  GenRecRun mkFEnv instPisWith σ₀ ρ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. The sort through instantiation -/

omit [SetTheory V] in
/-- **The sort a telescope ends in survives instantiating its leading binders.** -/
theorem piBody_instPisWith_sort {s : Level} :
    ∀ (ds : List Expr) (n : Nat) {e r : Expr}, SortTele (ds.length + n) e →
      piBody (ds.length + n) e = .sort s → instPisWith ds e = some r → piBody n r = .sort s
  | [], n, e, r, _, hs, hr => by
    simp only [instPisWith, Option.some.injEq] at hr
    subst hr; simpa using hs
  | a :: ds, n, .forallE A b, r, hST, hs, hr => by
    simp only [instPisWith] at hr
    have hST' : SortTele (ds.length + n) b := by
      rw [show (a :: ds).length + n = (ds.length + n) + 1 by simp; omega] at hST
      exact hST
    have hs' : piBody (ds.length + n) b = .sort s := by
      rw [show (a :: ds).length + n = (ds.length + n) + 1 by simp; omega] at hs
      exact hs
    refine piBody_instPisWith_sort ds n (SortTele.instantiate1 _ b 0 hST') ?_ hr
    rw [piBody_instantiate1 a _ 0 (SortTele.stripPis _ _ hST'), hs']
    rfl
  | _ :: _, _, .bvar _, _, _, _, hr | _ :: _, _, .fvar _ _, _, _, _, hr
  | _ :: _, _, .sort _, _, _, _, hr | _ :: _, _, .const _ _, _, _, _, hr
  | _ :: _, _, .app _ _, _, _, _, hr | _ :: _, _, .lam _ _, _, _, _, hr
  | _ :: _, _, .letE _ _ _, _, _, _, hr | _ :: _, _, .lit _, _, _, _, hr
  | _ :: _, _, .proj _ _ _, _, _, _, hr => by simp [instPisWith] at hr

/-! ## 2. A recorded block's width at an outside instance -/

/-- **A recorded block's width is its outside instance's sort along a fit** (`genRun_outW`'s
core, `keyInst_sort`'s twin at `targetOutsideInst`): where the parameters' values fit the record's
parameters and an index spine its indices, the record's width at the major's level values is the
sort `targetOutsideInst` read. -/
theorem outsideInst_width {env : Env} (m : EnvModel V env) (hoff : OffBase env m.M)
    {D : LfpDatum V} (hD : D ∈ m.lfpBlocks) {c : Nat} (hc : c < D.k) {us : List Level}
    {ds : List Expr} {nI : Nat} {sI : Level}
    (hinst : ConLeche.targetOutsideInst (ConLeche.pureOps .verified) (mkFEnv env) (D.member c)
      us ds = .ok (nI, sI))
    (hul : us.length = D.lps.length) (hdl : ds.length = D.nP) (φ : Name → Nat) (σ : Nat → V)
    (hfit : FitsS (D.params (keyLv D φ us)) (keyVals m.M φ ds σ)) {is : List V}
    (his : FitsS (D.ids c (keyLv D φ us) (keyVals m.M φ ds σ)) is) :
    D.w (keyLv D φ us) = sI.eval φ := by
  unfold ConLeche.targetOutsideInst at hinst
  split at hinst
  case h_2 => simp [throw, throwThe, MonadExceptOf.throw] at hinst
  rename_i cvC capsC hfC0
  simp only [bind, Except.bind] at hinst
  split at hinst
  case h_1 => simp at hinst
  rename_i tyC hfam
  split at hinst
  case h_2 => simp [throw, throwThe, MonadExceptOf.throw] at hinst
  rename_i ty hty
  split at hinst
  case h_2 => simp [throw, throwThe, MonadExceptOf.throw] at hinst
  rename_i s1 hs1
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hinst
  obtain ⟨-, rfl⟩ := hinst
  have hfC : env.find? (D.member c) = some (.indInfo cvC capsC) := by
    rw [← ConLeche.mkFEnv_find? env (D.member c)]; exact hfC0
  obtain ⟨-, -, -, hST, hsem⟩ := familyInst m hoff hD hc hfC hfam hul φ
  have hST' : SortTele (ds.length + D.nIdx c)
      (tyC.instantiateLevelParams cvC.levelParams us) := by rw [hdl]; exact hST
  obtain ⟨s', hs'⟩ := SortTele.sort _ _ hST'
  -- the instance's sort is the telescope's
  have hSTty : SortTele (D.nIdx c) ty := SortTele.instPisWith ds _ _ _ hST' hty
  have hsty : piBody (D.nIdx c) ty = .sort s' := piBody_instPisWith_sort ds _ hST' hs' hty
  have hsnd : ty.piBinders.2 = .sort s' := by
    rw [SortTele.piBinders_snd _ _ hSTty]; exact hsty
  rw [hs1] at hsnd
  obtain rfl : s1 = s' := by injection hsnd
  -- the two towers over the record's parameters and indices
  have hE := eval_sortTele_split (M := m.M) (φ := φ) (σ := σ) hST' hs' ρ₀
  rw [(hsem σ ρ₀).2] at hE
  rw [show (piTele (D.pars c (keyLv D φ us)) fun ps =>
      piTele (D.ids c (keyLv D φ us) ps) (fun _ => (univ (D.w (keyLv D φ us)) : V))
        (D.ids_def_at c _ ps) (ConLeche.SetTheory.Tower.DefListFun.constV _)) =
      piTele ((D.pars c (keyLv D φ us)).append (D.ids c (keyLv D φ us)))
        fun _ => (univ (D.w (keyLv D φ us)) : V) from
      (piTele_append (D.pars c (keyLv D φ us)) (D.ids c (keyLv D φ us))
        (fun _ => (univ (D.w (keyLv D φ us)) : V))
        (hFas := fun ps => D.ids_def_at c _ ps)
        (hBas := fun _ => ConLeche.SetTheory.Tower.DefListFun.constV _)).symm] at hE
  rw [hdl] at hE
  have hpars : FitsS (D.pars c (keyLv D φ us)) (keyVals m.M φ ds σ) :=
    ((m.lfp_ok D hD).1.parsFit c hc _ _).mpr hfit
  have hlen : (keyVals m.M φ ds σ).length = D.nP := by
    rw [keyVals, List.length_map, hdl]
  have hfull : FitsS ((D.pars c (keyLv D φ us)).append (D.ids c (keyLv D φ us)))
      (keyVals m.M φ ds σ ++ is) :=
    (FitsS_append _ _ hpars.length_eq).mpr ⟨hpars, his⟩
  exact (piTele_univ_fitsS_of_eq hE hfull).2

/-- **An outside instance's index telescope fits where the record's indices do**: the family
telescope at the major's levels, instantiated at the parameters, has the record's index
telescope at the parameters' values along every fit (the appended towers agree,
`piTele_univ_fitsS_of_eq`). -/
theorem outsideInst_ids {env : Env} (m : EnvModel V env) (hoff : OffBase env m.M)
    {D : LfpDatum V} (hD : D ∈ m.lfpBlocks) {c : Nat} (hc : c < D.k) {cvC : ConstantVal}
    {capsC : IndCaps} (hfC : env.find? (D.member c) = some (.indInfo cvC capsC)) {tyC : Expr}
    (hfam : ConLeche.familyTelescope (ConLeche.pureOps .verified) env cvC capsC = .ok tyC)
    {us : List Level} {ds : List Expr} {ty : Expr}
    (hty : instPisWith ds (tyC.instantiateLevelParams cvC.levelParams us) = some ty)
    (hul : us.length = D.lps.length) (hdl : ds.length = D.nP)
    (hds : ∀ x ∈ ds, x.looseBVarsBounded 0 = true) (φ : Name → Nat) (σ : Nat → V)
    (hfit : FitsS (D.params (keyLv D φ us)) (keyVals m.M φ ds σ)) {is : List V}
    (his : FitsS (D.ids c (keyLv D φ us) (keyVals m.M φ ds σ)) is) :
    FitsS (evalTele m.M φ σ (D.nIdx c) ρ₀ ty) is := by
  obtain ⟨-, -, -, hST, hsem⟩ := familyInst m hoff hD hc hfC hfam hul φ
  have hST' : SortTele (ds.length + D.nIdx c)
      (tyC.instantiateLevelParams cvC.levelParams us) := by rw [hdl]; exact hST
  obtain ⟨s', hs'⟩ := SortTele.sort _ _ hST'
  have hE := eval_sortTele_split (M := m.M) (φ := φ) (σ := σ) hST' hs' ρ₀
  rw [(hsem σ ρ₀).2] at hE
  rw [show (piTele (D.pars c (keyLv D φ us)) fun ps =>
      piTele (D.ids c (keyLv D φ us) ps) (fun _ => (univ (D.w (keyLv D φ us)) : V))
        (D.ids_def_at c _ ps) (ConLeche.SetTheory.Tower.DefListFun.constV _)) =
      piTele ((D.pars c (keyLv D φ us)).append (D.ids c (keyLv D φ us)))
        fun _ => (univ (D.w (keyLv D φ us)) : V) from
      (piTele_append (D.pars c (keyLv D φ us)) (D.ids c (keyLv D φ us))
        (fun _ => (univ (D.w (keyLv D φ us)) : V))
        (hFas := fun ps => D.ids_def_at c _ ps)
        (hBas := fun _ => ConLeche.SetTheory.Tower.DefListFun.constV _)).symm] at hE
  have hpars : FitsS (D.pars c (keyLv D φ us)) (keyVals m.M φ ds σ) :=
    ((m.lfp_ok D hD).1.parsFit c hc _ _).mpr hfit
  have hfull : FitsS ((D.pars c (keyLv D φ us)).append (D.ids c (keyLv D φ us)))
      (keyVals m.M φ ds σ ++ is) :=
    (FitsS_append _ _ hpars.length_eq).mpr ⟨hpars, his⟩
  rw [hdl] at hE
  have hT := (piTele_univ_fitsS_of_eq hE hfull).1
  have hlen : (keyVals m.M φ ds σ).length = D.nP := by
    rw [keyVals, List.length_map, hdl]
  obtain ⟨-, hrest⟩ := (FitsS_append _ _ hlen).mp hT
  rw [(evalTele_instPisWith (M := m.M) (φ := φ) (σ := σ) ds (D.nIdx c) ρ₀ hds
    (SortTele.stripPis _ _ hST') hty).2.1, hdl]
  exact hrest

/-- **An outside instance numbers its record's indices** (the instance's binders, over a sort). -/
theorem outsideInst_count {D : LfpDatum V} {c : Nat} {cvC : ConstantVal} {tyC : Expr} {us : List Level} {ds : List Expr} {ty : Expr}
    (hST : SortTele (D.nP + D.nIdx c) (tyC.instantiateLevelParams cvC.levelParams us))
    (hty : instPisWith ds (tyC.instantiateLevelParams cvC.levelParams us) = some ty)
    (hdl : ds.length = D.nP) : ty.piBinders.1.length = D.nIdx c := by
  have hST' : SortTele (ds.length + D.nIdx c)
      (tyC.instantiateLevelParams cvC.levelParams us) := by rw [hdl]; exact hST
  exact SortTele.piBinders _ _ (SortTele.instPisWith ds _ _ _ hST' hty)

/-! ## 3. `wOut` at the run -/

variable {envI envC : Env} {pp : BlockShape} {nb : Bool} {pos : ConLeche.NestState}
  {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}

/-- **An outside class's key was typed** (`targetMajorPins`, at the formers' environment): its
levels number its inductive's. -/
theorem genRun_out_lvls
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out) {i : Nat}
    {M : TargetMajor} (hM : R.g.cls[i]? = some M) (hm : M.member = none) {cv : ConstantVal}
    {caps : IndCaps} (hf : envI.find? M.ind = some (.indInfo cv caps)) :
    M.lvls.length = cv.levelParams.length := by
  have hM' : R.Ms[i]? = some M := hM
  obtain ⟨hlen, hall⟩ := ConLeche.classesNfs_run R.hMs
  have hi : i < R.Ms₀.length := by
    rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hM').1
  obtain ⟨M₀, hM₀⟩ : ∃ M₀, R.Ms₀[i]? = some M₀ := ⟨_, List.getElem?_eq_getElem hi⟩
  obtain ⟨nfs, hMs, -⟩ := hall i M₀ hM₀
  rw [hM'] at hMs
  obtain rfl := Option.some.inj hMs
  have hpin := ConLeche.classMajors_pins R.hMs₀ M₀ (List.mem_of_getElem? hM₀)
  have hkey := ConLeche.targetMajorPins_key hpin hm
  unfold ConLeche.familyKeyCheck at hkey
  rw [ConLeche.mkFEnv_find?] at hkey
  change envI.find? M₀.ind = _ at hf
  rw [hf] at hkey
  simp only [bind, Except.bind] at hkey
  split at hkey
  · exact (by assumption)
  · simp [throw, throwThe, MonadExceptOf.throw] at hkey

/-- **An outside class holding an index has the block's result sort as its width**
(`GenBlockOpen.wOut`, the old `genRun_outW`), at the canonical outside data. -/
theorem genRun_wOut
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModel V envC) (hoff : OffBase envC mC.M) (hcov : LfpCover mC []) (DB : LfpDatum V)
    (hfindI : ∀ n cv caps, envC.find? n = some (.indInfo cv caps) →
      envI.find? n = some (.indInfo cv caps)) :
    ∀ (ψ : Name → Nat) (xs : List V) (c : Nat), c < out.length →
      (genCi R.g R.rd c).member = none → ∀ i : V,
      i ∈ˢ (genCls mC.M ψ R.g R.rd DB (genOutDc mC DB R.g R.rd) (genOutMc mC DB R.g R.rd)
        (genOutCvc mC DB R.g R.rd)).Is xs c →
      (genOutDc mC DB R.g R.rd c).w ((genCls mC.M ψ R.g R.rd DB (genOutDc mC DB R.g R.rd)
        (genOutMc mC DB R.g R.rd) (genOutCvc mC DB R.g R.rd)).ψ c) = Level.eval ψ pp.resSort := by
  intro ψ xs c hc hm i hi
  have hrec := genOut_rec R mC hcov DB hc hm
  obtain ⟨h1, h2, h3, h4⟩ := genClsS_out (M := mC.M) (ψ := ψ) (DB := DB)
    (Dc := genOutDc mC DB R.g R.rd) (mc := genOutMc mC DB R.g R.rd)
    (cvc := genOutCvc mC DB R.g R.rd) (g := R.g) (rd := R.rd) (c := c) hm
  obtain ⟨hl, is, his, -⟩ := TgtCls.Is_cases hi
  -- the class's check as a major
  have hlt : genClsOf R.rd c < R.Ms.length :=
    genRun_cls_lt R (by simpa [ConLeche.tgtRs] using hc)
  have hM : R.g.cls[genClsOf R.rd c]? = some (genCi R.g R.rd c) := by
    show R.Ms[genClsOf R.rd c]? = some (R.Ms.getD (genClsOf R.rd c) default)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
  obtain ⟨M₀, key, nfs, hM₀, ⟨CR⟩⟩ := R.cls_run hM
  have hm₀ : M₀.member = none := by rw [hM₀] at hm; exact hm
  obtain ⟨sI, -, -, -, -, -, -, -, hinst, hiso⟩ := CR.major.outside_facts hm₀
  -- the record
  obtain ⟨caps, hfI⟩ := hrec.hfind
  obtain ⟨-, -, hRd, -, -⟩ := mC.lfp_ok _ hrec.hD
  obtain ⟨cv', caps', hf', hlps, -⟩ := hRd _ hrec.hmm
  rw [hrec.hmem, hfI] at hf'
  obtain ⟨hcv, -⟩ : genOutCvc mC DB R.g R.rd c = cv' ∧ caps = caps' := by simpa using hf'
  have hmem : (genOutDc mC DB R.g R.rd c).member (genOutMc mC DB R.g R.rd c) = M₀.ind := by
    rw [hrec.hmem, hM₀]
  have hul : M₀.lvls.length = (genOutDc mC DB R.g R.rd c).lps.length := by
    have hfI' := hfindI _ _ _ hfI
    have := genRun_out_lvls R hM hm hfI'
    rw [hM₀] at this
    rw [this, hcv, hlps]
  have hψ : (genCls mC.M ψ R.g R.rd DB (genOutDc mC DB R.g R.rd) (genOutMc mC DB R.g R.rd)
      (genOutCvc mC DB R.g R.rd)).ψ c = keyLv (genOutDc mC DB R.g R.rd c) ψ M₀.lvls := by
    rw [h2]; show Level.assign _ ((genCi R.g R.rd c).lvls.map _) = _
    rw [hM₀, hcv, hlps]; rfl
  have hps : (genCls mC.M ψ R.g R.rd DB (genOutDc mC DB R.g R.rd) (genOutMc mC DB R.g R.rd)
      (genOutCvc mC DB R.g R.rd)).ps c xs = keyVals mC.M ψ M₀.ds (prefixVal xs) := by
    rw [h4]; show List.map _ (genCi R.g R.rd c).ds = _
    rw [hM₀]; rfl
  have hfitP := hl.2
  rw [h1, hψ, hps] at hfitP
  have hids := his
  unfold TgtCls.ids at hids
  rw [h1, h3, hψ, hps] at hids
  have hdl : M₀.ds.length = (genOutDc mC DB R.g R.rd c).nP := by
    have := hfitP.length_eq
    rw [keyVals, List.length_map] at this
    exact this
  rw [hψ]
  rw [← hmem] at hinst
  rw [outsideInst_width mC hoff hrec.hD hrec.hmm hinst hul hdl ψ (prefixVal xs) hfitP hids]
  exact ConLeche.Level.isEquiv_sound hiso ψ

/-- **The outside classes' records with their counts and index telescopes** (`GenOutLink`, the
open row `outLink`), at the canonical outside data. -/
theorem genRun_outLink
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModel V envC) (hoff : OffBase envC mC.M) (hcov : LfpCover mC []) (DB : LfpDatum V)
    (hfindI : ∀ n cv caps, envC.find? n = some (.indInfo cv caps) →
      envI.find? n = some (.indInfo cv caps)) :
    GenOutLink mC R.g R.rd out.length DB (genOutDc mC DB R.g R.rd) (genOutMc mC DB R.g R.rd)
      (genOutCvc mC DB R.g R.rd) := by
  intro c hc hm
  have hrec := genOut_rec R mC hcov DB hc hm
  have hlt : genClsOf R.rd c < R.Ms.length :=
    genRun_cls_lt R (by simpa [ConLeche.tgtRs] using hc)
  have hM : R.g.cls[genClsOf R.rd c]? = some (genCi R.g R.rd c) := by
    show R.Ms[genClsOf R.rd c]? = some (R.Ms.getD (genClsOf R.rd c) default)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
  obtain ⟨M₀, key, nfs, hM₀, ⟨CR⟩⟩ := R.cls_run hM
  have hm₀ : M₀.member = none := by rw [hM₀] at hm; exact hm
  obtain ⟨sI, -, -, -, hct, -, hdlc, hdsc, hinst, -⟩ := CR.major.outside_facts hm₀
  obtain ⟨caps, hfI⟩ := hrec.hfind
  obtain ⟨-, -, hRd, -, -⟩ := mC.lfp_ok _ hrec.hD
  obtain ⟨cv', caps', hf', hlps, -⟩ := hRd _ hrec.hmm
  rw [hrec.hmem, hfI] at hf'
  obtain ⟨hcv, hcaps⟩ : genOutCvc mC DB R.g R.rd c = cv' ∧ caps = caps' := by simpa using hf'
  subst hcaps
  have hmem : (genOutDc mC DB R.g R.rd c).member (genOutMc mC DB R.g R.rd c) = M₀.ind := by
    rw [hrec.hmem, hM₀]
  -- the levels
  have hlv : M₀.lvls.length = (genOutCvc mC DB R.g R.rd c).levelParams.length := by
    have := genRun_out_lvls R hM hm (hfindI _ _ _ hfI)
    rw [hM₀] at this; exact this
  -- the parameter count: the container's own
  have hctx : ∀ n, (⟨[], [], 0, [], [], .zero, (mkFEnv envC).find?, [], false⟩ : ConLeche.NestCtx).find? n
      = envC.find? n := fun n => ConLeche.mkFEnv_find? envC n
  have hnP : M₀.nPc = (genOutDc mC DB R.g R.rd c).nP := by
    have hct' := hct
    unfold ConLeche.targetCtorsOf at hct'
    rw [← hmem] at hct'
    exact (contBlockOkS_of hcov hctx hrec.hD).nP _ hrec.hmm _ _ hct'
  have hdl : M₀.ds.length = (genOutDc mC DB R.g R.rd c).nP := hdlc.trans hnP
  -- the family telescope and the instance
  have hfC : envC.find? ((genOutDc mC DB R.g R.rd c).member (genOutMc mC DB R.g R.rd c)) =
      some (.indInfo (genOutCvc mC DB R.g R.rd c) caps) := by rw [hrec.hmem]; exact hfI
  have hinst' := hinst
  unfold ConLeche.targetOutsideInst at hinst'
  rw [ConLeche.mkFEnv_find?, ← hmem, hfC] at hinst'
  simp only [bind, Except.bind] at hinst'
  split at hinst'
  case h_1 => simp at hinst'
  rename_i tyC hfam
  rw [ConLeche.mkFEnv_env] at hfam
  have hul : M₀.lvls.length = (genOutDc mC DB R.g R.rd c).lps.length := by rw [hlv, hcv, hlps]
  obtain ⟨-, -, -, hST, -⟩ := familyInst mC hoff hrec.hD hrec.hmm hfC hfam hul (fun _ => 0)
  split at hinst'
  case h_2 => simp [throw, throwThe, MonadExceptOf.throw] at hinst'
  rename_i ty0 hty0
  split at hinst'
  case h_2 => simp [throw, throwThe, MonadExceptOf.throw] at hinst'
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hinst'
  obtain ⟨hnI, -⟩ := hinst'
  have hnIdx : M₀.nIdx = (genOutDc mC DB R.g R.rd c).nIdx (genOutMc mC DB R.g R.rd c) := by
    rw [← hnI]; exact outsideInst_count hST hty0 hdl
  -- the class's former type
  have hfT : R.g.formerTys.getD (genClsOf R.rd c) default =
      tyC.instantiateLevelParams (genOutCvc mC DB R.g R.rd c).levelParams M₀.lvls := by
    obtain ⟨-, hallF⟩ := ConLeche.except_mapM_getElem? R.hformer
    obtain ⟨b, hb, hrun⟩ := hallF _ _ (List.getElem?_eq_getElem hlt)
    show R.formerTysC.getD _ _ = _
    rw [List.getD_eq_getElem?_getD, hb, Option.getD_some]
    have hgetM : R.Ms[genClsOf R.rd c] = genCi R.g R.rd c := by
      show _ = R.Ms.getD _ _
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
    rw [hgetM, hM₀] at hrun
    unfold ConLeche.classFormerTy at hrun
    simp only [hm₀] at hrun
    rw [ConLeche.mkFEnv_find?, ← hmem, hfC] at hrun
    simp only [bind, Except.bind, pure, Except.pure] at hrun
    rw [ConLeche.mkFEnv_env] at hrun
    simp only [hfam, Except.ok.injEq] at hrun
    exact hrun.symm
  refine ⟨hrec, by rw [hM₀]; exact hlv, by rw [hM₀]; exact hdl, by rw [hM₀]; exact hnIdx,
    fun ψ xs _ hl ty hty is his => ?_⟩
  obtain ⟨-, h2, h3, h4⟩ := genClsS_out (M := mC.M) (ψ := ψ) (DB := DB)
    (Dc := genOutDc mC DB R.g R.rd) (mc := genOutMc mC DB R.g R.rd)
    (cvc := genOutCvc mC DB R.g R.rd) (g := R.g) (rd := R.rd) (c := c) hm
  have hψ : (genCls mC.M ψ R.g R.rd DB (genOutDc mC DB R.g R.rd) (genOutMc mC DB R.g R.rd)
      (genOutCvc mC DB R.g R.rd)).ψ c = keyLv (genOutDc mC DB R.g R.rd c) ψ M₀.lvls := by
    rw [h2]; show Level.assign _ ((genCi R.g R.rd c).lvls.map _) = _
    rw [hM₀, hcv, hlps]; rfl
  have hps : (genCls mC.M ψ R.g R.rd DB (genOutDc mC DB R.g R.rd) (genOutMc mC DB R.g R.rd)
      (genOutCvc mC DB R.g R.rd)).ps c xs = keyVals mC.M ψ M₀.ds (setFs σ₀ 0 xs) := by
    rw [h4]; show List.map _ (genCi R.g R.rd c).ds = _
    rw [hM₀, prefixVal_eq_setFs]; rfl
  have hfitP := hl.2
  have h1 := (genClsS_out (M := mC.M) (ψ := ψ) (DB := DB)
    (Dc := genOutDc mC DB R.g R.rd) (mc := genOutMc mC DB R.g R.rd)
    (cvc := genOutCvc mC DB R.g R.rd) (g := R.g) (rd := R.rd) (c := c) hm).1
  rw [h1, hψ, hps] at hfitP
  have hids := his
  unfold TgtCls.ids at hids
  rw [h1, h3, hψ, hps] at hids
  rw [hfT] at hty
  rw [hM₀] at hty ⊢
  rw [hnIdx]
  rw [hcv] at hty
  have hfC' : envC.find? ((genOutDc mC DB R.g R.rd c).member (genOutMc mC DB R.g R.rd c)) =
      some (.indInfo cv' caps) := by rw [← hcv]; exact hfC
  rw [hcv] at hfam
  exact outsideInst_ids mC hoff hrec.hD hrec.hmm hfC' hfam hty hul hdl
    (fun x hx => ConLeche.Expr.bvarB_le (Nat.le_of_eq (hdsc x hx).1)) ψ _ hfitP hids

end ConLeche.Model
