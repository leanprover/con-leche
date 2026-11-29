module

public import ConLeche.Model.Inductives.GenRuleCallRun
public import ConLeche.Model.Inductives.GenRuleDecS
public import ConLeche.Model.Inductives.GenClsRhs
public import ConLeche.Model.Capstone

public section

/-!
# The stored rule's grading at the recursors' model, from the run (task NOTERM, L5 Gen bulk)

The `wd` row of `GenRuleInS` (`GenRecStageRun.lean`): every new rule's right-hand side,
instantiated at the recursor's levels, is graded in the recursors' model.  `WD_classGenRule`
(`GenClsRhs.lean`) at the recursors' model and the recursor's level assignment, with

* the prefix's grading from the stored type's (`wdOpen_of_WDTy_closeTelescope`, `wdOpen_append`),
* the `ih` binders' grading at the constructors' model (`genIhTy_graded`, the claims of
  `checkSound`), carried to the recursors' model (`WD_congr_M_rnf`: the binders name no
  recursor),
* the callees' leaves applied along every `ih` call (`genFam_callFit`: the call typing at a
  field fit, the class live, the family's converse of the split; `RecFamS.leaf_mem`).

The kit: `RNF.abstract1_of`, `RNF.closeTelescope_of` (the forward directions),
`WD_congr_M_rnf`, `evalTele_congr_M_rnf`.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule ClassGen ClassRead
  ClassCtor TargetMajor BlockShape NestState GenRecRun ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. The kit -/

theorem RNF.abstract1_of {env : Env} (i : Nat) :
    ∀ (e : Expr) (k : Nat), RNF env e → RNF env (e.abstract1 i k) := by
  intro e
  induction e with
  | fvar j T =>
    intro k _
    simp only [Expr.abstract1]
    split
    · rfl
    · exact RNF.fvar j T
  | app f a ihf iha =>
    intro k h
    simp only [RNF, Expr.abstract1, eraseFVars, Expr.replaceFVars, Expr.constsResolve,
      Bool.and_eq_true] at ihf iha h ⊢
    exact ⟨ihf k h.1, iha k h.2⟩
  | lam t b iht ihb =>
    intro k h
    simp only [RNF, Expr.abstract1, eraseFVars, Expr.replaceFVars, Expr.constsResolve,
      Bool.and_eq_true] at iht ihb h ⊢
    exact ⟨iht k h.1, ihb (k + 1) h.2⟩
  | forallE t b iht ihb =>
    intro k h
    simp only [RNF, Expr.abstract1, eraseFVars, Expr.replaceFVars, Expr.constsResolve,
      Bool.and_eq_true] at iht ihb h ⊢
    exact ⟨iht k h.1, ihb (k + 1) h.2⟩
  | letE t v b iht ihv ihb =>
    intro k h
    simp only [RNF, Expr.abstract1, eraseFVars, Expr.replaceFVars, Expr.constsResolve,
      Bool.and_eq_true] at iht ihv ihb h ⊢
    exact ⟨⟨iht k h.1.1, ihv k h.1.2⟩, ihb (k + 1) h.2⟩
  | proj s j e ih =>
    intro k h
    simp only [RNF, Expr.abstract1, eraseFVars, Expr.replaceFVars, Expr.constsResolve,
      Bool.and_eq_true] at ih h ⊢
    exact ⟨h.1, ih k h.2⟩
  | _ => intro k h; exact h

/-- A closed telescope of resolving pieces resolves. -/
theorem RNF.closeTelescope_of {env : Env} :
    ∀ (nds : List Expr) (i : Nat) (b : Expr), (∀ nd ∈ nds, RNF env nd) → RNF env b →
      RNF env (ConLeche.closeTelescope nds i b)
  | [], _, _, _, hb => hb
  | d :: nds, i, b, hn, hb => by
    have h2 := RNF.closeTelescope_of nds (i + 1) b (fun nd h => hn nd (List.mem_cons_of_mem _ h)) hb
    have hd := hn d List.mem_cons_self
    simp only [ConLeche.closeTelescope, RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve,
      Bool.and_eq_true]
    exact ⟨hd, RNF.abstract1_of i _ 0 h2⟩

/-- **The invariant reads no annotation either**: a term whose constants resolve, annotations
forgotten, is graded alike in two models agreeing on the environment. -/
theorem WD_congr_M_rnf {env : Env} {M M' : Name → List Nat → V} {φ : Name → Nat}
    (hM : AgreeOn env M M') {σ : Nat → V} :
    ∀ {e : Expr} (ρ : BVarIdx → V), RNF env e →
      (WellDenoted M φ σ ρ e ↔ WellDenoted M' φ σ ρ e) := by
  intro e
  induction e with
  | bvar | fvar | sort | const => intro _ _; simp
  | lit l =>
    intro ρ h
    exact WD_congr_M hM ρ (by simpa [RNF, eraseFVars, Expr.replaceFVars] using h)
  | app f a ihf iha =>
    intro ρ h
    simp only [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve, Bool.and_eq_true] at h
    rw [WD_app, WD_app, ihf ρ h.1, iha ρ h.2, eval_congr_M_rnf hM ρ h.1,
      eval_congr_M_rnf hM ρ h.2]
  | lam ty b iht ihb =>
    intro ρ h
    simp only [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve, Bool.and_eq_true] at h
    rw [WD_lam, WD_lam, iht ρ h.1, eval_congr_M_rnf hM ρ h.1]
    exact and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun x =>
      imp_congr Iff.rfl (ihb _ h.2)))
  | forallE ty b iht ihb =>
    intro ρ h
    simp only [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve, Bool.and_eq_true] at h
    rw [WD_forallE, WD_forallE, iht ρ h.1, eval_congr_M_rnf hM ρ h.1]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr (forall_congr' fun x =>
      imp_congr Iff.rfl (ihb _ h.2)) (forall_congr' fun x => imp_congr Iff.rfl ?_)))
    rw [eval_congr_M_rnf hM _ h.2]
  | letE ty v b _ ihv ihb =>
    intro ρ h
    simp only [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve, Bool.and_eq_true] at h
    rw [WD_letE, WD_letE, ihv ρ h.1.2, eval_congr_M_rnf hM ρ h.1.2, ihb _ h.2]
  | proj s i e ih =>
    intro ρ h
    simp only [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve, Bool.and_eq_true] at h
    rw [WD_proj, WD_proj, ih ρ h.2, eval_congr_M_rnf hM ρ (e := e) h.2]

/-- A value telescope of a resolving term reads alike in two agreeing models. -/
theorem evalTele_congr_M_rnf {env : Env} {M M' : Name → List Nat → V} {φ : Name → Nat}
    (hM : AgreeOn env M M') {σ : Nat → V} :
    ∀ (n : Nat) (ρ : BVarIdx → V) {e : Expr}, RNF env e →
      evalTele M φ σ n ρ e = evalTele M' φ σ n ρ e
  | 0, _, _, _ => rfl
  | n + 1, ρ, .forallE A B, h => by
    simp only [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve, Bool.and_eq_true] at h
    simp only [evalTele]
    rw [eval_congr_M_rnf hM _ h.1]
    congr 1; funext a
    exact evalTele_congr_M_rnf hM n (push a ρ) h.2
  | n + 1, ρ, .bvar _, _ | n + 1, ρ, .fvar _ _, _ | n + 1, ρ, .sort _, _
  | n + 1, ρ, .const _ _, _ | n + 1, ρ, .app _ _, _ | n + 1, ρ, .lam _ _, _
  | n + 1, ρ, .letE _ _ _, _ | n + 1, ρ, .lit _, _ | n + 1, ρ, .proj _ _ _, _ => by
    simp only [evalTele]
    congr 1; funext _
    exact evalTele_congr_M_rnf hM n ρ (e := .bvar 0) (RNF.of_constsResolve rfl)

/-- **A λ-telescope applies along a fit** of a telescope of types. -/
theorem spineOk_lamTele : ∀ {n : Nat} (T : TeleS V n) {g : List V → V} {as : List V},
    TeleTy T → FitsS T as → SpineOk (lamTele T g) as
  | _, .nil, _, [], _, _ => trivial
  | _, .cons A T, g, a :: as, hT, h => by
    obtain ⟨ha, hfit⟩ := FitsS_cons.mp h
    obtain ⟨hA, hT'⟩ := TeleTy_cons.mp hT
    rw [lamTele_cons]
    exact ⟨appliesTo_lamV hA ha, by rw [app_lamV ha]; exact spineOk_lamTele (T a) (hT' a ha) hfit⟩

/-! ## 2. The calls at a field fit -/

section Call

variable {env : Env} {m : EnvModelS V env} {g : ClassGen} {rd : ClassRead} {K : Nat}
  {tys : Nat → Expr} {ψ : Name → Nat} {C : TgtClsS V} {hC : C.Ok m.M K}

/-- **Every `ih` call at a field fit fits its callee's telescope** (`genFam_callBack` at a fit of
the declared fields instead of a decoding: the call typing `genCallTy_fit`). -/
theorem genFam_callFit (H : GenSplitHyps m g rd K tys ψ C (genFamOf m.M g rd K tys ψ C hC))
    (hwf : ConLeche.EnvWF env) (hW : WhnfClaim env m.M ψ) (hI : InferClaim env m.M ψ)
    {c0 : Nat} {T S : Expr} (hT : ConLeche.classGenRecTy g c0 = some T)
    (hmot0 : g.nP + (ConLeche.ClassRead.motiveSlot ⟨g.slots, []⟩ c0).getD 0 < g.pre.length)
    (hinf : ConLeche.inferTypeCore .verified false env 0 T = .ok S) (hTf : T.hasFvar = false)
    (hWT : WellDenotedTy m.M ψ σ₀ ρ₀ T) {c j : Nat} (Rr : GenRuleRunS g rd K c j)
    {xs : List V} (hxs : FitsS (openTele m.M ψ ρ₀ σ₀ 0 g.pre) xs) {fs : List V}
    (hfs : FitsS (evalTele m.M ψ (setFs σ₀ 0 xs) (genCtorAt g rd c j).nF ρ₀
      (genCtorAt g rd c j).tyD) fs) :
    ∀ q ∈ genIhdS m.M ψ g rd xs c j fs, q.t < K ∧ ∀ bs, FitsS q.tele bs →
      FitsS ((genFamOf m.M g rd K tys ψ C hC).T q.t) (xs ++ q.is bs ++ [q.x bs]) := by
  intro q hq
  obtain ⟨ht, hcall⟩ := genCallTy_fit hwf hW hI H.hg hT hmot0 hinf hTf hWT Rr xs hxs fs hfs q hq
  refine ⟨ht, fun bs hbs => ?_⟩
  obtain ⟨hisl, hsp, hne⟩ := hcall bs hbs
  have hxl : xs.length = g.pre.length := FitsS.length_eq (T := openTele m.M ψ ρ₀ σ₀ 0 g.pre) hxs
  obtain ⟨ty, hty⟩ := genTyD (rd := rd) H.hg (H.htys q.t ht)
  obtain ⟨T', hT', hpre⟩ := H.motTy q.t ht
  have hm := genMot_mem H.hg (H.cls_lt q.t ht) hT' hpre hxs hty
  obtain ⟨hfit, hmaj⟩ := fitsS_of_mem_piTele_piV hm hsp hne hisl
  obtain ⟨hty', hsp'⟩ := genMajor_graded H.hg (H.htys q.t ht) (H.cls_lt q.t ht)
    (H.motPos q.t ht) (H.wd q.t ht) hxs hty hfit
  obtain ⟨hl, hids, heq⟩ := genCls_live (H.read q.t ht) hxl (H.guard q.t xs) hfit.length_eq
    hty' hsp'
  simp only [genCi] at heq
  rw [heq] at hmaj
  exact genFam_back H ht hxs hl hids hmaj

end Call

/-! ## 3. The rule's grading at the run -/

section Run

variable {envI envC : Env} {pp : BlockShape} {nb : Bool} {pos : NestState}
  {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}

set_option maxHeartbeats 1600000 in
-- the run at one rule unfolded, then `WD_classGenRule`'s five premises
/-- **`GenRuleInS.wd` at a run**: a new rule's right-hand side, instantiated, is graded in the
recursors' model. -/
theorem genRuleWd_run
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModelS V envC) (hoff : OffBase envC mC.M) (hg : ClassGenScoped R.g)
    (hnames : GenCtorNamesS R.g)
    {DB : LfpDatumS V} {Dc : Nat → LfpDatumS V} {mc : Nat → Nat} {cvc : Nat → ConstantVal}
    {hC : ∀ ψ, (genClsS mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length}
    (HH : ∀ ψ, GenSplitHyps mC R.g R.rd out.length (genRunTys out) ψ
      (genClsS mC.M ψ R.g R.rd DB Dc mc cvc)
      (genFamOf mC.M R.g R.rd out.length (genRunTys out) ψ _ (hC ψ)))
    (hidxL : ∀ c, c < out.length → ∀ j, j < (R.g.ctors.getD (genClsOf R.rd c) []).length →
      ∀ q ∈ (genCtorAt R.g R.rd c j).recs, ∀ (fvs ws bs idx : List Expr) (res : Expr),
      ConLeche.openPisAtFvars (genCtorAt R.g R.rd c j).nF (genCtorAt R.g R.rd c j).tyD
        R.g.pre.length = some (fvs, res) →
      ConLeche.targetPiDomsWith fvs (genCtorAt R.g R.rd c j).tyN = some ws →
      R.g.ihParts q.2.1 q.2.2 (ws.getD q.1 default)
        (R.g.pre.length + (genCtorAt R.g R.rd c j).nF) = some (bs, idx) →
      idx.length = (genCi R.g R.rd (genRecIdx R.rd q.2.1)).nIdx)
    (hdeclR : ∀ c, c < out.length → ∀ j, j < (R.g.ctors.getD (genClsOf R.rd c) []).length →
      RNF envC (genCtorAt R.g R.rd c j).tyD)
    {hS : ∀ ψ, (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC ψ).Split}
    (φ : Name → Nat) {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool}
    {rules : List RecRule} (hn : envC.find? n = none)
    (hf : (consBlockRecsT pp 0 out envC).find? n = some (.recInfo cv mI rP isK rules))
    {rl : RecRule} (hrl : rl ∈ rules) :
    ∀ us : List Level, us.length = cv.levelParams.length →
      WellDenoted (genRecMS mC.M (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC)
        hS out pp) φ σ₀ ρ₀ ((RecRule.rhs rl).instantiateLevelParams cv.levelParams us) := by
  obtain ⟨c, t, gty, hc, ht, hidx, htn, hci, hlps, -, hgty, hty, hok0⟩ := R.new_find hf hn
  obtain ⟨rfl, rfl, rfl, -, rfl⟩ : t.1 = cv ∧ pp.majorIdxAt c = mI ∧ pp.rulePrefixAt c = rP ∧
      recKExpected pp t.2.1 = isK ∧ generatedRules (pp.rulePrefixAt c) t.2.1 t.2.2 = rules := by
    injection hci with h1 h2 h3 h4 h5; exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm⟩
  obtain ⟨i, ctor, x, gen, -, -, hxi, -, -, -, -, hrr, -, hgen, -, ⟨RR⟩⟩ :=
    R.rule_at ht hrl
  obtain ⟨-, hnodup, -, hTf, -, hres, S, -, hinf, -⟩ := ConLeche.classConstOk_inv hok0
  have hnd : t.1.levelParams.Nodup := ConLeche.nodup_of_nameNodup hnodup
  have hxe : genCtorAt R.g R.rd c i = x := by
    show (R.g.ctors.getD (R.rd.recCls.getD c 0) []).getD i default = x
    rw [List.getD_eq_getElem?_getD, hxi]; rfl
  have hj : i < (R.g.ctors.getD (genClsOf R.rd c) []).length :=
    (List.getElem?_eq_some_iff.mp hxi).1
  have Rr := genRuleRunS_of_run R hnames hc hj (hidxL c hc i hj)
  obtain ⟨s, hslot⟩ := Rr.slot
  have hag : AgreeOn envC mC.M (genRecMS mC.M (genGmS mC.M R.g R.rd out.length (genRunTys out)
      DB Dc mc cvc hC) hS out pp) := agreeOn_recConsM (genRun_names_fresh R)
  have htc : genRunTys out c = t.1.type := by
    simp [genRunTys, List.getD_eq_getElem?_getD, ht]
  have hgty' : ConLeche.classGenRecTy R.g (genClsOf R.rd c) = some (genRunTys out c) := by
    rw [htc, hty]; exact hgty
  obtain ⟨s', hs', hsl'⟩ := genRun_motive R (c := c) (by simpa [ConLeche.tgtRs] using hc)
  have hmot0 : R.g.nP + (ConLeche.ClassRead.motiveSlot ⟨R.g.slots, []⟩ (genClsOf R.rd c)).getD 0
      < R.g.pre.length := by
    have hpl := genRun_pre_length R hg
    show R.g.nP + (ConLeche.ClassRead.motiveSlot ⟨R.rd.slots, []⟩ (genClsOf R.rd c)).getD 0
      < R.pre.length
    rw [hs', hpl]; exact Nat.add_lt_add_left hsl' _
  have hinf' : ConLeche.inferTypeCore .verified false envC 0 (genRunTys out c) = .ok S := by
    rw [htc]; exact hinf
  have hTf' : (genRunTys out c).hasFvar = false := by rw [htc]; exact hTf
  have hres' : (genRunTys out c).constsResolve envC = true := by rw [htc]; exact hres
  have hgen' : ConLeche.classGenRule R.g (ConLeche.classRecOf R.rd.recCls R.cvGs)
      (t.1.levelParams.map .param) (genClsOf R.rd c) (genCtorAt R.g R.rd c i) = some gen := by
    rw [hxe]; exact hgen
  have hpreR := genRun_pre_rnf R hc
  have hihdR := genRun_ihdRNF R hg hnames hc i
  intro us hus
  rw [hrr, WD_instLevels_assign hus RR.hlp ρ₀]
  generalize hψ : Level.assign t.1.levelParams (us.map (Level.eval φ)) = ψ
  obtain ⟨hW, hI⟩ : WhnfClaim envC mC.M ψ ∧ InferClaim envC mC.M ψ :=
    ⟨(checkSound mC hoff ψ).2.1, (checkSound mC hoff ψ).2.2.2.1⟩
  have H := HH ψ
  have hWT : WellDenotedTy mC.M ψ σ₀ ρ₀ (genRunTys out c) := H.wd c hc
  -- the stored type at the recursors' model
  have hWT' : WellDenotedTy (genRecMS mC.M (genGmS mC.M R.g R.rd out.length (genRunTys out) DB
      Dc mc cvc hC) hS out pp) ψ σ₀ ρ₀ (genRunTys out c) :=
    ⟨(WD_congr_M hag ρ₀ hres').mp hWT.1, by rw [← eval_congr_M hag ρ₀ hres']; exact hWT.2⟩
  obtain ⟨ifs, maj, hmaj, -, hTeq, -, -⟩ := ConLeche.classGenRecTy_spec hg hgty'
  have hok := closeOk_classGenRecTy hg hmaj hmot0
  rw [hTeq] at hWT'
  have hWO := wdOpen_of_WDTy_closeTelescope ρ₀ _ _ σ₀ 0 hok hWT'
  rw [List.append_assoc, wdOpen_append] at hWO
  -- the fits at the two models
  have hpreEq : ∀ σ, openTele mC.M ψ ρ₀ σ 0 R.g.pre = openTele (genRecMS mC.M
      (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC) hS out pp) ψ ρ₀ σ 0
      R.g.pre := fun σ => openTele_congr_M_rnf hag ρ₀ _ σ 0 hpreR
  have htyDEq : ∀ σ, evalTele mC.M ψ σ (genCtorAt R.g R.rd c i).nF ρ₀
      (genCtorAt R.g R.rd c i).tyD = evalTele (genRecMS mC.M (genGmS mC.M R.g R.rd out.length
        (genRunTys out) DB Dc mc cvc hC) hS out pp) ψ σ (genCtorAt R.g R.rd c i).nF ρ₀
      (genCtorAt R.g R.rd c i).tyD := fun σ => evalTele_congr_M_rnf hag _ ρ₀ (hdeclR c hc i hj)
  refine WD_classGenRule hg hslot rfl Rr.mem rfl Rr.find hgen'
    (fun q hq => (Rr.callee q hq).1)
    (fun t' => ((genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC ψ).fam
      (hS ψ)).leaf t') ?_ hWO ?_ ?_
  · -- the callees are the family's leaves
    intro t' r hr
    obtain ⟨hrm, hri⟩ := classRecOf_idx R hr
    show genRecM mC.M (out.map (·.1.name)) (recLps pp) (fun n => (out.map (·.1.name)).idxOf n)
      (fun ψ => (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC ψ).fam (hS ψ))
      r _ = _
    rw [genRecM_leaf hrm, hri, ← hlps, List.map_map]
    have hv : (t.1.levelParams.map (Level.eval ψ ∘ Level.param)) = us.map (Level.eval φ) := by
      show t.1.levelParams.map (fun p => ψ p) = _
      rw [← hψ]
      exact map_assign_self hnd (by simpa using hus)
    rw [hv, hψ]
  · -- the `ih` binders, graded at the constructors' model and carried over
    intro xs fs hxs hfs l q fvs ws bs idx res hq hop hws hip
    rw [← hpreEq] at hxs
    rw [← htyDEq] at hfs
    have h := genIhTy_graded mC.wf hW hI hg hgty' hmot0 hinf' hTf' hWT hslot Rr.mem rfl Rr.find
      hgen' xs fs hxs hfs l q fvs ws bs idx res hq hop hws hip
    have hqm : q ∈ (genCtorAt R.g R.rd c i).recs := List.mem_of_getElem? hq
    obtain ⟨hb, hix, hfx⟩ := hihdR q hqm
    simp only [hop, hws, hip, Option.map_some, Option.getD_some] at hb hix hfx
    have hrnf : RNF envC (ConLeche.closeTelescope (bs.map R.g.binder)
        (R.g.pre.length + (genCtorAt R.g R.rd c i).nF)
        (Expr.mkAppN (R.g.motVar q.2.1) (idx ++ [Expr.mkAppN (fvs.getD q.1 default) bs]))) := by
      refine RNF.closeTelescope_of _ _ _ hb ((RNF.mkAppN _ _).mpr ⟨?_, fun a ha => ?_⟩)
      · simp only [ConLeche.ClassGen.motVar, ConLeche.ClassGen.slotVar]; exact RNF.fvar _ _
      · rcases List.mem_append.mp ha with ha | ha
        · exact hix a ha
        · rw [List.mem_singleton.mp ha]; exact hfx
    exact ⟨(WD_congr_M_rnf hag ρ₀ hrnf).mp h.1, by rw [← eval_congr_M_rnf hag ρ₀ hrnf]; exact h.2⟩
  · -- every call: the callee's leaf applied, spine-ok, in the callee's motive
    intro xs fs hxs hfs q hq bs hbs
    rw [← hpreEq] at hxs
    rw [← htyDEq] at hfs
    rw [genIhdS_congr hag hihdR ψ xs fs] at hq
    obtain ⟨ht', hfit⟩ := genFam_callFit H mC.wf hW hI hgty' hmot0 hinf' hTf' hWT Rr hxs hfs q hq
    have hF := hfit bs hbs
    have hxl : xs.length = R.g.pre.length := FitsS.length_eq (T := openTele mC.M ψ ρ₀ σ₀ 0 R.g.pre) hxs
    obtain ⟨hmem, -⟩ := RecFamS.leaf_app_mem ((genGmS mC.M R.g R.rd out.length (genRunTys out)
      DB Dc mc cvc hC ψ).fam (hS ψ)) ht' (ps := xs ++ q.is bs) hF
    have hB : ((genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC ψ).fam
        (hS ψ)).B q.t (xs ++ q.is bs ++ [q.x bs]) =
        appList (xs.getD (genMotPos R.g (genClsOf R.rd q.t)) empty) (q.is bs ++ [q.x bs]) := by
      show GenFamS.B (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC ψ) q.t _ = _
      simp only [GenFamS.B, List.dropLast_concat, List.getLastD_concat]
      have hrP : (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC ψ).rP =
          xs.length := hxl.symm
      rw [hrP, List.take_left, List.drop_left]
      rfl
    rw [hB] at hmem
    refine ⟨?_, hmem⟩
    obtain ⟨ifs', maj', -, hifl', hst, -, -⟩ := evalTele_classGenRecTy (M := mC.M) (φ := ψ) hg
      (H.htys q.t ht') (H.motPos q.t ht') σ₀ ρ₀
    have hTT := teleTy_of_WD (M := mC.M) (φ := ψ) (σ := σ₀) _ hst (H.wd q.t ht').1
    exact spineOk_of_mem _ (RecFamS.leaf_mem (D := (genGmS mC.M R.g R.rd out.length (genRunTys out)
      DB Dc mc cvc hC ψ).fam (hS ψ)) ht') hTT hF

/-- **The fired constructor's fields fit the rule's declared fields at the recursor's prefix**
(where the parameters agree off the point): the rule frame's field row. -/
@[expose] def GenFieldsFitS (M' : Name → List Nat → V) (env₃ : Env) (g : ClassGen)
    (rd : ClassRead) (φ : Name → Nat) (cv : ConstantVal) (mI rP : Nat) (rl : RecRule)
    (c : Nat) : Prop :=
  RuleSpineS env₃ M' φ cv mI rP rl fun us usj xs ys cnP =>
    ParamsAgreeS M' φ cv us rl usj xs ys cnP mI rP →
    ∀ j, (g.ctors.getD (genClsOf rd c) [])[j]? = some (genCtorAt g rd c j) →
      RecRule.ctor rl = (genCtorAt g rd c j).cv.name →
      FitsS (evalTele M' (Level.assign cv.levelParams (lv φ us)) (setFs σ₀ 0 (xs.take rP))
        (genCtorAt g rd c j).nF ρ₀ (genCtorAt g rd c j).tyD) (ys.drop cnP)

set_option maxHeartbeats 1600000 in
-- the run at one rule unfolded, then the rule's λ-telescope read at the spine
/-- **`GenRuleInS.ok` at a run**: the reduct's application clauses, from the rule's grading
(`genRuleWd_run`: its λ-telescope is one of types) and the fit of the prefix and the fields
(`GenFieldsFitS`). -/
theorem genRuleOk_run
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModelS V envC) (hoff : OffBase envC mC.M) (hg : ClassGenScoped R.g)
    (hnames : GenCtorNamesS R.g)
    {DB : LfpDatumS V} {Dc : Nat → LfpDatumS V} {mc : Nat → Nat} {cvc : Nat → ConstantVal}
    {hC : ∀ ψ, (genClsS mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length}
    (HH : ∀ ψ, GenSplitHyps mC R.g R.rd out.length (genRunTys out) ψ
      (genClsS mC.M ψ R.g R.rd DB Dc mc cvc)
      (genFamOf mC.M R.g R.rd out.length (genRunTys out) ψ _ (hC ψ)))
    (hidxL : ∀ c, c < out.length → ∀ j, j < (R.g.ctors.getD (genClsOf R.rd c) []).length →
      ∀ q ∈ (genCtorAt R.g R.rd c j).recs, ∀ (fvs ws bs idx : List Expr) (res : Expr),
      ConLeche.openPisAtFvars (genCtorAt R.g R.rd c j).nF (genCtorAt R.g R.rd c j).tyD
        R.g.pre.length = some (fvs, res) →
      ConLeche.targetPiDomsWith fvs (genCtorAt R.g R.rd c j).tyN = some ws →
      R.g.ihParts q.2.1 q.2.2 (ws.getD q.1 default)
        (R.g.pre.length + (genCtorAt R.g R.rd c j).nF) = some (bs, idx) →
      idx.length = (genCi R.g R.rd (genRecIdx R.rd q.2.1)).nIdx)
    (hdeclR : ∀ c, c < out.length → ∀ j, j < (R.g.ctors.getD (genClsOf R.rd c) []).length →
      RNF envC (genCtorAt R.g R.rd c j).tyD)
    {hS : ∀ ψ, (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC ψ).Split}
    (φ : Name → Nat) {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool}
    {rules : List RecRule} (hn : envC.find? n = none)
    (hf : (consBlockRecsT pp 0 out envC).find? n = some (.recInfo cv mI rP isK rules))
    {rl : RecRule} (hrl : rl ∈ rules)
    (hfld : GenFieldsFitS (genRecMS mC.M (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc
      cvc hC) hS out pp) (consBlockRecsT pp 0 out envC) R.g R.rd φ cv mI rP rl
      ((out.map (·.1.name)).idxOf n)) :
    GenRuleOkS (genRecMS mC.M (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC)
      hS out pp) (consBlockRecsT pp 0 out envC) φ cv mI rP rl := by
  have hwdAll := genRuleWd_run (hS := hS) R mC hoff hg hnames HH hidxL hdeclR φ hn hf hrl
  obtain ⟨c, t, gty, hc, ht, hidx, htn, hci, hlps, -, hgty, hty, hok0⟩ := R.new_find hf hn
  obtain ⟨rfl, rfl, rfl, -, rfl⟩ : t.1 = cv ∧ pp.majorIdxAt c = mI ∧ pp.rulePrefixAt c = rP ∧
      recKExpected pp t.2.1 = isK ∧ generatedRules (pp.rulePrefixAt c) t.2.1 t.2.2 = rules := by
    injection hci with h1 h2 h3 h4 h5; exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm⟩
  rw [hidx] at hfld
  obtain ⟨i, ctor, x, gen, -, -, hxi, hxcv, -, hrc, -, hrr, -, hgen, -, ⟨RR⟩⟩ :=
    R.rule_at ht hrl
  obtain ⟨hrP, hmI⟩ := R.prefix_eq hg hc
  obtain ⟨-, -, -, -, hlpd, -, -⟩ := ConLeche.classConstOk_inv hok0
  have hxe : genCtorAt R.g R.rd c i = x := by
    show (R.g.ctors.getD (R.rd.recCls.getD c 0) []).getD i default = x
    rw [List.getD_eq_getElem?_getD, hxi]; rfl
  have hxi' : (R.g.ctors.getD (genClsOf R.rd c) [])[i]? = some (genCtorAt R.g R.rd c i) := by
    rw [hxe]; exact hxi
  have hxm : genCtorAt R.g R.rd c i ∈ R.g.ctors.getD (genClsOf R.rd c) [] :=
    List.mem_of_getElem? hxi'
  have hgen' : ConLeche.classGenRule R.g (ConLeche.classRecOf R.rd.recCls R.cvGs)
      (t.1.levelParams.map .param) (genClsOf R.rd c) (genCtorAt R.g R.rd c i) = some gen := by
    rw [hxe]; exact hgen
  obtain ⟨fvs, res, body, hop, hfl, hgenE, hok⟩ := classGenRule_closeOk hg hxm hgen'
  have htc : genRunTys out c = t.1.type := by
    simp [genRunTys, List.getD_eq_getElem?_getD, ht]
  have hgty' : ConLeche.classGenRecTy R.g (genClsOf R.rd c) = some (genRunTys out c) := by
    rw [htc, hty]; exact hgty
  obtain ⟨s', hs', hsl'⟩ := genRun_motive R (c := c) (by simpa [ConLeche.tgtRs] using hc)
  have hmot0 : R.g.nP + (ConLeche.ClassRead.motiveSlot ⟨R.g.slots, []⟩ (genClsOf R.rd c)).getD 0
      < R.g.pre.length := by
    have hpl := genRun_pre_length R hg
    show R.g.nP + (ConLeche.ClassRead.motiveSlot ⟨R.rd.slots, []⟩ (genClsOf R.rd c)).getD 0
      < R.pre.length
    rw [hs', hpl]; exact Nat.add_lt_add_left hsl' _
  intro us hus cvj cnP cnF iT hfj usj xs ys hxl hyl husj hsub hsp hpin hfit hfitj hpa
  generalize hM' : genRecMS mC.M (genGmS mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC)
    hS out pp = M' at *
  -- the rule's value: a λ-telescope of types
  have hwd := hwdAll us hus
  rw [hrr, WD_instLevels_assign hus RR.hlp ρ₀] at hwd
  show SpineOk (eval M' φ σ₀ ρ₀ ((RecRule.rhs rl).instantiateLevelParams t.1.levelParams us)) _
  rw [hrr, eval_instLevels_assign hus RR.hlp ρ₀]
  generalize hψ : Level.assign t.1.levelParams (us.map (Level.eval φ)) = ψ at hwd ⊢
  rw [hgenE] at hwd ⊢
  rw [eval_closeLams ρ₀ _ σ₀ 0 body hok]
  have hTT := teleTy_of_wdOpen _ ((WD_closeLams ρ₀ body _ σ₀ 0 hok).mp hwd)
  refine spineOk_lamTele _ hTT ?_
  -- the prefix and the fields fit
  have hpreL : (xs.take (pp.rulePrefixAt c)).length = R.g.pre.length := by
    rw [List.length_take, hxl, hmI, hrP]; omega
  have hfit' : FitsS (evalTele M' ψ σ₀ (genNT R.g R.rd c + 1) ρ₀ (genRunTys out c))
      (xs ++ [ctorApp M' φ rl usj ys]) := by
    have h := hfit
    simp only [teleS] at h
    rw [evalTele_instLevels_assign hus _ ρ₀ hlpd, hmI] at h
    rw [htc, ← hψ]; exact h
  obtain ⟨ifs, maj, -, hifl, -, hheq, -⟩ := evalTele_classGenRecTy (M := M') (φ := ψ) hg hgty'
    hmot0 σ₀ ρ₀
  have hfo := (FitsS_of_heq (by simp [hifl]; omega) hheq _).mp hfit'
  rw [List.append_assoc, ← List.take_append_drop (pp.rulePrefixAt c) xs, List.append_assoc] at hfo
  have hxs := ((FitsS_openTele_append ρ₀ R.g.pre _ σ₀ 0 hpreL).mp hfo).1
  have hfs := hfld us hus cvj cnP cnF iT hfj usj xs ys hxl hyl husj hsub hsp hpin hfit hfitj hpa i
    hxi' (by rw [hxe, hxcv, hrc])
  rw [hψ] at hfs
  refine (FitsS_openTele_append ρ₀ R.g.pre _ σ₀ 0 hpreL).mpr ⟨hxs, ?_⟩
  have hnPl : R.g.nP ≤ R.g.pre.length := by
    rw [(ConLeche.ClassGen.prefixBinders_scoped hg hg.pre).1]; omega
  have hb : Expr.fvarsBelow R.g.pre.length (genCtorAt R.g R.rd c i).tyD :=
    ConLeche.Expr.fvarsBelow_mono hnPl (hg.tyD _ _ hxm).1.fvarsBelow
  obtain ⟨-, hheq2, -⟩ := openTele_openPisAtFvars (M := M') (φ := ψ) ρ₀ _
    (setFs σ₀ 0 (xs.take (pp.rulePrefixAt c))) hop hb
  rw [Nat.zero_add]
  exact (FitsS_of_heq (by simp [hfl]) hheq2 _).mpr hfs

end Run

end ConLeche.Model
