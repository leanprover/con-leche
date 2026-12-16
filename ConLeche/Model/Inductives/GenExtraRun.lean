module

public import ConLeche.Model.Inductives.GenRuleWdRun
import ConLeche.Verify.Inductives.ClassGenReadFacts
import ConLeche.Verify.Deep
import ConLeche.Verify.Leaves
import ConLeche.Verify.InferLeaves
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.IndFrame
import ConLeche.Model.Inductives.NestPosOut
import ConLeche.Verify.Inductives.NestCallSyn

public section

/-!
# The extra rows of a new rule, at the run (task NOTERM, L5 Gen bulk, phase 3)

`GenRuleIn` fields (`GenRecStageRun.lean`) discharged from the run:

* `genRun_pinDs` — the `pinDs` row: every parameter expression of a recursor's class is graded
  at every fitting prefix.  The stored recursor type is inferred at the constructors'
  environment (`classConstOk`); opened to its major domain (erasure-equal to
  `I lvls (ds ++ ifs)`), the domain is inferred at its depth (`infer_openPis_dom`), hence every
  argument of it (`infer_mkAppN_arg`); a parameter expression names only the block's parameters,
  whose openers the prefix fit places (`FitsS_openTele_mem`) and the stored type's grading
  grades (`wdOpen_dom_at`); the inference claim (`checkSound`) grades it, erasure carries the
  grading to `d`, and the recursors' model agrees with the constructors' on it
  (`WD_congr_M_rnf`).

The kit: `erasedEq_mkAppN_args`, `infer_mkAppN_arg`, `frame_mkAppN_arg`, `leaves_mkAppN_arg`.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule ClassGen ClassRead
  ClassCtor TargetMajor BlockShape NestState GenRecRun ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. The kit -/

/-- An expression erasure-equal to an application spine is one, its arguments erasure-equal
one by one. -/
theorem erasedEq_mkAppN_args :
    ∀ (as : List Expr) {e f : Expr}, Expr.ErasedEq e (Expr.mkAppN f as) →
      ∃ f' as', e = Expr.mkAppN f' as' ∧ Expr.ErasedEq f' f ∧ as'.length = as.length ∧
        ∀ i, i < as.length → Expr.ErasedEq (as'.getD i default) (as.getD i default)
  | [], e, f, he => ⟨e, [], rfl, he, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | a :: as, e, f, he => by
    obtain ⟨g, as', rfl, hg, hl, hargs⟩ := erasedEq_mkAppN_args as (f := .app f a) he
    match g, hg with
    | .app f' a', hg =>
      refine ⟨f', a' :: as', rfl, hg.1, by simp [hl], fun i hi => ?_⟩
      cases i with
      | zero => exact hg.2
      | succ i => exact hargs i (by simpa using hi)

/-- **An inferred application spine infers every argument.** -/
theorem infer_mkAppN_arg {env : Env} {d : Nat} :
    ∀ (as : List Expr) {f t : Expr},
      ConLeche.inferTypeCore .verified false env d (Expr.mkAppN f as) = .ok t →
      ∀ i, i < as.length → ∃ ta,
        ConLeche.inferTypeCore .verified false env d (as.getD i default) = .ok ta
  | [], _, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | a :: as, f, t, h, i, hi => by
    cases i with
    | zero =>
      obtain ⟨tfa, hfa⟩ := ConLeche.inferTypeCore_mkAppN_fn_inv as (f := .app f a) h
      obtain ⟨-, -, -, -, -, -, ta, hta, -⟩ := ConLeche.inferTypeCore_app_inv' hfa
      exact ⟨ta, hta⟩
    | succ i => exact infer_mkAppN_arg as (f := .app f a) h i (by simpa using hi)

/-- **A framed application spine frames its head and every argument.** -/
theorem frame_mkAppN_arg {d : Nat} :
    ∀ (as : List Expr) {f : Expr}, Frame d (Expr.mkAppN f as) →
      Frame d f ∧ ∀ i, i < as.length → Frame d (as.getD i default)
  | [], _, h => ⟨h, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | a :: as, f, h => by
    obtain ⟨hfa, hargs⟩ := frame_mkAppN_arg as (f := .app f a) h
    obtain ⟨hf, ha⟩ := Rules.Frame.app hfa
    refine ⟨hf, fun i hi => ?_⟩
    cases i with
    | zero => exact ha
    | succ i => exact hargs i (by simpa using hi)

/-- **Every leaf of an argument of a spine is a leaf of the spine.** -/
theorem leaves_mkAppN_arg :
    ∀ (as : List Expr) {f : Expr},
      (∀ l ∈ f.fvarLeaves, l ∈ (Expr.mkAppN f as).fvarLeaves) ∧
      ∀ i, i < as.length → ∀ l ∈ (as.getD i default).fvarLeaves,
        l ∈ (Expr.mkAppN f as).fvarLeaves
  | [], _ => ⟨fun _ h => h, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | a :: as, f => by
    obtain ⟨hfa, hargs⟩ := leaves_mkAppN_arg as (f := .app f a)
    refine ⟨fun l hl => hfa l (by simp only [Expr.fvarLeaves]; exact List.mem_append_left _ hl),
      fun i hi => ?_⟩
    cases i with
    | zero => intro l hl; exact hfa l (by simp only [Expr.fvarLeaves]; exact List.mem_append_right _ hl)
    | succ i => exact hargs i (by simpa using hi)

/-! ## 2. The class parameters' grading at the run -/

section Run

variable {envI envC : Env} {pp : BlockShape} {nb : Bool} {pos : NestState}
  {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}

set_option maxHeartbeats 1600000 in
-- the run at one recursor unfolded, then the stored type's inference opened to its major
/-- **`GenRuleIn.pinDs` at a run**: every parameter expression of the recursor's class is
graded in the recursors' model at every fitting prefix (the stored type's inference). -/
theorem genRun_pinDs
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModel V envC) (hoff : OffBase envC mC.M) (hg : ClassGenScoped R.g)
    {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat} {cvc : Nat → ConstantVal}
    {hC : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length}
    {hCdef : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Def R.g.pre.length out.length}
    {hS : ∀ ψ, (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC hCdef ψ).Split}
    (φ : Name → Nat) {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool}
    {rules : List RecRule} (hn : envC.find? n = none)
    (hf : (consBlockRecsT pp 0 out envC).find? n = some (.recInfo cv mI rP isK rules)) :
    (R.g.cls.getD (R.rd.recCls.getD ((out.map (·.1.name)).idxOf n) 0) default).member = none →
    GenPinDs (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out) DB Dc mc cvc hC
        hCdef) hS out pp) φ cv rP
      (R.g.cls.getD (R.rd.recCls.getD ((out.map (·.1.name)).idxOf n) 0) default) := by
  intro _
  obtain ⟨c, t, gty, hc, ht, hidx, -, hci, -, -, hgty, hty, hok0⟩ := R.new_find hf hn
  obtain ⟨rfl, -, rfl, -, -⟩ : t.1 = cv ∧ pp.majorIdxAt c = mI ∧ pp.rulePrefixAt c = rP ∧
      recKExpected pp t.2.1 = isK ∧ generatedRules (pp.rulePrefixAt c) t.2.1 t.2.2 = rules := by
    injection hci with h1 h2 h3 h4 h5; exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm⟩
  rw [hidx]
  obtain ⟨-, -, -, hTf, hlpd, hres, S, -, hinf, -⟩ := ConLeche.classConstOk_inv hok0
  have hrP : pp.rulePrefixAt c = R.g.pre.length := (R.prefix_eq hg hc).1
  have hag : AgreeOn envC mC.M (genRecMS mC.M (genGm mC.M R.g R.rd out.length (genRunTys out)
      DB Dc mc cvc hC hCdef) hS out pp) := agreeOn_recConsM (genRun_names_fresh R)
  -- the stored type, its shape
  have hgty' : ConLeche.classGenRecTy R.g (R.rd.recCls.getD c 0) = some t.1.type := by rw [hty]; exact hgty
  obtain ⟨s', hs', hsl'⟩ := genRun_motive R (c := c) (by simpa [ConLeche.tgtRs] using hc)
  have hmot0 : R.g.nP + (ConLeche.ClassRead.motiveSlot ⟨R.g.slots, []⟩ (R.rd.recCls.getD c 0)).getD 0
      < R.g.pre.length := by
    have hpl := genRun_pre_length R hg
    show R.g.nP + (ConLeche.ClassRead.motiveSlot ⟨R.rd.slots, []⟩ (genClsOf R.rd c)).getD 0
      < R.pre.length
    rw [hs', hpl]; exact Nat.add_lt_add_left hsl' _
  obtain ⟨ifs, maj, hmaj, hifl, hTeq, hnds, hbody⟩ := ConLeche.classGenRecTy_spec hg hgty'
  have hok := closeOk_classGenRecTy hg hmaj hmot0
  obtain ⟨tyM, bodyM, -, -, hmajE⟩ := ConLeche.ClassGen.major_inv hmaj
  obtain ⟨hpl, hpreS⟩ := ConLeche.ClassGen.prefixBinders_scoped hg hg.pre
  have hpreR := genRun_pre_rnf R hc
  -- the stored type's opened telescope
  have hTb : t.1.type.looseBVarsBounded 0 = true := by
    rw [hTeq]; exact ConLeche.closeTelescope_bounded _ 0 _ hnds hbody
  have hTScB : ScB 0 t.1.type := ⟨Expr.WScoped.of_not_hasFvar hTf, hTb⟩
  obtain ⟨xsO, restO, hopT, -, hdomT⟩ := open_of_erasedEq_closeTelescope
    (R.g.pre ++ ifs.map R.g.binder ++ [maj]) 0 _ t.1.type hnds hbody
    (by rw [hTeq]; exact Expr.ErasedEq.rfl _)
  obtain ⟨hxsOl, hxsO, -⟩ := ScB.openPis hopT hTScB
  have hTleaves : t.1.type.fvarLeaves = [] := Expr.fvarLeaves_eq_nil_of_not_hasFvar hTf
  -- the major domain, inferred at its depth
  have hkn : R.g.pre.length + ifs.length < (R.g.pre ++ ifs.map R.g.binder ++ [maj]).length := by
    simp
  have hkO : R.g.pre.length + ifs.length < xsO.length := by rw [hxsOl]; exact hkn
  obtain ⟨t1, -, hinf1, -⟩ := infer_openPis_dom _ hopT hinf (R.g.pre.length + ifs.length) hkn
  rw [Nat.zero_add] at hinf1
  have hdomk : Expr.ErasedEq (xsO.getD (R.g.pre.length + ifs.length) default).fvarTypeD maj := by
    refine hdomT (R.g.pre.length + ifs.length) _ _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkO]; rfl) ?_
    simp
  have hScO : ∀ j, j < xsO.length → ScB j (xsO.getD j default).fvarTypeD := by
    intro j hj
    obtain ⟨ty, hye, hty⟩ := hxsO j _ (List.getElem?_eq_getElem hj)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hye]
    simpa [Expr.fvarTypeD] using hty
  have hdomO : ∀ j, j < R.g.pre.length →
      Expr.ErasedEq (xsO.getD j default).fvarTypeD (R.g.pre.getD j default) := by
    intro j hj
    have hjO : j < xsO.length := by rw [hxsOl]; simp; omega
    refine hdomT j _ _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjO]; rfl) ?_
    rw [List.append_assoc, List.getElem?_append_left hj, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj]; rfl
  rw [hmajE] at hdomk
  obtain ⟨H', args', hdomE, -, hargl, hargE⟩ := erasedEq_mkAppN_args _ hdomk
  -- the frame of the major domain
  have hdomS := hScO _ hkO
  have hFdom : Frame (R.g.pre.length + ifs.length)
      (xsO.getD (R.g.pre.length + ifs.length) default).fvarTypeD := by
    refine ⟨hdomS.1, hdomS.2, fun lf hlf => ?_⟩
    rcases openPis_dom_leaf hopT hkO hlf with h | ⟨j, hj, rfl⟩
    · rw [hTleaves] at h; exact nomatch h
    · exact (hScO j hj).2
  -- the leaves of the major domain are openers
  have hleafO : ∀ lf ∈ (xsO.getD (R.g.pre.length + ifs.length) default).fvarTypeD.fvarLeaves,
      ∃ j, j < xsO.length ∧ lf = (j, (xsO.getD j default).fvarTypeD) := by
    intro lf hlf
    rcases openPis_dom_leaf hopT hkO hlf with h | ⟨j, hj, rfl⟩
    · rw [hTleaves] at h; exact nomatch h
    · exact ⟨j, hj, by rw [Nat.zero_add]⟩
  rw [hdomE] at hinf1 hFdom hleafO
  -- the point of view of a use
  intro us hus zs hzl hzfit d hd
  have hdS : ScB R.g.nP d := hg.ds _ d hd
  obtain ⟨i, hi, hdi⟩ := List.getElem_of_mem hd
  have hiA : i < ((R.g.cls.getD (R.rd.recCls.getD c 0) default).ds ++ ifs).length := by
    rw [List.length_append]; omega
  have hargi : Expr.ErasedEq (args'.getD i default) d := by
    have := hargE i hiA
    rwa [List.getD_eq_getElem?_getD (l := (R.g.cls.getD (R.rd.recCls.getD c 0) default).ds ++ ifs),
      List.getElem?_append_left hi, List.getElem?_eq_getElem hi, Option.getD_some, hdi] at this
  have hiA' : i < args'.length := by rw [hargl]; exact hiA
  obtain ⟨ta, hta⟩ := infer_mkAppN_arg args' hinf1 i hiA'
  have hFa := (frame_mkAppN_arg args' hFdom).2 i hiA'
  have hLa := (leaves_mkAppN_arg args' (f := H')).2 i hiA'
  have hfbA : Expr.fvarsBelow R.g.nP (args'.getD i default) :=
    fvarsBelow_of_erasedEq hargi hdS.1.fvarsBelow
  -- the level assignment of the use, the claims there
  generalize hψ : Level.assign t.1.levelParams (lv φ us) = ψ
  have hI : InferClaim envC mC.M ψ := (checkSound mC hoff ψ).2.2.2.1
  obtain ⟨hW, hD⟩ : WhnfClaim envC mC.M ψ ∧ DefEqClaim envC mC.M ψ :=
    ⟨(checkSound mC hoff ψ).2.1, (checkSound mC hoff ψ).2.2.1⟩
  -- the prefix fit at the constructors' model
  have hzl' : zs.length = R.g.pre.length := by rw [hzl, hrP]
  have hok' : CloseOk ConLeche.closeTelescope 0 (R.g.pre ++ (ifs.map R.g.binder ++ [maj]))
      (Expr.mkAppN (R.g.motVar (R.rd.recCls.getD c 0))
        (ifs ++ [.fvar (R.g.pre.length + ifs.length) maj])) := by
    rw [← List.append_assoc]; exact hok
  have hzfit' : FitsS (openTele mC.M ψ ρ₀ σ₀ 0 R.g.pre) zs := by
    have h := hzfit
    simp only [teleS] at h
    rw [evalTele_instLevels_assign hus _ ρ₀ hlpd, hψ, hTeq, hrP, List.append_assoc,
      evalTele_closeTelescope_prefix ρ₀ hok'] at h
    rw [openTele_congr_M_rnf hag ρ₀ _ σ₀ 0 hpreR]
    exact h
  -- the prefix's grading
  have hWT : WellDenotedTy mC.M ψ σ₀ ρ₀ t.1.type := classConstOk_wdTy mC.wf hW hD hI hok0
  rw [hTeq] at hWT
  have hWO := wdOpen_of_WDTy_closeTelescope ρ₀ _ _ σ₀ 0 hok hWT
  rw [List.append_assoc, wdOpen_append] at hWO
  -- the argument's leaves are placed at the prefix's values
  have hσok : FvarsOk mC.M ψ (setFs σ₀ 0 zs) (args'.getD i default) := by
    intro lf hlf
    obtain ⟨j, hj, rfl⟩ := hleafO lf (hLa lf hlf)
    have hjP : j < R.g.nP := fvarLeaves_lt_of_fvarsBelow hfbA hFa.1 _ hlf
    have hjp : j < R.g.pre.length := by rw [hpl]; omega
    have hE := hdomO j hjp
    have hsj := hpreS j _ (List.getElem?_eq_getElem hjp)
    rw [← getD_of_lt default hjp] at hsj
    rw [WDTy_erasedEq _ hE, eval_erasedEq _ hE]
    refine ⟨?_, ?_⟩
    · have hmem := FitsS_openTele_mem ρ₀ R.g.pre (fun k b hb => by
          have := (hpreS k b hb).1.fvarsBelow; simpa using this) hzfit' j
        (zs.getD j empty) (R.g.pre.getD j default)
        (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl)
        (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjp]; rfl)
      have hv : setFs σ₀ 0 zs j = zs.getD j empty := by
        have := setFs_at zs (σ := σ₀) (i := 0) (k := j) (by omega)
        rwa [Nat.zero_add] at this
      rw [hv]; exact hmem
    · have h := wdOpen_dom_at hWO hjp (FitsS_openTele_take ρ₀ hzfit' j)
      have hag' : ∀ l, l < j → setFs σ₀ 0 (zs.take j) l = setFs σ₀ 0 zs l :=
        fun l hl => setFs_take_agree_at (by omega)
      exact ⟨(WD_congr_σ hag' ρ₀ hsj.1.fvarsBelow).mp h.1,
        by rw [← eval_congr_σ hag' ρ₀ hsj.1.fvarsBelow]; exact h.2⟩
  -- the claim, then erasure, then the recursors' model
  have hwd := (hI hta hFa (setFs σ₀ 0 zs) hσok).1
  rw [WD_erasedEq _ hargi] at hwd
  have hRd : RNF envC d := by
    have hR : RNF envC t.1.type := RNF.of_constsResolve hres
    rw [hTeq] at hR
    have hmR := (RNF.closeTelescope _ _ _ hR).1 maj (by simp)
    rw [hmajE] at hmR
    exact ((RNF.mkAppN _ _).mp hmR).2 d (List.mem_append_left _ hd)
  exact (WD_congr_M_rnf hag ρ₀ hRd).mp hwd

end Run

end ConLeche.Model
