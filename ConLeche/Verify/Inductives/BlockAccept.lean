module

public import ConLeche.Verify.Inductives.BlockRunView
public import ConLeche.Verify.Inductives.BlockSpec
import ConLeche.Verify.Inductives.BlockWF
import ConLeche.Verify.Rules.Bridge
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.CheckerF
import ConLeche.Verify.Extend.Inversions

public section

/-!
# The acceptance theorem (task #646)

An accepted block's run (`RunView`, with the generated-recursor stage's record `R : v.GenRun`)
yields its declarative description `RunView.spec` (`BlockSpec`); `RunView.specWF` proves
`SpecWF` of it, and `RunView.installed` says the installed environment is the spec's.  `accept`
is the statement without the run: an accepted block has a spec, well formed, installed as `env₂`.

The pre-block environment's premise is `Verify.StoredFacts env` (well formed, and what a run reads
of an environment past the term in hand), the fold's invariant; the formers' environment keeps it
(`storedFacts_formers`), and the stage record is built from it (`blockGenRecRun`).
-/

namespace ConLeche

/-! ## The checks' runs, in the rules tier (the bridges) -/

/-- An inferred type that `ensureSort` accepts: a type. -/
theorem isType_of_run {env : Env} {d : Nat} {e S : Expr} {u : Level}
    (hi : inferTypeCore .verified false env d e = .ok S)
    (hs : ensureSortCore .verified false env d S = .ok u) : IsType env d e :=
  ⟨S, u, Rules.inferTypeCore_bridge hi, Rules.whnf_bridge (ensureSortCore_inv hs)⟩

/-- A checked constant (`checkConstantVal`) is `ConstOk`. -/
theorem ConstOk.of_check {env : Env} {cv : ConstantVal} {a b c : Bool}
    (h : checkConstantVal (pureOps .verified) env cv a b c = .ok ()) : ConstOk env cv := by
  obtain ⟨hf, hn, hl, hv, S, u, hd, hr, hi, hs⟩ := checkConstantVal_inv h
  exact ⟨hf, hn, hl, hv, hd, hr, isType_of_run hi hs⟩

/-- A checked generated constant (`classConstOk`) is `ConstOk`. -/
theorem ConstOk.of_classConstOk {env : Env} {cv : ConstantVal}
    (h : classConstOk (pureOps .verified) (mkFEnv env) cv = .ok ()) : ConstOk env cv := by
  obtain ⟨hf, hn, hl, hv, hd, hr, S, u, hi, hs⟩ := classConstOk_inv h
  exact ⟨hf, hn, hl, hv, hd, hr, isType_of_run hi hs⟩

/-- A stream recursor's type check (or its syntactic shortcut) is `RecTyOk`. -/
theorem RecTyOk.of_run {env : Env} {rec : Name} {lps : List Name} {n : Nat} {s g : Expr}
    (h : s = g ∨ recTyCheck (pureOps .verified) (mkFEnv env) rec lps n s g = .ok ()) :
    RecTyOk env lps n s g := by
  rcases h with h | h
  · exact .inl h
  obtain ⟨h1, h2, h3, h4, h5, ⟨st, u, hst, hu⟩, sfvs, srest, gfvs, grest, hos, hog, hd, hb⟩ :=
    recTyCheck_inv h
  refine .inr ⟨h1, h2, h3, h4, by rwa [constsResolveF_eq] at h5, isType_of_run hst hu,
    sfvs, srest, gfvs, grest, hos, hog, fun i hi => ?_, Rules.isDefEqCore_bridge hb⟩
  obtain ⟨a, b, ha, hb', hab⟩ := recDomsAt_inv hd i (Nat.zero_le _) (by omega)
  exact ⟨a, b, ha, hb', Rules.isDefEqCore_bridge hab⟩

/-- A stream rule's check (or its syntactic shortcut) is `RuleOk`. -/
theorem RuleOk.of_run {env : Env} {rec ctor : Name} {lps : List Name} {s g : Expr}
    (h : s = g ∨ ruleAgree (pureOps .verified) (mkFEnv env) rec ctor lps s g = .ok ()) :
    RuleOk env lps s g := by
  rcases h with h | h
  · exact .inl h
  obtain ⟨h1, h2, h3, h4, h5, ts, tg, hts, htg, hd, hb⟩ := ruleAgree_inv h
  exact .inr ⟨h1, h2, h3, h4, by rwa [constsResolveF_eq] at h5,
    ⟨ts, tg, Rules.inferTypeCore_bridge hts, Rules.inferTypeCore_bridge htg,
      Rules.isDefEqCore_bridge hd⟩, Rules.isDefEqCore_bridge hb⟩

/-- A stream recursor's comparison with the generated one is `StreamRecOk`. -/
theorem StreamRecOk.of_run {env : Env} {rc : RecShape} {o : ConstantVal × TargetMajor × List Expr}
    (h : streamRecCheck (pureOps .verified) (mkFEnv env) rc o = .ok ()) :
    StreamRecOk env rc o := by
  obtain ⟨hsh, hn, hc⟩ := streamRecCheck_inv h
  obtain ⟨hty, hr⟩ := streamRecCompare_inv hc
  obtain ⟨hl1, hsh⟩ := streamRulesShape_inv hsh
  obtain ⟨hl2, hall⟩ := streamRulesCheck_inv hr
  refine ⟨hn, RecTyOk.of_run hty, hl1, hl2, fun j r c gr hr hc hg => ?_⟩
  obtain ⟨h1, h2⟩ := hsh j r c hr hc
  obtain ⟨h3, h4⟩ := hall j r gr hr hg
  exact ⟨h1, h2, h3, RuleOk.of_run h4⟩

variable {env env₂ : Env} {block : List ConstantInfo} {p₀ : BlockShape}

/-- The generated-recursor stage's record at a run's pieces. -/
abbrev RunView.GenRun (v : RunView env block p₀ env₂) : Type :=
  GenRecRun .verified (mkFEnv v.env₁) v.env₁
    (mkFEnv (consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁ (blockNestedBit v.p₁ v.kinds)
    v.pos block v.out

/-- The formers' environment keeps the pre-block environment's stored facts. -/
theorem RunView.storedFacts₁ (v : RunView env block p₀ env₂) (hS : Verify.StoredFacts env) :
    Verify.StoredFacts v.env₁ :=
  storedFacts_formers hS v.hInd v.hAt v.hresM

/-- **The generated-recursor stage's record of a run.** -/
theorem RunView.genRun (v : RunView env block p₀ env₂) (hS : Verify.StoredFacts env) :
    Nonempty v.GenRun :=
  blockGenRecRun (v.storedFacts₁ hS) v.hCtors v.hctx v.hcls v.hst v.hRec

/-- **The spec of an accepted block's run.** -/
@[expose] def RunView.spec (v : RunView env block p₀ env₂) (R : v.GenRun) : BlockSpec :=
  ⟨v.p₁, v.isRec, R.g, R.rd.recCls, R.stage.cvGs, v.out⟩

/-- The spec's formers' environment is the run's. -/
theorem RunView.spec_env₁ (v : RunView env block p₀ env₂) (R : v.GenRun) :
    (v.spec R).env₁ env = v.env₁ := by
  obtain ⟨hm, -, -, -, -, he⟩ := blockInds_keeps v.hInd
  rw [he, ← hm]; rfl

/-- The spec's constructors' environment is the run's. -/
theorem RunView.spec_envC (v : RunView env block p₀ env₂) (R : v.GenRun) :
    (v.spec R).envC env = consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁ := by
  rw [BlockSpec.envC, v.spec_env₁ R]; rfl

/-- The spec's rule-comparison environment is the run's. -/
theorem RunView.spec_envR (v : RunView env block p₀ env₂) (R : v.GenRun) :
    (v.spec R).envR env = consBlockRecsBare v.p₁ 0 (v.out.map fun t => (t.1, t.2.1.nIdx))
      (consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁) := by
  rw [BlockSpec.envR, v.spec_envC R]; rfl

/-- **The installed environment is the spec's.** -/
theorem RunView.installed (v : RunView env block p₀ env₂) (R : v.GenRun) :
    env₂ = (v.spec R).installed env v.Q := by
  rw [BlockSpec.installed, v.spec_envC R]; exact v.hfin

/-- **The acceptance theorem**: the spec of an accepted block's run is well formed (given the
pre-block environment's stored facts, the fold's invariant). -/
theorem RunView.specWF (v : RunView env block p₀ env₂) (R : v.GenRun) (hS : Verify.StoredFacts env) :
    SpecWF env (v.spec R) := by
  obtain ⟨hm, hn, hl, hnm, -, -⟩ := blockInds_keeps v.hInd
  have hac : v.p₁.allCtors = v.p.allCtors := by
    simp only [BlockShape.allCtors, hm]
  have hE := v.spec_env₁ R
  have hC := v.spec_envC R
  have wf₁ : EnvWF v.env₁ :=
    (v.storedFacts₁ hS).wf
  have wfC : EnvWF (consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁) :=
    direct_block_ctors_wf wf₁ v.hCtors
  obtain ⟨hcvR, hchk⟩ := classStreamRecs_checked R.stage.hcvRis
  have hg := blockGenScoped wf₁ wfC v.hInd v.hAt v.hlps v.hCtors v.hPos R
  have hlenG := (classRecTysOk_run R.stage.hcvGs).1
  obtain ⟨hlenO, hallO⟩ := streamRecsCheck_inv v.hS
  refine
    { lps := fun ms hms => by
        show _ = v.p₁.lps
        rw [hl]; exact v.hlps ms (hm ▸ hms)
      ctorLps := fun c hc => by
        show _ = v.p₁.lps
        rw [hl]; exact v.hClps c (hac ▸ hc)
      nodup := by show v.p₁.memberNames.Nodup; rw [hnm]; exact v.hnd
      nodupC := by show (v.p₁.allCtors.map _).Nodup; rw [hac]; exact v.hndC
      unresM := fun ms hms => v.hresM ms (hm ▸ hms)
      unresC := fun c hc => v.hresC c (hac ▸ hc)
      unresR := v.hresR
      wf₁ := hE ▸ wf₁
      wfC := hC ▸ wfC
      ctor := ?_
      gnP := rfl
      recsLen := hlenG
      recTy := ?_
      recChecked := ?_
      genScoped := hg
      memberCls := genRun_memberMajor R hg
      hk := R.stage.hk
      elim := rfl
      minors := R.stage.hminors
      outLen := hlenO.symm
      kFlags := streamKCheck_inv v.hK
      recs := fun i rc o hi ho => by
        rw [v.spec_envR R]; exact StreamRecOk.of_run (hallO i rc o hi ho) }
  · intro c j ms ct hms hct
    change v.p₁.members[c]? = some ms at hms
    have hc : c < v.p₁.k := (List.getElem?_eq_some_iff.mp hms).1
    have hb : blkMem v.p₁ c = ms :=
      Option.some.inj ((blkMem_getElem? hc).symm.trans hms)
    have hj : j < (blkMem v.p₁ c).ctors.length := by
      rw [hb]; exact (List.getElem?_eq_some_iff.mp hct).1
    have hbc : blkCtor v.p₁ c j = ct := by
      unfold blkCtor
      rw [hb, List.getD_eq_getElem?_getD, hct]; rfl
    obtain ⟨hchkC, ⟨bs, es, hst⟩, -⟩ := ctorRun_at v.hCtors hc hj
    have hname : v.p₁.memberNames.getD c .anonymous = ms.cvT.name := by
      simp only [BlockShape.memberNames, List.getD_eq_getElem?_getD, List.getElem?_map, hms]
      rfl
    rw [hbc, hname] at hst
    rw [hbc] at hchkC
    show ConstOk ((v.spec R).env₁ env) _ ∧ _
    rw [hE]
    exact ⟨ConstOk.of_check hchkC, bs, es, hst⟩
  · intro i rc hi
    change v.p₁.recs[i]? = some rc at hi
    have hcv : (v.p₁.recs.map (·.cvR))[i]? = some rc.cvR := by
      rw [List.getElem?_map, hi]; rfl
    rw [← hcvR] at hcv
    obtain ⟨c, cvG, hc, hg, ⟨T⟩, hdq⟩ := classRecTysOk_defeq R.stage.hcvGs i rc rc.cvR hi hcv
    obtain ⟨gty, htgt, hrP, hmI, hgty, rfl, hcv⟩ := T
    refine ⟨c, gty, hc, hgty, hg, htgt, hrP, hmI, ?_, ?_⟩
    · rw [hC]; exact ConstOk.of_classConstOk hcv
    · rw [hC]; exact Rules.isDefEqCore_bridge hdq
  · intro rc hrc
    obtain ⟨a, b, c, h⟩ := hchk rc hrc
    rw [hC]; exact ConstOk.of_check h

/-- **The acceptance theorem, without the run**: an accepted block (recognised as `p₀`,
unreserved, its run `BlockRun`, over an environment with the fold's stored facts) has a
well-formed spec whose parameters and stream records are the recognised block's, installed as
`env₂`. -/
theorem accept {nPd : Nat} (hdp : readBlock nPd block = .ok p₀)
    (hres : ∀ c ∈ block, reservedBasisNames.contains c.name = false)
    (hrun : Semantics.BlockRun env block p₀ env₂) (hS : Verify.StoredFacts env) :
    ∃ s : BlockSpec, SpecWF env s ∧ s.p.nP = p₀.nP ∧ s.p.recs = p₀.recs ∧
      s.p.allCtors = p₀.allCtors ∧ ∃ Q, env₂ = s.installed env Q := by
  obtain ⟨v⟩ := blockRun_view hdp hres hrun
  obtain ⟨R⟩ := v.genRun hS
  obtain ⟨hm, hn, -, -, -, -⟩ := blockInds_keeps v.hInd
  refine ⟨v.spec R, v.specWF R hS, ?_, ?_, ?_, v.Q, v.installed R⟩
  · exact hn.trans v.hpnP
  · exact v.hrecs₁.trans v.hprecs
  · show v.p₁.allCtors = _
    simp only [BlockShape.allCtors, hm]
    exact v.hpall

end ConLeche
