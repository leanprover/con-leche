module

public import ConLeche.Verify.Inductives.BlockRunView
public import ConLeche.Verify.Inductives.BlockSpec
import ConLeche.Verify.Inductives.BlockWF
import ConLeche.Verify.Rules.Bridge
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.CheckerF
import ConLeche.Verify.Extend.Inversions
import ConLeche.Semantics.Inductives.BlockConsFind
import ConLeche.Verify.Inductives.BlockShapeInv
import ConLeche.Verify.ExceptBind
import ConLeche.Verify.Cached.GenRecC
import ConLeche.Verify.Cached.PureRun
public import ConLeche.Verify.Inductives.TargetAuxFire
import ConLeche.Verify.IndFrame
import ConLeche.Verify.Inductives.PositivityInv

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

/-- A consed group's constructor is stored as such, under the group's name. -/
theorem consSumCtors_find?_mem {nP : Nat} {T : Name} :
    ∀ {cs : List (ConstantVal × Nat)} {env : Env} {c : ConstantVal × Nat},
      (cs.map (·.1.name)).Nodup → c ∈ cs →
      (consSumCtors nP T cs env).find? c.1.name = some (.ctorInfo c.1 nP c.2 T)
  | [], _, _, _, hc => nomatch hc
  | c₀ :: cs, env, c, hnd, hc => by
    simp only [consSumCtors]
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hc with rfl | hc
    · rw [Semantics.consSumCtors_find?_of_not_mem hnd.1]
      exact Env.find?_cons_self _ _
    · exact consSumCtors_find?_mem hnd.2 hc

/-- A consed block's constructor is stored as such, under its group's name. -/
theorem consBlockCtors_find?_mem {nP : Nat} :
    ∀ {groups : List (Name × List (ConstantVal × Nat))} {env : Env}
      {g : Name × List (ConstantVal × Nat)} {c : ConstantVal × Nat},
      ((groups.map (·.2)).flatten.map (·.1.name)).Nodup → g ∈ groups → c ∈ g.2 →
      (consBlockCtors nP groups env).find? c.1.name = some (.ctorInfo c.1 nP c.2 g.1)
  | [], _, _, _, _, hg, _ => nomatch hg
  | (T, cl) :: rest, env, g, c, hnd, hg, hc => by
    simp only [consBlockCtors]
    simp only [List.map_cons, List.flatten_cons, List.map_append, List.nodup_append] at hnd
    rcases List.mem_cons.mp hg with rfl | hg
    · rw [Semantics.consBlockCtors_find?_of_ne, consSumCtors_find?_mem hnd.1 hc]
      intro g' hg' hn
      obtain ⟨x, hx, hxn⟩ := List.mem_map.mp hn
      exact hnd.2.2 _ (List.mem_map_of_mem hc) _
        (List.mem_map.mpr ⟨x, List.mem_flatten.mpr ⟨g'.2, List.mem_map_of_mem hg', hx⟩, hxn⟩) rfl
    · exact consBlockCtors_find?_mem hnd.2.1 hg hc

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

/-- The walk's parameters are the block's (`blockRecsWF`'s first step). -/
theorem RunView.hpl (v : RunView env block p₀ env₂) : v.ctx.params.length = v.p₁.nP := by
  obtain ⟨cvTa0, fvsP, rest, -, hop, h, -⟩ := blockNestCtx_inv v.hctx
  rw [h]; exact Verify.openPisAtFvars_length _ hop

/-- An outside class's parameters are the block's (`blockRecsWF`'s second step). -/
theorem RunView.hMs (v : RunView env block p₀ env₂) : ∀ M ∈ v.Ms, ClassOutParams v.p₁.nP M := by
  intro M hM
  obtain ⟨C⟩ := checkBlockClasses_run v.hcls
  obtain ⟨hlenK, hallK⟩ := classMajors_run C.hMs
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hM
  obtain ⟨key, hkey⟩ : ∃ key, C.keys[i]? = some key := by
    have := (List.getElem?_eq_some_iff.mp hi).1
    exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨M', hM', ⟨R⟩⟩ := hallK i key hkey
  obtain rfl := Option.some.inj (hi.symm.trans hM')
  cases R.major with
  | member => intro h; exact nomatch h
  | outside I us nPc nIdx ctors sI hfn ht hnq hct hdsLen hdsSc => exact fun _ => ⟨hdsLen, hdsSc⟩

/-- **The generated-recursor stage's record of a run.** -/
theorem RunView.genRun (v : RunView env block p₀ env₂) (hS : Verify.StoredFacts env) :
    Nonempty v.GenRun :=
  blockGenRecRun (v.storedFacts₁ hS) v.hCtors v.hctx v.hcls v.hst v.hRec

/-- **The generated-recursor stage's record of a run, at a given stage run** `R` (its `stage`
is `R`, by `rfl`). -/
@[expose] noncomputable def RunView.genRunAt (v : RunView env block p₀ env₂) (hS : Verify.StoredFacts env)
    (R : GenStageRun .verified (mkFEnv (consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block v.out) :
    v.GenRun :=
  GenRecRun.ofStage (blockClassEnvAgree (v.storedFacts₁ hS) v.hCtors)
    (by rw [show (mkFEnv v.env₁).find? = v.env₁.find? from funext (mkFEnv_find? v.env₁)]
        exact v.hctx) v.hcls v.hst R

/-- **The spec of an accepted block's run.** -/
@[expose] def RunView.spec (v : RunView env block p₀ env₂) (R : v.GenRun) : BlockSpec :=
  ⟨v.p₁, v.isRec, R.g, R.rd.recCls, R.stage.cvGs, v.out⟩

/-- The spec at a stage run reads the stage's generator, recursor classes, generated constants
and the run's block and family (`rfl`; for `simp only` at hypotheses read off `SpecWF`). -/
theorem RunView.specAt_g (v : RunView env block p₀ env₂) (hS : Verify.StoredFacts env)
    (R : GenStageRun .verified (mkFEnv (consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block v.out) :
    (v.spec (v.genRunAt hS R)).g = R.g := rfl

theorem RunView.specAt_recCls (v : RunView env block p₀ env₂) (hS : Verify.StoredFacts env)
    (R : GenStageRun .verified (mkFEnv (consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block v.out) :
    (v.spec (v.genRunAt hS R)).recCls = v.rd.recCls := rfl

theorem RunView.specAt_cvGs (v : RunView env block p₀ env₂) (hS : Verify.StoredFacts env)
    (R : GenStageRun .verified (mkFEnv (consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block v.out) :
    (v.spec (v.genRunAt hS R)).cvGs = R.cvGs := rfl

/-- The spec at a stage run, as a structure (`rfl`; for `simp only` at facts read off `SpecWF`). -/
theorem RunView.specAt_eq (v : RunView env block p₀ env₂) (hS : Verify.StoredFacts env)
    (R : GenStageRun .verified (mkFEnv (consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block v.out) :
    v.spec (v.genRunAt hS R) = ⟨v.p₁, v.isRec, R.g, v.rd.recCls, R.cvGs, v.out⟩ := rfl

theorem RunView.spec_p (v : RunView env block p₀ env₂) (R : v.GenRun) : (v.spec R).p = v.p₁ := rfl

theorem RunView.spec_out (v : RunView env block p₀ env₂) (R : v.GenRun) : (v.spec R).out = v.out :=
  rfl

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
      opM := fun ms hms => by
        obtain ⟨c, hc, rfl⟩ := mem_members_ix (q := v.p₁) hms
        obtain ⟨-, hchk, -⟩ := blockFormer_run v.hInd hc
        exact checkConstantVal_opName_false hchk
      opC := fun ct hct => by
        change ct ∈ v.p₁.allCtors at hct
        obtain ⟨c, j, hc, hj, rfl⟩ := mem_allCtors_ix hct
        exact checkConstantVal_opName_false (ctorRun_at v.hCtors hc hj).1
      declared := fun ms hms => by
        obtain ⟨c, hc, rfl⟩ := mem_members_ix (q := v.p₁) hms
        have hA := blockMemberAt v.hInd v.hAt hc
        obtain ⟨-, hchk, -⟩ := blockFormer_run v.hInd hc
        refine ⟨hA.name.symm, hA.lps.symm, ?_⟩
        rcases hA.how with ⟨-, he⟩ | ⟨-, -, hcd, hdeq, -⟩
        · rw [← he]; exact ⟨ConstOk.of_check hchk, .refl⟩
        · exact ⟨ConstOk.of_check hcd, Rules.isDefEqCore_bridge hdeq⟩
      formerPars := fun j ms hms => by
        change v.p₁.members[j + 1]? = some ms at hms
        have hc : j + 1 < v.p₁.k := (List.getElem?_eq_some_iff.mp hms).1
        have hb : blkMem v.p₁ (j + 1) = ms :=
          Option.some.inj ((blkMem_getElem? hc).symm.trans hms)
        obtain ⟨a0, r0, a, r, h0, h1, hd⟩ := blockFormer_agree v.hInd hc
        rw [hb] at h1
        exact ⟨a, r, a0, r0, h1, h0, fun i hi => by
          obtain ⟨x, y, hx, hy, hxy⟩ := hd i hi
          exact ⟨x, y, hx, hy, Rules.isDefEqCore_bridge hxy⟩⟩
      ctorPars := fun ms hms ct hct => by
        obtain ⟨c, j, hc, hj, rfl, rfl⟩ := mem_ctors_ix (q := v.p₁) hms hct
        obtain ⟨-, -, fvsP, crest₀, tfvs, trest, -, -, hopP, hopT, hpin, -⟩ :=
          ctorRun_at v.hCtors hc hj
        show ParsDefEq ((v.spec R).env₁ env) _ _ _
        rw [hE]
        exact ⟨fvsP, crest₀, tfvs, trest, hopP, hopT, fun i hi => by
          obtain ⟨x, y, hx, hy, hxy⟩ := hpin i hi
          exact ⟨x, y, hx, hy, Rules.isDefEqCore_bridge hxy⟩⟩
      wf₁ := hE ▸ wf₁
      wfC := hC ▸ wfC
      former := ?_
      ctor := ?_
      ctorFind := ?_
      outAt := ?_
      gnP := rfl
      params := by
        obtain ⟨cv0, fvsP, rest, h0, hop, hctx, -⟩ := blockNestCtx_inv R.hctx
        have hcv0 : cv0 = (v.p₁.members.getD 0 default).cvT := by
          simp only [BlockShape.formers, List.head?_map, Option.map_eq_some_iff] at h0
          obtain ⟨ms, hms, rfl⟩ := h0
          cases hm : v.p₁.members with
          | nil => rw [hm] at hms; exact nomatch hms
          | cons a as => rw [hm] at hms; simp at hms; subst hms; rfl
        subst hcv0
        refine ⟨rest, ?_⟩
        show openPisAtFvars v.p₁.nP _ 0 = some (R.ctx.params, rest)
        rw [hctx]; exact hop
      recsLen := hlenG
      recTy := ?_
      recChecked := ?_
      genScoped := hg
      memberCls := genRun_memberMajor R hg
      ctorsLen := by
        show R.stage.ctors.length = R.stage.Ms.length
        exact (classesCtors_run R.stage.hctors).1
      classCtors := fun _ hc => R.stage.classCtors hc
      outFamily := fun c M hM hm => by
        rw [hE]; exact R.outFamily hM hm
      recOwn := targetRecPins_cover R.stage.pins
      memberCov := fun t ht => by
        have hmap : R.stage.Ms.map (·.member) = R.Ms₀.map (·.member) := by
          obtain ⟨hlen, hall⟩ := classesNfs_run R.stage.hMs
          apply List.ext_getElem?
          intro i
          simp only [List.getElem?_map]
          cases h0 : R.Ms₀[i]? with
          | none =>
            have : R.stage.Ms[i]? = none := by
              rw [List.getElem?_eq_none_iff] at h0 ⊢; omega
            rw [this]
          | some M₀ =>
            obtain ⟨nfs, h1, -⟩ := hall i M₀ h0
            rw [h1]; rfl
        have key : ∀ l : List TargetMajor,
            (l.filter (·.member == some t)).length = (l.map (·.member)).countP (· == some t) :=
          fun l => by rw [List.countP_map, ← List.countP_eq_length_filter]; rfl
        show (R.stage.Ms.filter _).length = 1
        rw [key, hmap, ← key]; exact R.hone t ht
      hk := R.stage.hk
      elim := rfl
      minors := R.stage.hminors
      motivesLen := by
        have h1 : (ClassRead.classes ⟨R.g.slots, []⟩).length = R.keys.length :=
          (mapM_ok_length R.hkeys).symm
        have h2 := (classMajors_run R.hMs₀).1
        have h3 := (classesNfs_run R.stage.hMs).1
        change (ClassRead.classes ⟨R.g.slots, []⟩).length = R.stage.Ms.length
        omega
      recMotive := classRead_recCls_motive R.hrd
      outLen := hlenO.symm
      kFlags := streamKCheck_inv v.hK
      recs := fun i rc o hi ho => by
        rw [v.spec_envR R]; exact StreamRecOk.of_run (hallO i rc o hi ho)
      wfR := by rw [v.spec_envR R]; exact Cached.genRecCheck_bareWF wfC v.hRec
      recNodup := Cached.targetRecPins_nodup R.stage.pins
      recLps := fun rc hrc => by
        change rc ∈ v.p₁.recs at hrc
        show rc.cvR.levelParams = recLps v.p₁
        have hpin := targetRecPins_lpsOk R.stage.pins
        unfold blockRecLpsOk at hpin
        have hall := List.all_eq_true.mp hpin rc hrc
        unfold recLps
        split <;> simp_all
      recUnres := fun rc hrc => by
        have hm : rc.cvR.name ∈ v.out.map (·.1.name) := by
          rw [Cached.genRecCheck_out_names v.hRec]; exact List.mem_map_of_mem hrc
        obtain ⟨o, ho, hn⟩ := List.mem_map.mp hm
        rw [← hn]; exact Cached.genRecCheck_out_unreserved v.hRec o ho
      outResolves := fun o ho rhs hrhs => by
        rw [v.spec_envR R]
        exact (((Cached.genRecCheck_outFacts v.hRec v.hpl v.hMs).1 o ho).2.2.2.2 rhs hrhs).2.2.1 }
  · intro c ms hms
    change v.p₁.members[c]? = some ms at hms
    have hc : c < v.p₁.k := (List.getElem?_eq_some_iff.mp hms).1
    have hb : blkMem v.p₁ c = ms :=
      Option.some.inj ((blkMem_getElem? hc).symm.trans hms)
    obtain ⟨u, hchk, ⟨bs, hst⟩, hu⟩ := blockFormer_run v.hInd hc
    rw [hb] at hchk hst
    exact ⟨ConstOk.of_check hchk, u, bs, hst, hu⟩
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
  · intro ms hms ct hct
    show ((v.spec R).envC env).find? _ = _
    rw [hC]
    refine consBlockCtors_find?_mem (g := (ms.cvT.name, ms.ctors)) ?_
      (List.mem_map_of_mem (f := fun ms : MemberShape => (ms.cvT.name, ms.ctors)) hms) hct
    have : (v.p₁.ctorGroups.map (·.2)).flatten = v.p₁.allCtors := by
      simp only [BlockShape.ctorGroups, BlockShape.allCtors, List.map_map]; rfl
    rw [this, hac]; exact v.hndC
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
  · intro i c cvG hc hcv
    obtain ⟨-, hall⟩ := classRecsRulesOk_run R.stage.hrules
    obtain ⟨rhss, hout, hrs⟩ := hall i cvG c hcv hc
    obtain ⟨hlen, hall'⟩ := classRulesOk_run hrs
    refine ⟨rhss, hout, hlen, fun j x hx => ?_⟩
    obtain ⟨gen, rhs, hr, hgen, ⟨T⟩⟩ := hall' j x hx
    obtain rfl := T.hout
    exact ⟨rhs, hr, hgen, T.hbv, T.hfv⟩
  · intro rc hrc
    obtain ⟨a, b, c, h⟩ := hchk rc hrc
    rw [hC]; exact ConstOk.of_check h

/-- **The spec of a run reads the recognised block.** -/
theorem RunView.specOf (v : RunView env block p₀ env₂) (R : v.GenRun) : (v.spec R).Of p₀ := by
  obtain ⟨hm, hn, -, -, -, -⟩ := blockInds_keeps v.hInd
  refine ⟨hn.trans v.hpnP, ?_, ?_, v.hrecs₁.trans v.hprecs⟩
  · show v.p₁.members.map _ = _
    rw [hm]; exact v.hpdecl
  · show v.p₁.allCtors = _
    simp only [BlockShape.allCtors, hm]
    exact v.hpall

/-- **The acceptance theorem, without the run**: an accepted block (recognised as `p₀`,
unreserved, its run `BlockRun`, over an environment with the fold's stored facts) has a
well-formed spec reading the recognised block (`BlockSpec.Of`), installed as `env₂`. -/
theorem accept {nPd : Nat} (hdp : readBlock nPd block = .ok p₀)
    (hres : ∀ c ∈ block, reservedBasisNames.contains c.name = false)
    (hrun : Semantics.BlockRun env block p₀ env₂) (hS : Verify.StoredFacts env) :
    ∃ s : BlockSpec, SpecWF env s ∧ s.Of p₀ ∧ ∃ Q, env₂ = s.installed env Q := by
  obtain ⟨v⟩ := blockRun_view hdp hres hrun
  obtain ⟨R⟩ := v.genRun hS
  exact ⟨v.spec R, v.specWF R hS, v.specOf R, v.Q, v.installed R⟩

/-- **The acceptance theorem, at the declaration step**: an inductive declaration the checker
accepts (`checkDecl`; its block unreserved, over an environment with the fold's stored facts) is
recognised as a block `p₀` with a well-formed spec reading it (`BlockSpec.Of`), installed as
`env₂`, and the recursors' ι equations read off their own types at the
installed environment (`blockReadsOk`). -/
theorem acceptDecl {pins : List NatOpPinSet} {nPd : Nat}
    (h : checkDecl .verified (pureOps .verified) pins env (.indDecl block nPd) = .ok env₂)
    (hres : ∀ c ∈ block, reservedBasisNames.contains c.name = false)
    (hS : Verify.StoredFacts env) :
    ∃ p₀, readBlock nPd block = .ok p₀ ∧ blockReadsOk env₂.find? p₀ = .ok () ∧
      ∃ s : BlockSpec, SpecWF env s ∧ s.Of p₀ ∧ ∃ Q, env₂ = s.installed env Q := by
  unfold checkDecl at h
  obtain ⟨env₃, hk, h⟩ := exceptBind_ok h
  have h32 : env₃ = env₂ := by
    revert h
    cases basisNamesOk (.indDecl block nPd) <;>
      simp [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  subst h32
  simp only [checkDeclKind] at hk
  by_cases hok : indParamsOk nPd block = true
  · rw [ite_eq_left hok] at hk
    revert hk
    cases hdf : readBlock nPd block with
    | error e => intro hk; exact nomatch hk
    | ok p =>
      intro hk
      cases hcb : checkBlock (pureOps .verified) env block p with
      | error e =>
        simp only [hcb, bind, Except.bind] at hk
        exact nomatch hk
      | ok env' =>
        simp only [hcb, bind, Except.bind] at hk
        cases hb : blockReadsOk env'.find? p with
        | error e => simp only [hb] at hk; exact nomatch hk
        | ok u =>
          simp only [hb, pure, Except.pure, Except.ok.injEq] at hk
          subst hk
          refine ⟨p, rfl, by cases u; exact hb, ?_⟩
          exact accept hdf hres (Semantics.blockRun_of (readBlock_declared hdf) hcb) hS
  · rw [ite_eq_right hok] at hk
    exact nomatch hk

end ConLeche
