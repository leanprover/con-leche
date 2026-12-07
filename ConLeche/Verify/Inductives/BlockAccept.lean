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
import ConLeche.Verify.Inductives.RootTyN
import ConLeche.Verify.Inductives.WalkKinds
import ConLeche.Verify.Inductives.WalkRecTie
import ConLeche.Verify.Inductives.PosDerivShape
import ConLeche.Verify.Inductives.CrestRes
import ConLeche.Verify.EnvExt
import ConLeche.Verify.EnvWF
import ConLeche.Verify.Inductives.BlockFind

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

/-- **Constructor `j` of member `i`, walked** (`SpecWF.walked`), from the positivity stage's
derivation (`checkBlockPositivity_derivS`, read by `posD_walk` and the bridges) and the class's
table (`RunView.tyN_root`). -/
theorem RunView.walked (v : RunView env block p₀ env₂) (R : v.GenRun) (hS : Verify.StoredFacts env)
    (hg : ClassGenScoped R.g) (i j : Nat) (ms : MemberShape) (ct : ConstantVal × Nat)
    (hms : v.p₁.members[i]? = some ms) (hct : ms.ctors[j]? = some ct) :
    ∃ nds cur, CtorWalk v.env₁ v.p₁ i j ct nds cur ∧
      ∀ t x, (R.g.cls.getD t default).member = some i → (R.g.ctors.getD t [])[j]? = some x →
        x.tyN = (closeTelescope nds (v.p₁.nP + v.p₁.k) cur).replaceFVars
          (nestHoleImg (Model.rootCtx v.p₁ v.env₁) []) ∧
        (∀ l nd, nds[l]? = some nd → (x.kinds.getD l .ordinary = .ordinary ↔
          nd.nestOcc v.p₁.memberNames v.p₁.nP (v.p₁.nP + v.p₁.k) = false)) ∧
        ∀ l nd t' tele, nds[l]? = some nd → x.kinds.getD l .ordinary = .recursive t' tele →
          (R.g.cls.getD t' default).member.isSome = true →
          ∃ t, (R.g.cls.getD t' default).member = some t ∧
            WalkRecShape (Model.rootCtx v.p₁ v.env₁) (v.p₁.nP + v.p₁.k) (v.p₁.nP + v.p₁.k + l)
              t nd ∧ nd.piArity = tele := by
  have hS₁ := v.storedFacts₁ hS
  have hrun := Model.rootRunS_of hS₁.wf v.hInd v.hAt v.hlps v.hClps v.hCtors v.hPos
  obtain ⟨hro, hho, hall, -⟩ := Model.checkBlockPositivity_derivS hrun.wf hrun.run hrun.formerFvar
    hrun.ctorFvar hrun.ctorLps
  have hi : i < v.p₁.k := (List.getElem?_eq_some_iff.mp hms).1
  have hbm : blkMem v.p₁ i = ms := blkMem_of_getElem? hms
  have hj : j < (blkMem v.p₁ i).ctors.length := by
    rw [hbm]; exact (List.getElem?_eq_some_iff.mp hct).1
  have hbc : blkCtor v.p₁ i j = ct := by
    unfold blkCtor; rw [hbm, List.getD_eq_getElem?_getD, hct]; rfl
  obtain ⟨ts, hcr, ⟨nds, cur, htele, htyN, hU4, hRH, hRA⟩, ⟨ty, u, hinf, hsort⟩, hlpd, ⟨xq, sorts, hxq, hFS⟩, -⟩ :=
    hall i hi j hj
  -- the walk's kinds: an ordinary field's output names no hole and no member
  obtain ⟨-, hcrB, -⟩ := Model.rootCrest_frame hrun.formerFvar hrun.formerBVar hro hho hi
    (hrun.ctorFvar i hi j hj) (hrun.ctorBVar i hi j hj) hcr
  obtain ⟨xs, rest, hopx, hkl, hnl, hndcl, hcurcl, hxs⟩ :=
    Model.memberCtorD_open hS₁.wf hcrB htele htyN
  have hxl : xs.length = (blkCtor v.p₁ i j).2 := Verify.openPisAtFvars_length _ hopx
  have hord : ∀ l nd, nds[l]? = some nd →
      ((v.kinds.getD i []).getD j []).getD l .ordinary = .ordinary →
      nd.nestOcc v.p₁.memberNames v.p₁.nP (v.p₁.nP + v.p₁.k) = false := by
    intro l nd hnd hk
    have hl : l < xs.length := by rw [hxl, ← hnl]; exact (List.getElem?_eq_some_iff.mp hnd).1
    obtain ⟨k, nd', hk', hnd', -, hok, -⟩ := hxs l _ (List.getElem?_eq_getElem hl)
    rw [hnd] at hnd'; obtain rfl := Option.some.inj hnd'
    rw [List.getD_eq_getElem?_getD, hk', Option.getD_some] at hk
    have := hok hk
    rwa [Model.rootCtx_hiAt] at this
  have hhi := Model.rootCtx_hiAt v.p₁ v.env₁
  rw [hhi] at htele htyN hinf hsort hxq hFS hRA
  have hx₁ : Verify.EnvExt v.env₁ v.env₁ := ⟨fun _ _ h => h, fun _ _ => rfl, hS₁⟩
  have hwr : ∀ d e w, (pureOps .verified).whnf v.env₁ d e = .ok w →
      e.constsResolve v.env₁ = true → w.constsResolve v.env₁ = true :=
    fun d e w hw he => ((Verify.knot_ext .verified hx₁ false).whnf d he).2 w hw
  have hW := posD_walk hwr htele
  simp only [Nat.add_zero] at hW
  -- the crest resolves
  obtain ⟨hm, -, -, -, -, he⟩ := blockInds_keeps v.hInd
  have henv₁ : ∀ n, (env.find? n).isSome = true → (v.env₁.find? n).isSome = true := by
    intro n hn
    rw [he, Semantics.consBlockInds_find?_of_ne fun cv hcv hcn => ?_]
    · exact hn
    obtain ⟨ms', hms', rfl⟩ := List.mem_map.mp hcv
    have hfr := Semantics.checkBlockInds_fresh v.hInd ms'.cvT (List.mem_map_of_mem hms')
    rw [(v.hAt ms' hms').name, hcn] at hfr
    rw [hfr] at hn; exact nomatch hn
  have hTres : ∀ ms ∈ v.p₁.members, ms.cvT.type.constsResolve v.env₁ = true := by
    intro ms hms
    obtain ⟨c', hc', rfl⟩ := List.getElem_of_mem hms
    have hb : blkMem v.p₁ c' = v.p₁.members[c'] :=
      Option.some.inj ((blkMem_getElem? hc').symm.trans (List.getElem?_eq_getElem hc'))
    rw [← hb]
    exact Expr.constsResolve_of_find henv₁ (blockFormer_facts v.hInd v.hAt v.hlps hc').1
  have hCres : (blkCtor v.p₁ i j).1.type.constsResolve v.env₁ = true := by
    obtain ⟨hcc, -⟩ := ctorRun_at v.hCtors hi hj
    obtain ⟨-, -, -, -, -, -, -, hr, -⟩ := checkConstantVal_inv hcc
    exact hr
  have hcres := Model.rootCrest_res (by omega) hTres hCres hro hho hcr
  refine ⟨nds, cur, ⟨hho, hbc ▸ hcr,
    ⟨ty, u, Rules.inferTypeCore_bridge hinf, Rules.whnf_bridge (ensureSortCore_inv hsort)⟩,
    hbc ▸ hW.1, hW.2 hcres, ?_, ?_, by rw [← htyN]; exact hlpd, ⟨hRH, hRA⟩⟩, fun t x hmt hx => ?_⟩
  · -- the walked fields' sorts
    rw [← hbc, ← htyN]
    refine ⟨xq.1, xq.2, hxq, fun l hl => ?_⟩
    obtain ⟨-, hall'⟩ := hFS
    obtain ⟨fv, ty', u', hfv, -, hinf', hsort', hle, -⟩ := hall' l hl
    exact ⟨fv, ty', u', hfv, Rules.inferTypeCore_bridge hinf',
      Rules.whnf_bridge (ensureSortCore_inv hsort'), fun h => hle (by simpa using h)⟩
  · -- U4
    intro l nd hnd hocc
    have hl : l < (blkCtor v.p₁ i j).2 := by
      rw [← hnl]; exact (List.getElem?_eq_some_iff.mp hnd).1
    have hko : ((v.kinds.getD i []).getD j []).getD l .ordinary ≠ .ordinary := fun hk => by
      rw [hord l nd hnd hk] at hocc; exact nomatch hocc
    have := List.any_eq_false.mp hU4 l (List.mem_range.mpr hl)
    rw [← htyN]
    cases hs : structUsedLater ((v.nfs.getD i []).getD j default) 0 l with
    | false => rfl
    | true =>
      refine absurd ?_ this
      simp only [hs, Bool.and_true, bne_iff_ne, ne_eq]
      exact hko
  -- the class's walked telescope
  have hmt' : (R.stage.Ms.getD t default).member = some i := hmt
  obtain ⟨ms', hms', hcls, -⟩ := genRun_memberMajor R hg t i hmt'
  obtain rfl : ms' = ms := Option.some.inj (hms'.symm.trans hms)
  have hcct : (R.g.cls.getD t default).ctors = ms'.ctors := by
    show (R.stage.Ms.getD t default).ctors = _
    rw [hcls]
  have hctx : blockNestCtx (m := CheckM) v.p₁ v.env₁.find? = .ok (R.ctx, R.holes) := by
    rw [show v.env₁.find? = (mkFEnv v.env₁).find? from (funext (mkFEnv_find? v.env₁)).symm]
    exact R.hctx
  have hctxEq : R.ctx = Model.rootCtx v.p₁ v.env₁ := by
    obtain ⟨cvTa0, fvsP, rest, hcv, hop, hc, -⟩ := blockNestCtx_inv hctx
    have h0 : (blkMem v.p₁ 0).cvT = cvTa0 := by
      unfold BlockShape.formers at hcv
      rw [List.head?_map] at hcv
      cases hm0 : v.p₁.members with
      | nil => rw [hm0] at hcv; simp at hcv
      | cons m0 ms0 =>
        rw [hm0] at hcv
        simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hcv
        simp [blkMem, hm0, hcv]
    rw [hc]
    unfold Model.rootCtx Model.rootFvs Model.rootOpen
    rw [h0, hop]; rfl
  have htyNx : x.tyN = (closeTelescope nds (v.p₁.nP + v.p₁.k) cur).replaceFVars
      (nestHoleImg (Model.rootCtx v.p₁ v.env₁) []) := by
    rw [v.tyN_root R hx hcct hms, htyN, ← hctxEq]
  -- the generator's kinds are the walk's
  obtain ⟨ctor, -, hctor, -, -, -, ihs, fvs, o, hop, hk, hagr⟩ := v.tyN_entry R hx
  have hpar : ∀ y ∈ (Model.rootCtx v.p₁ v.env₁).params, y.looseBVarsBounded 0 = true := by
    obtain ⟨rest', hro'⟩ := hro
    intro y hy
    obtain ⟨q, hq⟩ := List.getElem?_of_mem hy
    obtain ⟨ty, rfl⟩ := openPisAtFvars_index _ _ _ hro' q y hq
    rfl
  obtain ⟨hf, hfm, hfc⟩ := nestHoleImg_nil_facts (Model.rootCtx v.p₁ v.env₁) hpar
  rw [Model.rootCtx_hiAt] at hf
  have hctor' : ctor = ct := by
    rw [hcct, hct] at hctor; exact (Option.some.inj hctor).symm
  have hnF : ctor.2 = nds.length := by rw [hctor', ← hbc, hnl]
  rw [htyNx] at hop
  have hkind : ∀ l nd, nds[l]? = some nd → (x.kinds.getD l .ordinary = .ordinary ↔
      nd.nestOcc v.p₁.memberNames v.p₁.nP (v.p₁.nP + v.p₁.k) = false) := fun l nd hnd =>
    walkKind_iff hf hfm hfc hndcl hcurcl (by omega) hop hk hnd
      (by rw [hnF]; exact (List.getElem?_eq_some_iff.mp hnd).1)
  refine ⟨htyNx, hkind, fun l nd t' tele hnd hkr hmem => ?_⟩
  -- the class's member and its inductive
  obtain ⟨t'', ht''⟩ := Option.isSome_iff_exists.mp hmem
  obtain ⟨ms'', hms'', hcls'', -⟩ := genRun_memberMajor R hg t' t'' ht''
  have ht''k : t'' < v.p₁.memberNames.length := by
    simp only [BlockShape.memberNames, List.length_map]
    exact (List.getElem?_eq_some_iff.mp hms'').1
  have hlN : l < nds.length := (List.getElem?_eq_some_iff.mp hnd).1
  -- the generator's checks at the field: its leaf is the class's inductive, its telescope the
  -- read-back domain's `∀`s
  have hkl : x.kinds[l]? = some (.recursive t' tele) := by
    have hlk : l < x.kinds.length := by
      rcases Nat.lt_or_ge l x.kinds.length with h | h
      · exact h
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h] at hkr; exact nomatch hkr
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlk] at hkr
    rw [List.getElem?_eq_getElem hlk, ← hkr]; rfl
  obtain ⟨y, hy, hyd⟩ := walk_readBack (fun i hi => by
      cases hfi : nestHoleImg (Model.rootCtx v.p₁ v.env₁) [] i with
      | none => rfl
      | some z => exact absurd ((hf i).mp (by simp [hfi])).2 (by omega))
    hfc hndcl hcurcl (by omega) hop hnd (by omega)
  obtain ⟨teleB, leaf, hst, hleaf⟩ := hagr l t' tele hkl
  have hfvs : ∀ (q : Nat) (z : Expr), fvs[q]? = some z → ∃ ty, z = Expr.fvar (v.p₁.nP + v.p₁.k + q) ty :=
    openPisAtFvars_index _ _ _ hop
  rw [List.getD_eq_getElem?_getD, hy, Option.getD_some] at hst
  have hteleq : tele = y.fvarTypeD.piArity := classFieldsOf_tele 0 fvs x.kinds hk l y t' tele hy hkl
  -- the read-back keeps the `∀`s and the leaf's head up to the holes' images
  have hpa0 : ∀ i z, extendF (nestHoleImg (Model.rootCtx v.p₁ v.env₁) []) (v.p₁.nP + v.p₁.k)
      (fvs.take l) i = some z → z.piArity = 0 := by
    intro i z hz
    unfold extendF at hz
    split at hz
    · obtain ⟨q, hq⟩ := List.getElem?_of_mem (List.mem_of_mem_take (List.mem_of_getElem? hz))
      obtain ⟨ty, rfl⟩ := hfvs q z hq
      rfl
    · simp only [nestHoleImg] at hz
      split at hz
      · cases hz; exact Expr.piArity_mkAppN _ _ rfl
      · exact nomatch hz
  obtain ⟨bs, hbs⟩ := Expr.stripPis_piArity y.fvarTypeD
  rw [← hteleq, hst] at hbs
  obtain ⟨-, rfl⟩ : teleB = bs ∧ leaf = y.fvarTypeD.piResult := by simpa using hbs
  unfold classLeafAt at hleaf
  rw [hyd, Expr.piResult_replaceFVars hpa0, Expr.getAppFn_replaceFVars] at hleaf
  rw [hyd, Expr.piArity_replaceFVars hpa0] at hteleq
  have hind : (R.g.cls.getD t' default).ind = v.p₁.memberNames.getD t'' Name.anonymous := by
    show (R.stage.Ms.getD t' default).ind = _
    rw [hcls'']
  -- the walk's kind at the field
  have hndN : v.p₁.memberNames.Nodup := by
    obtain ⟨-, -, -, hnm, -, -⟩ := blockInds_keeps v.hInd
    rw [hnm]; exact v.hnd
  have hnt : ∀ n, v.p₁.memberNames.getD t'' Name.anonymous = n → v.p₁.memberNames.contains n :=
    fun n hn => by
      rw [← hn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht''k, Option.getD_some]
      exact List.elem_iff.mpr (List.getElem_mem _)
  obtain ⟨-, -, xs₀, hop₀, hall₀⟩ := posD_tele_open htele
  have hl₀ : l < xs₀.length := by
    rw [Verify.openPisAtFvars_length _ hop₀, ← hnl]; exact hlN
  obtain ⟨k, nd', ts', hk', hnd', hd, -⟩ := hall₀ l _ (List.getElem?_eq_getElem hl₀)
  rw [hnd] at hnd'
  obtain rfl := Option.some.inj hnd'
  simp only [Nat.add_zero] at hd
  match k, hk', hd with
  | .ordinary, hk', _ =>
    have h1 := hord l nd hnd (by rw [List.getD_eq_getElem?_getD, hk']; rfl)
    rw [← hkind l nd hnd, hkr] at h1
    exact nomatch h1
  | .inProgress, hk', _ =>
    have hlx : l < xs.length := by rw [hxl, ← hnl]; exact hlN
    obtain ⟨k₂, nd₂, hk₂, -, -, -, hnip⟩ := hxs l _ (List.getElem?_eq_getElem hlx)
    rw [hk'] at hk₂; cases hk₂; exact absurd rfl hnip
  | .nested b, _, hd =>
    obtain ⟨n, us, hn, hnc⟩ := posD_nested_head hd
    rw [hn] at hleaf
    simp only [Expr.replaceFVars, Expr.getAppFn, hind, beq_iff_eq] at hleaf
    rw [Model.rootCtx_names, hnt n hleaf.symm] at hnc
    exact nomatch hnc
  | .recursive t, _, hd | .reflexive t, _, hd =>
    have hsh := posD_recShape (fun hw hcl => whnf_looseBVars hS₁.wf
      (show whnf .verified false v.env₁ _ _ = _ from hw) hcl) hd t (by simp)
      ((Verify.openPisAtFvars_bounded _ hop₀ hcrB).2 _ (List.getElem_mem hl₀))
    simp only [List.length_nil] at hsh
    rw [hhi] at hsh
    have hlt := hsh.hole_lt
    rw [hhi, Model.rootCtx_nP] at hlt
    obtain ⟨ty, hty⟩ := hsh.piResult_head (by rw [Model.rootCtx_nP]; omega)
    rw [hty, Model.rootCtx_nP] at hleaf
    have himg : extendF (nestHoleImg (Model.rootCtx v.p₁ v.env₁) []) (v.p₁.nP + v.p₁.k)
        (fvs.take l) (v.p₁.nP + t) = some (Expr.mkAppN (.const (v.p₁.memberNames.getD t
          .anonymous) (v.p₁.lps.map .param)) (Model.rootCtx v.p₁ v.env₁).params) := by
      unfold extendF nestHoleImg
      split
      · rename_i h; omega
      split
      · simp [Model.rootCtx_nP, Model.rootCtx_names]
        rfl
      · rename_i h; simp only [hhi, Model.rootCtx_nP] at h; omega
    simp only [Expr.replaceFVars, himg, Option.getD_some, Expr.getAppFn_mkAppN, Expr.getAppFn,
      hind, beq_iff_eq] at hleaf
    have htk : t < v.p₁.memberNames.length := by
      simp only [BlockShape.memberNames, List.length_map]; exact by
        have : v.p₁.k = v.p₁.members.length := rfl
        omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htk, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht''k, Option.getD_some] at hleaf
    obtain rfl := (List.Nodup.getElem_inj hndN).mp hleaf
    exact ⟨t, ht'', hsh, hteleq.symm⟩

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
      outLen := by
        have hro : (v.p₁.ruleOut v.out).length = v.out.length := by
          unfold BlockShape.ruleOut; split <;> simp
        show v.out.length = v.p₁.recs.length
        omega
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
        exact (((Cached.genRecCheck_outFacts v.hRec v.hpl v.hMs).1 o ho).2.2.2.2 rhs hrhs).2.2.1
      litOff := by
        rw [hE]
        exact Model.strLitStored_of_run v.hInd v.hAt (hnm ▸ v.hnd)
          (fun ms hms => v.hresM ms (hm ▸ hms)) hS.wf wf₁
      walked := fun i j ms ct hms hct => by
        rw [hE]; exact v.walked R hS hg i j ms ct hms hct }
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
