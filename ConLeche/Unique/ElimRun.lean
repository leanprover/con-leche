module

public import ConLeche.Unique.IotaRun
import ConLeche.Unique.IotaIdx
import ConLeche.Model.RuleEqsSound
import ConLeche.Model.IotaReadSem
import ConLeche.Model.BasisRename
import ConLeche.Model.Inductives.GenRuleSyn
import ConLeche.Model.Inductives.GenRecAssembly
import ConLeche.Model.Inductives.BlockFormers
import ConLeche.Verify.IsModelRecords
import ConLeche.Verify.Shift
import ConLeche.Verify.Inductives.ClassGenScope
import ConLeche.Verify.Inductives.IotaRead
import ConLeche.Verify.Inductives.GenRecRun
public import ConLeche.Verify.Inductives.BlockAccept
import ConLeche.Verify.InferLemmas
import ConLeche.Model.Inductives.GenExtraRows

public section

/-!
# The generated recursors as an eliminator, from the run (task #643)

`readElim` (`ReadPres.lean`) takes the generated rules' equations on values (`hι`); this module
supplies them for a plain block from the run (`RunView.iotaRun`): per class `t` and constructor
`j`, the stream recursor the rules call at `t` (`classRecOf`), its rule `j` (`RunView.ruleAt`),
read through the constructor (`blockReadsOk`) and held in the model (`RuleHolds`), is
`iota_of_ruleHolds`' equation, with the indices read by `ctorIdx_eval`.

The facts of the installed block are its spec's (`RunView.specWF`, from the pre-block
environment's stored facts `hSF`) and the declaration step's ι reading check (`hreads`,
`acceptDecl`); the annotated arm's field transfer (`AnnFit`) is a typing fact in the model, taken
as a hypothesis.
-/

namespace ConLeche.Unique

open ConLeche.SetTheory ConLeche.Sem ConLeche.SetModel ConLeche.Model
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq)
open ConLeche (Env Expr Name Level ClassGen ClassCtor ClassRead ConstantInfo BlockShape TargetMajor
  mkFEnv ρ₀ σ₀)

universe u

variable {V : Type u} [SetTheory V]

/-! ## The installed block's facts, from the spec

Each is a `SpecWF` fact of the run's spec (`RunView.specWF` at `RunView.genRunAt`, task #646),
whose generator, recursor classes and generated constants are the stage record `R`'s. -/

section Spec
variable {env env₂ : Env} {block : List ConstantInfo} {p₀ : BlockShape}

/-- The generator is scoped. -/
theorem _root_.ConLeche.RunView.genScoped (v : RunView env block p₀ env₂)
    (hSF : ConLeche.Verify.StoredFacts env)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out) : ConLeche.ClassGenScoped R.g :=
  (v.specWF (v.genRunAt hSF R) hSF).genScoped

/-- **Every class of a plain block has a recursor** (`SpecWF.memberRec`: every class is a
member's). -/
theorem _root_.ConLeche.RunView.classRec (v : RunView env block p₀ env₂)
    (hSF : ConLeche.Verify.StoredFacts env)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out) (hplainB : ∀ M ∈ v.Ms, M.member.isSome = true) :
    ∀ t, t < R.g.cls.length → (ConLeche.classRecOf v.rd.recCls R.cvGs t).isSome = true := by
  intro t ht
  obtain ⟨hlN, hallN⟩ := ConLeche.classesNfs_run R.hMs
  have htl : t < v.Ms.length := by
    have : R.g.cls.length = R.Ms.length := rfl
    omega
  obtain ⟨nfs, hMt, -⟩ := hallN t _ (List.getElem?_eq_getElem htl)
  obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.mp (hplainB _ (List.getElem_mem htl))
  refine (v.specWF (v.genRunAt hSF R) hSF).memberRec (c := t) (t := t') ht ?_
  show (R.Ms.getD t default).member = some t'
  rw [List.getD_eq_getElem?_getD, hMt]
  exact ht'

theorem _root_.ConLeche.RunView.allCtors_at (v : RunView env block p₀ env₂) :
    ∀ c ∈ v.p₁.allCtors, ∃ (i j : Nat) (ms : ConLeche.MemberShape),
      v.p₁.members[i]? = some ms ∧ ms.ctors[j]? = some c := by
  intro c hc
  obtain ⟨l, hl, hcl⟩ := List.mem_flatten.mp hc
  obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hl
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hms
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hcl
  exact ⟨i, j, ms, hi, hj⟩

/-- **The installed environment stores the block's constructors as such**
(`SpecWF.ctorFind_installed`). -/
theorem _root_.ConLeche.RunView.ctorStored (v : RunView env block p₀ env₂)
    (hSF : ConLeche.Verify.StoredFacts env)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out) : ∀ c ∈ v.p₁.allCtors, ∃ T, env₂.find? c.1.name = some (.ctorInfo c.1 v.p₁.nP c.2 T) := by
  have W := v.specWF (v.genRunAt hSF R) hSF
  intro c hc
  obtain ⟨i, j, ms, hi, hj⟩ := v.allCtors_at c hc
  refine ⟨ms.cvT.name, ?_⟩
  have h := W.ctorFind_installed v.Q (List.mem_of_getElem? hi) (List.mem_of_getElem? hj)
  rw [← v.installed (v.genRunAt hSF R)] at h
  exact h

/-- **The block's constructor types are closed**, fvar-free, with `nP + nF` binders over a
constant-headed conclusion (`SpecWF.ctor`). -/
theorem _root_.ConLeche.RunView.ctorClosed (v : RunView env block p₀ env₂)
    (hSF : ConLeche.Verify.StoredFacts env)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out) : ∀ c ∈ v.p₁.allCtors, c.1.type.looseBVarsBounded 0 = true ∧
      c.1.type.hasFvar = false ∧ (c.1.type.stripPis (v.p₁.nP + c.2)).isSome = true ∧
      ∃ I us, (piBody (v.p₁.nP + c.2) c.1.type).getAppFn = .const I us := by
  have W := v.specWF (v.genRunAt hSF R) hSF
  intro c hc
  obtain ⟨i, j, ms, hi, hj⟩ := v.allCtors_at c hc
  obtain ⟨hok, bs, es, hst⟩ := W.ctor i j ms c hi hj
  simp only [RunView.spec] at hst
  refine ⟨hok.closed, hok.noFvar, by rw [hst]; rfl, ms.cvT.name, v.p₁.lps.map .param, ?_⟩
  rw [ConLeche.Model.piBody_of_stripPis _ _ hst, ConLeche.Expr.getAppFn_mkAppN]
  rfl

/-- **The stream rules' right-hand sides are closed** (`SpecWF.rhsClosed`). -/
theorem _root_.ConLeche.RunView.rhsClosed (v : RunView env block p₀ env₂)
    (hSF : ConLeche.Verify.StoredFacts env)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out) : ∀ rc ∈ v.p₁.recs, ∀ rl ∈ rc.rules, rl.rhs.looseBVarsBounded 0 = true :=
  (v.specWF (v.genRunAt hSF R) hSF).rhsClosed

end Spec

/-- **The annotated arm's field transfer** (a typing fact in `M'`, hypothesis for now): where a
plain rule's stream field domains are the constructor's up to consumed annotations, a fit of
the constructor's at a prefix spine is a fit of the stream's. -/
@[expose] def AnnFit (M' : Name → List Nat → V) (f : Name → Option ConstantInfo)
    (recs : List ConLeche.RecShape) : Prop :=
  ∀ rc ∈ recs, ∀ (i : Nat) (rl : ConLeche.RecRule) (p' : ConLeche.IotaParts)
    (cvj : ConLeche.ConstantVal) (cnP : Nat) (p : ConLeche.IotaParts),
    rc.rules[i]? = some rl →
    ConLeche.iotaPartsOf rc.cvR rc.mI rc.rP i rl = some p' →
    ConLeche.iotaPartsAt cvj cnP rc.mI rc.rP { rl with fire := .plain } = some p →
    ConLeche.listRel (ConLeche.annEq f) p'.fieldDoms p.fieldDoms = true →
    ∀ (φ : Name → Nat) (xs : List V) (b b' : Expr) (vs : List V),
      FitsS (evalTele M' φ σ₀ p.fieldDoms.length (pushList xs ρ₀) (p.fieldDoms.foldr .forallE b)) vs →
      FitsS (evalTele M' φ σ₀ p'.fieldDoms.length (pushList xs ρ₀) (p'.fieldDoms.foldr .forallE b')) vs

/-- A rule read off the recursor's type has a frame. -/
theorem iotaPartsOf_frame {cv : ConLeche.ConstantVal} {mI rP i : Nat} {rl : ConLeche.RecRule}
    {p' : ConLeche.IotaParts} (h : ConLeche.iotaPartsOf cv mI rP i rl = some p') :
    ∃ pre doms body, ConLeche.iotaFrame cv mI rP = some (pre, doms, body) := by
  unfold ConLeche.iotaPartsOf at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨pre, doms, body⟩, h1, -⟩ := h
  exact ⟨pre, doms, body, h1⟩

/-- A rule read through its constructor is at the rule's constructor levels. -/
theorem iotaPartsAt_us {cvj : ConLeche.ConstantVal} {cnP mI rP : Nat} {rl : ConLeche.RecRule}
    {p : ConLeche.IotaParts} (h : ConLeche.iotaPartsAt cvj cnP mI rP rl = some p) :
    p.us = rl.ctorLevels cvj.levelParams := by
  unfold ConLeche.iotaPartsAt at h
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨-, -, -, -, -, -, rfl⟩ := h
  rfl

/-- **The generated rules' equations on values, from the run** (`readElim`'s `hι`, plain block):
in a model `M'` of the block's stream recursors (`hty`, `hrhsE`, `htele`: `RunView.reads`;
`hRH`: `RunView.inputs`' rules) at the family's level parameters `lpsR`, every class's
constructor rule holds on values. -/
theorem _root_.ConLeche.RunView.iotaRun {env env₂ : Env} {block : List ConstantInfo} {p₀ : BlockShape}
    (v : RunView env block p₀ env₂)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out)
    (hSF : ConLeche.Verify.StoredFacts env)
    (hreads : ConLeche.blockReadsOk env₂.find? p₀ = .ok ()) (hplainB : ∀ M ∈ v.Ms, M.member.isSome = true)
    {G : Sig V} {lpsR : List Name}
    (L : Layout R.g G (ConLeche.classRecOf v.rd.recCls R.cvGs) (lpsR.map Level.param))
    (M' : Name → List Nat → V)
    (hty : ∀ (j : Nat) (rc : ConLeche.RecShape) (g : ConLeche.ConstantVal × TargetMajor × List Expr),
      v.p₁.recs[j]? = some rc → v.out[j]? = some g →
        g.1.name = rc.cvR.name ∧ g.1.levelParams = rc.cvR.levelParams ∧
        (∀ φ : Name → Nat, eval M' φ σ₀ ρ₀ rc.cvR.type = eval M' φ σ₀ ρ₀ g.1.type) ∧
        ∃ c, v.rd.recCls[j]? = some c ∧
          Nonempty (ConLeche.ClassRecTyRun .verified
            (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) R.g v.p₁.k rc c
            g.1))
    (hrhsE : ∀ (j : Nat) (rc : ConLeche.RecShape) (g : ConLeche.ConstantVal × TargetMajor × List Expr),
      v.p₁.recs[j]? = some rc → v.out[j]? = some g →
      ∀ (i : Nat) (r : ConLeche.RecRule) (gi : Expr), rc.rules[i]? = some r →
        g.2.2[i]? = some gi → ∀ φ : Name → Nat,
          eval M' φ σ₀ ρ₀ r.rhs = eval M' φ σ₀ ρ₀ gi)
    (htele : ∀ (j : Nat) (rc : ConLeche.RecShape) (g : ConLeche.ConstantVal × TargetMajor × List Expr),
      v.p₁.recs[j]? = some rc → v.out[j]? = some g → ∀ (φ : Name → Nat) (k : Nat),
        k ≤ rc.mI + 1 →
        TeleEq (evalTele M' φ σ₀ k ρ₀ rc.cvR.type) (evalTele M' φ σ₀ k ρ₀ g.1.type))
    (hlpsR : ∀ rc ∈ v.p₁.recs, rc.cvR.levelParams = lpsR) (hnd : lpsR.Nodup)
    {vals : List Nat} (hvl : vals.length = lpsR.length)
    (hRH : ∀ rc ∈ v.p₁.recs, ∀ i rl, rc.rules[i]? = some rl →
      ConLeche.RuleHolds V M' (Level.assign lpsR vals) rc.cvR rc.mI rc.rP i rl)
    (hann : AnnFit M' env₂.find? v.p₁.recs) {ps : List V} :
    ∀ t j, t < G.K → j < G.nC t → ∀ rhs,
      ConLeche.classGenRule R.g (ConLeche.classRecOf v.rd.recCls R.cvGs) (lpsR.map Level.param) t
        (ctorAt R.g t j) = some rhs → ∀ xs fs,
      FitsS (openTele M' (Level.assign lpsR vals) ρ₀ σ₀ 0 R.g.pre) xs → xs.take R.g.nP = ps →
      FitsS (evalTele M' (Level.assign lpsR vals) (setFs σ₀ 0 xs) (ctorAt R.g t j).nF ρ₀
        (ctorAt R.g t j).tyD) fs →
      appList (recVal M' v.rd.recCls R.cvGs vals t)
          (xs ++ (((ctorRes R.g (ctorAt R.g t j)).getAppArgs.drop
            (R.g.cls.getD t default).nPc).map
              (eval M' (Level.assign lpsR vals) (setFs σ₀ 0 (xs ++ fs)) ρ₀) ++
          [appList (M' (ctorAt R.g t j).cv.name
              ((R.g.cls.getD t default).lvls.map (Level.eval (Level.assign lpsR vals))))
            ((R.g.cls.getD t default).ds.map
              (eval M' (Level.assign lpsR vals) (setFs σ₀ 0 xs) ρ₀) ++ fs)])) =
        appList (eval M' (Level.assign lpsR vals) σ₀ ρ₀ rhs) (xs ++ fs) := by
  intro t j ht hj rhs hrule xs fs hxs htake hfs
  have hts := L.lt_slots ht
  have htK : t < R.g.cls.length := L.hK ▸ ht
  -- the class's constructor `j`
  have hxget := ctorAt_getElem? hts (L.nC t ht ▸ hj)
  generalize ctorAt R.g t j = x at hrule hfs hxget ⊢
  -- the stream recursor the rules call at `t`
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (v.classRec hSF R hplainB t htK)
  obtain ⟨r, rc, hrc, hr, hnm, o, ho, -⟩ := v.recCall R M' hty t n hn
  obtain ⟨-, hlo, hev, c', hc', ⟨T⟩⟩ := hty r rc o hr ho
  obtain rfl : t = c' := Option.some.inj (hrc.symm.trans hc')
  have hrcm : rc ∈ v.p₁.recs := List.mem_of_getElem? hr
  have hlp := hlpsR rc hrcm
  obtain ⟨rl, gen, ctor, hrl, hctor, hnf, hgen, hcg, hMt, hctorj, hxcv, hxnF, hD⟩ :=
    v.ruleAt R hr ho hrc hxget
  rw [hlo, hlp] at hcg
  obtain rfl : rhs = gen := Option.some.inj (hrule.symm.trans hcg)
  -- a member class
  generalize hcls : R.g.cls.getD t default = cls at hMt hctorj hD T ⊢
  have hmem : cls.member.isSome = true := by
    obtain ⟨hlN, hallN⟩ := ConLeche.classesNfs_run R.hMs
    have htl : t < v.Ms.length := by
      have := (List.getElem?_eq_some_iff.mp hMt).1; omega
    obtain ⟨nfs, hMt', -⟩ := hallN t _ (List.getElem?_eq_getElem htl)
    obtain rfl := Option.some.inj (hMt.symm.trans hMt')
    exact hplainB v.Ms[t] (List.getElem_mem htl)
  obtain ⟨ms, hms, hclv, hcds, hcnPc, hcctors, i, hmi, hmsi, -⟩ := v.memberCls hSF R hMt hmem
  have hctorA : ctor ∈ v.p₁.allCtors := by
    rw [hcctors] at hctorj
    exact List.mem_flatten.mpr ⟨ms.ctors, List.mem_map_of_mem hms, List.mem_of_getElem? hctorj⟩
  obtain ⟨hkm, -, hklps, -, -, -⟩ := blockInds_keeps v.hInd
  -- the rule reads through its constructor
  have hfire : ConLeche.recFire p₀ rc = .plain := by
    have htgt := T.htgt
    rw [hcls, hmi] at htgt
    have hik : i < v.p₁.members.length := (List.getElem?_eq_some_iff.mp hmsi).1
    have hk0 : v.p₁.members.length = p₀.members.length := by
      rw [hkm]; simpa using congrArg List.length v.hpdecl
    unfold ConLeche.recFire
    rw [ite_eq_left (show rc.tgt < p₀.k by
      show rc.tgt < p₀.members.length; rw [htgt]; simp; omega)]
  have hrc₀ : rc ∈ p₀.recs := by rw [← v.hprecs, ← v.hrecs₁]; exact hrcm
  have hRB := ConLeche.blockReadsOk_reads hreads _ (ConLeche.mem_blockRecs p₀ hrc₀) _ _ _ _ _ rfl
    j { rl with fire := .plain } (by rw [List.getElem?_map, hrl, hfire]; rfl)
  obtain ⟨p', cvj, cnP, nF, Tn, p, hp', hfc, hp, hidx, hus, hps, harm⟩ := ConLeche.ruleReadsB_inv hRB
  obtain ⟨Tc, hTc⟩ := v.ctorStored hSF R ctor hctorA
  rw [show ({ rl with fire := .plain } : ConLeche.RecRule).ctor = ctor.1.name by
    show rl.ctor = _; rw [hctor, hxcv], hTc] at hfc
  simp only [Option.some.injEq, ConstantInfo.ctorInfo.injEq] at hfc
  obtain ⟨rfl, rfl, -, -⟩ := hfc
  -- the pieces `iota_of_ruleHolds` reads
  obtain ⟨pre, doms, body, hf⟩ := iotaPartsOf_frame hp'
  have hnfl : ({ rl with fire := .plain } : ConLeche.RecRule).nfields = ctor.2 := by
    show rl.nfields = _; rw [hnf, hxnF]
  obtain ⟨hT0, hTf, hs, hch⟩ := v.ctorClosed hSF R ctor hctorA
  rw [← hnfl] at hs hch
  have hD' : ConLeche.instPisWith cls.ds ctor.1.type = some x.tyD := by
    have : ConLeche.targetCtorAt cls ctor.1 = ctor.1.type := by
      unfold ConLeche.targetCtorAt; rw [hmi]
    rwa [this] at hD
  obtain ⟨hpl, hpv⟩ := v.params_fvars
  have hdb : ∀ a ∈ cls.ds, a.looseBVarsBounded 0 = true := by
    intro a ha
    rw [hcds] at ha
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_take ha)
    obtain ⟨ty, he⟩ := hpv k _ (List.getElem?_eq_getElem hk)
    rw [he]; rfl
  have hdl : cls.ds.length = v.p₁.nP := by rw [hcds, List.length_take, hpl]; omega
  have hlv : p.us.map (Level.eval (Level.assign lpsR vals)) =
      cls.lvls.map (Level.eval (Level.assign lpsR vals)) := by
    have hcl : ctor.1.levelParams = v.p₁.lps := by
      rw [hklps]; refine v.hClps ctor ?_
      unfold BlockShape.allCtors at hctorA ⊢; rw [← hkm]; exact hctorA
    rw [iotaPartsAt_us hp, hclv, hcl]
    rfl
  have hRv : M' rc.cvR.name (rc.cvR.levelParams.map fun n =>
      Level.eval (Level.assign lpsR vals) (.param n)) = recVal M' v.rd.recCls R.cvGs vals t := by
    unfold recVal
    rw [hn, ← hnm, hlp]
    congr 1
    have := assign_map_param hnd hvl
    rw [List.map_map] at this
    exact this
  have hpl' := (ClassGen.prefixBinders_scoped L.hg L.hg.pre).1
  have hxl : xs.length = rc.rP := by
    rw [T.hrP, ← hpl']
    have := hxs.length_eq
    simpa using this
  have hmot : R.g.nP + (ClassRead.motiveSlot ⟨R.g.slots, []⟩ t).getD 0 < R.g.pre.length := by
    obtain ⟨s', hs'⟩ := L.mot t ht
    have := ClassRead.motiveSlot_lt hs'
    rw [hs']; simp only [Option.getD_some] at this ⊢; omega
  have hx : FitsS (evalTele M' (Level.assign lpsR vals) σ₀ rc.rP ρ₀ rc.cvR.type) xs := by
    refine ((htele r rc o hr ho _ rc.rP (by rw [T.hmI]; omega)).fitsS_iff).mpr ?_
    rw [T.type_eq, T.hrP, ← hpl', evalTele_classGenRecTy_pre L.hg T.hgty hmot σ₀ ρ₀]
    exact hxs
  have hdv : cls.ds.map (eval M' (Level.assign lpsR vals) (setFs σ₀ 0 xs) ρ₀) =
      xs.take v.p₁.nP := by
    rw [hcds]; exact v.params_eval (by rw [hxl, T.hrP]; exact Nat.le_add_right _ _) ρ₀
  have hfit : ∀ (b b' : Expr) (vs : List V),
      FitsS (evalTele M' (Level.assign lpsR vals) σ₀ p.fieldDoms.length (pushList xs ρ₀)
        (p.fieldDoms.foldr .forallE b)) vs →
      FitsS (evalTele M' (Level.assign lpsR vals) σ₀ p'.fieldDoms.length (pushList xs ρ₀)
        (p'.fieldDoms.foldr .forallE b')) vs := by
    intro b b' vs h
    rcases harm with hl | ⟨-, -, ha⟩
    · exact fitsS_lvlEq_rev _ _ b' b hl h
    · exact hann rc hrcm j rl p' ctor.1 v.p₁.nP p hrl hp' hp ha _ xs b b' vs h
  have hxT : x ∈ R.g.ctors.getD t [] := List.mem_of_getElem? hxget
  obtain ⟨-, fvs, res, -, -, -, -, hop, -⟩ := classGenRule_spec hrule
  have hres : ctorRes R.g x = res := by unfold ctorRes; rw [hop]; rfl
  have htyF : Expr.fvarsBelow rc.rP x.tyD := by
    rw [T.hrP]
    exact ConLeche.Expr.fvarsBelow_mono (Nat.le_add_right _ _) (L.hg.tyD t x hxT).1.fvarsBelow
  have hfl : fs.length = ({ rl with fire := .plain } : ConLeche.RecRule).nfields := by
    rw [hfs.length_eq]; exact hnf.symm
  rw [show x.nF = ({ rl with fire := .plain } : ConLeche.RecRule).nfields from hnf.symm,
    hpl', ← T.hrP] at hop
  have hiv := ctorIdx_eval (M := M') (φ := Level.assign lpsR vals) hp rfl hT0 hTf hs hch hD'
    hdb hdl htyF hxl hfl hdv hop
  rw [hres, hcnPc]
  exact iota_of_ruleHolds (rl := { rl with fire := .plain }) hf (hRH rc hrcm j rl hrl) hp' hp rfl hidx hus hps hT0 hTf hs hD' hdb hdl
    hnf.symm (v.rhsClosed hSF R rc hrcm rl (List.mem_of_getElem? hrl)) hctor hlv hRv
    (hrhsE r rc o hr ho j rl rhs hrl hgen _) hfit hxl hx hdv hfs hiv

/-- **The plain block's generated recursors present an eliminator in `M'`** (`readElim` from the
run): the stream recursors' values (`recVal`) at the family's level values `vals`, with the
run's facts as in `RunView.iotaRun` and the recursors in their types (`hRm`). -/
theorem _root_.ConLeche.RunView.readElimRun {env env₂ : Env} {block : List ConstantInfo} {p₀ : BlockShape}
    (v : RunView env block p₀ env₂)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out)
    (hSF : ConLeche.Verify.StoredFacts env)
    (hreads : ConLeche.blockReadsOk env₂.find? p₀ = .ok ()) (hplainB : ∀ M ∈ v.Ms, M.member.isSome = true)
    {G : Sig V} {A : Alg G} {lpsR : List Name}
    (L : Layout R.g G (ConLeche.classRecOf v.rd.recCls R.cvGs) (lpsR.map Level.param))
    (M' : Name → List Nat → V)
    (hty : ∀ (j : Nat) (rc : ConLeche.RecShape) (g : ConLeche.ConstantVal × TargetMajor × List Expr),
      v.p₁.recs[j]? = some rc → v.out[j]? = some g →
        g.1.name = rc.cvR.name ∧ g.1.levelParams = rc.cvR.levelParams ∧
        (∀ φ : Name → Nat, eval M' φ σ₀ ρ₀ rc.cvR.type = eval M' φ σ₀ ρ₀ g.1.type) ∧
        ∃ c, v.rd.recCls[j]? = some c ∧
          Nonempty (ConLeche.ClassRecTyRun .verified
            (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) R.g v.p₁.k rc c
            g.1))
    (hrhsE : ∀ (j : Nat) (rc : ConLeche.RecShape) (g : ConLeche.ConstantVal × TargetMajor × List Expr),
      v.p₁.recs[j]? = some rc → v.out[j]? = some g →
      ∀ (i : Nat) (r : ConLeche.RecRule) (gi : Expr), rc.rules[i]? = some r →
        g.2.2[i]? = some gi → ∀ φ : Name → Nat,
          eval M' φ σ₀ ρ₀ r.rhs = eval M' φ σ₀ ρ₀ gi)
    (htele : ∀ (j : Nat) (rc : ConLeche.RecShape) (g : ConLeche.ConstantVal × TargetMajor × List Expr),
      v.p₁.recs[j]? = some rc → v.out[j]? = some g → ∀ (φ : Name → Nat) (k : Nat),
        k ≤ rc.mI + 1 →
        TeleEq (evalTele M' φ σ₀ k ρ₀ rc.cvR.type) (evalTele M' φ σ₀ k ρ₀ g.1.type))
    (hRm : ∀ rc ∈ v.p₁.recs, ∀ vals : List Nat, vals.length = rc.cvR.levelParams.length →
      M' rc.cvR.name vals ∈ˢ eval M' (Level.assign rc.cvR.levelParams vals) σ₀ ρ₀ rc.cvR.type)
    (hlpsR : ∀ rc ∈ v.p₁.recs, rc.cvR.levelParams = lpsR) (hnd : lpsR.Nodup)
    {vals : List Nat} (hvl : vals.length = lpsR.length)
    (hRH : ∀ rc ∈ v.p₁.recs, ∀ i rl, rc.rules[i]? = some rl →
      ConLeche.RuleHolds V M' (Level.assign lpsR vals) rc.cvR rc.mI rc.rP i rl)
    (hann : AnnFit M' env₂.find? v.p₁.recs) {ps : List V} (hps : ps.length = R.g.nP)
    (hpar : ∀ k, k < R.g.nP → ps.getD k empty ∈ˢ
      eval M' (Level.assign lpsR vals) (setFs σ₀ 0 ps) ρ₀ (R.g.pre.getD k default))
    (hX : ∀ t is, A.X t is = rX M' (Level.assign lpsR vals) R.g ps t is) :
    (readPres M' (Level.assign lpsR vals) R.g ps G A).Elim
      (Level.eval (Level.assign lpsR vals) R.g.elim) := by
  obtain ⟨hR, hN⟩ := v.recVals R M' hty hRm hlpsR hnd hvl
  refine readElim L hps hpar hX (recVal M' v.rd.recCls R.cvGs vals)
    (fun t ht => hR t (v.classRec hSF R hplainB t (L.hK ▸ ht))) hN ?_
  intro t j ht hj rhs hrule xs fs hxs htake hfs
  exact v.iotaRun R hSF hreads hplainB L M' hty hrhsE htele hlpsR hnd hvl hRH hann t j ht hj rhs hrule xs fs
    hxs htake hfs

end ConLeche.Unique
