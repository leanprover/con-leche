module

public import ConLeche.Unique.View
public import ConLeche.Verify.Inductives.BlockSpec
import ConLeche.Verify.Inductives.BlockWF
import ConLeche.Verify.BridgeWfImp
import ConLeche.Model.Inductives.BlockFormers
import ConLeche.Model.Inductives.BlockCtors

public section

/-!
# The acceptance theorem, first slice (task #646)

An accepted block's run (`RunView`, with the generated-recursor stage `R`) yields its
declarative description `RunView.spec` (`BlockSpec`), and `RunView.specWF` proves `SpecWF` of it;
`RunView.installed` says the installed environment is the spec's.  `accept` is the statement
without the run: an accepted block has a spec, well formed, installed as `env₂`.

The proof reads run lemmas that sit in `Model/Inductives` although they need no model
(`blockInds_keeps`, `ctorRun_at`, `blkMem_getElem?`); that is why this module is in the
uniqueness tier for now.  DESIGN task #646's phase 2 moves those lemmas, `RunView` and this
theorem to `Verify/Inductives`.
-/

namespace ConLeche.Unique
open ConLeche.Model
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal BlockShape BlockSpec SpecWF ProjTable
  pureOps mkFEnv)

variable {env env₂ : Env} {block : List ConstantInfo} {p₀ : BlockShape}

/-- **The spec of an accepted block's run.** -/
@[expose] def RunView.spec (v : RunView env block p₀ env₂)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out) : BlockSpec :=
  ⟨v.p₁, v.isRec, R.g, v.rd.recCls, R.cvGs, v.out⟩

/-- The spec's formers' environment is the run's. -/
theorem RunView.spec_env₁ (v : RunView env block p₀ env₂) (R) :
    (v.spec R).env₁ env = v.env₁ := by
  obtain ⟨hm, -, -, -, -, he⟩ := blockInds_keeps v.hInd
  rw [he, ← hm]; rfl

/-- The spec's constructors' environment is the run's. -/
theorem RunView.spec_envC (v : RunView env block p₀ env₂) (R) :
    (v.spec R).envC env = ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁ := by
  rw [BlockSpec.envC, v.spec_env₁ R]; rfl

/-- **The installed environment is the spec's.** -/
theorem RunView.installed (v : RunView env block p₀ env₂) (R) :
    env₂ = (v.spec R).installed env v.Q := by
  rw [BlockSpec.installed, v.spec_envC R]; exact v.hfin

/-- **The acceptance theorem, first slice**: the spec of an accepted block's run is well formed
(given the pre-block environment's well-formedness). -/
theorem RunView.specWF (v : RunView env block p₀ env₂) (R) (hwf : ConLeche.EnvWF env) :
    SpecWF env (v.spec R) := by
  obtain ⟨hm, hn, hl, hnm, -, -⟩ := blockInds_keeps v.hInd
  have hac : v.p₁.allCtors = v.p.allCtors := by
    simp only [BlockShape.allCtors, hm]
  have hE := v.spec_env₁ R
  have hC := v.spec_envC R
  have wf₁ : ConLeche.EnvWF v.env₁ :=
    (ConLeche.direct_block_inds_wf hwf (fun ms hms => (v.hAt ms hms).declaredWF) v.hInd).1
  have wfC : ConLeche.EnvWF (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁) :=
    ConLeche.direct_block_ctors_wf wf₁ v.hCtors
  obtain ⟨hcvR, hchk⟩ := ConLeche.classStreamRecs_checked R.hcvRis
  have hlenG := (ConLeche.classRecTysOk_run R.hcvGs).1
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
      recChecked := ?_ }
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
    have hwfT := ConLeche.checkConstantVal_typeWF hchkC
    have hname : v.p₁.memberNames.getD c .anonymous = ms.cvT.name := by
      simp only [BlockShape.memberNames, List.getD_eq_getElem?_getD, List.getElem?_map, hms]
      rfl
    rw [hbc, hname] at hst
    rw [hbc] at hchkC hwfT
    show ConLeche.checkConstantVal _ ((v.spec R).env₁ env) _ = _ ∧ _
    rw [hE]
    exact ⟨hchkC, hwfT.2.2.2, hwfT.1, bs, es, hst⟩
  · intro i rc hi
    change v.p₁.recs[i]? = some rc at hi
    have hcv : (v.p₁.recs.map (·.cvR))[i]? = some rc.cvR := by
      rw [List.getElem?_map, hi]; rfl
    rw [← hcvR] at hcv
    obtain ⟨c, cvG, hc, hg, hrun, hdq⟩ := ConLeche.classRecTysOk_defeq R.hcvGs i rc rc.cvR hi hcv
    refine ⟨c, cvG, hc, hg, ?_, ?_⟩
    · show Nonempty (ConLeche.ClassRecTyRun .verified (mkFEnv ((v.spec R).envC env)) _ _ _ _ _)
      rw [hC]; exact hrun
    · show ConLeche.isDefEqCore .verified false ((v.spec R).envC env) 0 _ _ = _
      rw [hC]; exact hdq
  · intro rc hrc
    obtain ⟨a, b, c, h⟩ := hchk rc hrc
    exact ⟨a, b, c, by show ConLeche.checkConstantVal _ ((v.spec R).envC env) _ _ _ _ = _; rw [hC]; exact h⟩

/-- **The acceptance theorem, first slice, without the run**: an accepted block (recognised as
`p₀`, unreserved, its run `BlockRun`, over a well-formed environment) has a well-formed spec
whose parameters and stream records are the recognised block's, installed as `env₂`. -/
theorem accept {nPd : Nat} (hdp : ConLeche.readBlock nPd block = .ok p₀)
    (hres : ∀ c ∈ block, ConLeche.reservedBasisNames.contains c.name = false)
    (hrun : ConLeche.Semantics.BlockRun env block p₀ env₂) (hwf : ConLeche.EnvWF env) :
    ∃ s : BlockSpec, SpecWF env s ∧ s.p.nP = p₀.nP ∧ s.p.recs = p₀.recs ∧
      s.p.allCtors = p₀.allCtors ∧ ∃ Q, env₂ = s.installed env Q := by
  obtain ⟨v⟩ := blockRun_view hdp hres hrun
  obtain ⟨R⟩ := ConLeche.genRecCheck_run v.hRec
  obtain ⟨hm, hn, -, -, -, -⟩ := blockInds_keeps v.hInd
  refine ⟨v.spec R, v.specWF R hwf, ?_, ?_, ?_, v.Q, v.installed R⟩
  · exact hn.trans v.hpnP
  · exact v.hrecs₁.trans v.hprecs
  · show v.p₁.allCtors = _
    simp only [BlockShape.allCtors, hm]
    exact v.hpall

end ConLeche.Unique
