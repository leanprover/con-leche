module

import ConLeche.Unique.Bare
import ConLeche.Unique.RecTy
import ConLeche.Verify.Inductives.BlockRunView
public import ConLeche.Model.Inductives.BlockStep
import ConLeche.Unique.Extend
public import ConLeche.Verify.Inductives.TargetAuxFire
import ConLeche.Model.Capstone
import ConLeche.Model.Inductives.GenRecTyping
import ConLeche.Verify.CheckerF
import ConLeche.Verify.Cached.GenRecC
import ConLeche.Verify.Cached.PureRun

public section

/-!
# The stream's recursors read in another model of the block (task #643)

At the constructors' environment `envC`, a valuation `M'` agreeing with an `EnvModel` of
`envC` and holding every generated recursor name in its generated type reads each stream rule's
right-hand side as the generated rule's (`streamRhs_agree`): the comparison environment
(`consBlockRecsBare`) is modelled with `M'`'s recursors (`bareRecs_leaves`), the check is read
there (`streamRhs_eval`), and both sides resolve at that environment, where the model is `M'`.
-/

namespace ConLeche.Unique
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.Model
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal BlockShape TargetMajor σ₀ ρ₀ pureOps
  mkFEnv)

universe w

variable {V : Type w} [SetTheory V]

/-- Every generated recursor passed a constant's check (`genRecCheck_bareWF`'s first step). -/
theorem genRecCheck_outOk {fe : ConLeche.FEnv} {p : BlockShape} {nb : Bool}
    {params : List Expr} {tbl : List ConLeche.NestCtorNf} {rd : ConLeche.ClassRead}
    {Ms : List TargetMajor} {block : List ConstantInfo}
    {out : List (ConstantVal × TargetMajor × List Expr)}
    (h : ConLeche.genRecCheck (pureOps .verified) fe p nb params tbl rd Ms block = .ok out) :
    ∀ o ∈ out, ConLeche.classConstOk (pureOps .verified) fe o.1 = .ok () := by
  obtain ⟨R⟩ := ConLeche.genRecCheck_run h
  obtain ⟨hlenG, hallG⟩ := ConLeche.classRecTysOk_run R.hcvGs
  obtain ⟨hlenO, hallO⟩ := ConLeche.classRecsRulesOk_run R.hrules
  intro o ho
  obtain ⟨i, hi⟩ := List.getElem?_of_mem ho
  have hil : i < out.length := (List.getElem?_eq_some_iff.mp hi).1
  have hir : i < p.recs.length := by rw [← hlenG]; omega
  obtain ⟨c, cvG, hc, hG, ⟨T⟩⟩ := hallG i _ (List.getElem?_eq_getElem hir)
  obtain ⟨rhss, hoi, -⟩ := hallO i cvG c hG hc
  rw [hi] at hoi
  obtain rfl := Option.some.inj hoi
  exact T.hcv

/-- **The comparison environment, valued by `M'`'s recursors**: `M'` agrees with a model of the
constructors' environment there and holds every generated recursor in its generated type; then
the comparison environment (`consBlockRecsBare`) has a model that is `M'` on every name it
resolves. -/
theorem bareModel {envC : Env} (mC : EnvModel V envC) (hoffC : OffBase envC mC.M)
    {M' : Name → List Nat → V} (hag : AgreeOn envC mC.M M')
    {p : BlockShape} {nb : Bool} {params : List Expr} {tbl : List ConLeche.NestCtorNf}
    {rd : ConLeche.ClassRead} {Ms : List TargetMajor} {block : List ConstantInfo}
    {out : List (ConstantVal × TargetMajor × List Expr)}
    (hRec : ConLeche.genRecCheck (pureOps .verified) (mkFEnv envC) p nb params tbl rd Ms block
      = .ok out)
    (hpl : params.length = p.nP) (hMs : ∀ M ∈ Ms, ConLeche.ClassOutParams p.nP M)
    (hresR : ∀ rc ∈ p.recs, ConLeche.reservedBasisNames.contains rc.cvR.name = false)
    (hrow : ∀ g ∈ out, ∀ vals : List Nat, vals.length = g.1.levelParams.length →
      M' g.1.name vals ∈ˢ eval M' (Level.assign g.1.levelParams vals) σ₀ ρ₀ g.1.type) :
    ∃ mB : EnvModel V (ConLeche.consBlockRecsBare p 0 (out.map fun t => (t.1, t.2.1.nIdx)) envC),
      OffBase (ConLeche.consBlockRecsBare p 0 (out.map fun t => (t.1, t.2.1.nIdx)) envC) mB.M ∧
      AgreeOn (ConLeche.consBlockRecsBare p 0 (out.map fun t => (t.1, t.2.1.nIdx)) envC)
        mB.M M' ∧ AgreeOn envC mC.M mB.M := by
  have hfr := ConLeche.genRecCheck_out_fresh hRec
  have hndO : (out.map (·.1.name)).Nodup := by
    obtain ⟨RR⟩ := ConLeche.genRecCheck_run hRec
    rw [ConLeche.Cached.genRecCheck_out_names hRec]
    exact ConLeche.Cached.targetRecPins_nodup RR.pins
  have hresB : ∀ g ∈ out, ConLeche.reservedBasisNames.contains g.1.name = false := by
    intro g hg'
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hg'
    obtain ⟨hlenO, hcvO⟩ := ConLeche.Cached.genRecCheck_outCv hRec
    have hil : i < p.recs.length := by
      have := (List.getElem?_eq_some_iff.mp hi).1; omega
    rw [hcvO i _ g (List.getElem?_eq_getElem hil) hi]
    exact hresR _ (List.getElem_mem hil)
  obtain ⟨hfacts, -⟩ := ConLeche.Cached.genRecCheck_outFacts hRec hpl hMs
  have hok := genRecCheck_outOk hRec
  obtain ⟨mB, hMB, hagCB, hoffB⟩ := bareRecs_leaves mC hoffC hfr hndO
    (ConLeche.Cached.genRecCheck_out_unreserved hRec) hresB
    (ConLeche.Cached.genRecCheck_bareWF mC.wf hRec) (fun g hg => (hfacts g hg).2.2.1) M'
    (fun g hg vals _ => by
      have hcl := checkSound mC hoffC (Level.assign g.1.levelParams vals)
      have hW := classConstOk_wdTy mC.wf hcl.2.1 hcl.2.2.1 hcl.2.2.2.1 (hok g hg)
      refine ⟨hW, ?_⟩
      rw [eval_congr_M hag ρ₀ (hfacts g hg).2.2.1]
      exact hrow g hg vals ‹_›)
  refine ⟨mB, hoffB, fun n hn => ?_, hagCB⟩
  rw [hMB]
  by_cases ho : n ∈ out.map (·.1.name)
  · simp only [withRecs, ho, ↓reduceIte]
  · simp only [withRecs, ho, ↓reduceIte]
    refine hag n ?_
    rcases find?_consBlockRecsBare_pos (Option.get_mem hn) with h | ⟨j, t, hj, hnm, -⟩
    · rw [h]; rfl
    · exact absurd (hnm ▸ List.mem_map_of_mem (List.mem_of_getElem? hj)) ho

/-- **A stream rule's right-hand side is the generated one's in `M'`** (see the module
docstring): `M'` agrees with a model of the constructors' environment there and holds every
generated recursor in its generated type. -/
theorem streamRhs_agree {envC : Env} (mC : EnvModel V envC) (hoffC : OffBase envC mC.M)
    {M' : Name → List Nat → V} (hag : AgreeOn envC mC.M M')
    {p : BlockShape} {nb : Bool} {params : List Expr} {tbl : List ConLeche.NestCtorNf}
    {rd : ConLeche.ClassRead} {Ms : List TargetMajor} {block : List ConstantInfo}
    {out : List (ConstantVal × TargetMajor × List Expr)}
    (hRec : ConLeche.genRecCheck (pureOps .verified) (mkFEnv envC) p nb params tbl rd Ms block
      = .ok out)
    (hpl : params.length = p.nP) (hMs : ∀ M ∈ Ms, ConLeche.ClassOutParams p.nP M)
    (hresR : ∀ rc ∈ p.recs, ConLeche.reservedBasisNames.contains rc.cvR.name = false)
    (hS : ConLeche.streamRecsCheck (m := ConLeche.CheckM) (pureOps .verified)
      (mkFEnv (ConLeche.consBlockRecsBare p 0 (out.map fun t => (t.1, t.2.1.nIdx)) envC))
      p.recs out = .ok ())
    (hrow : ∀ g ∈ out, ∀ vals : List Nat, vals.length = g.1.levelParams.length →
      M' g.1.name vals ∈ˢ eval M' (Level.assign g.1.levelParams vals) σ₀ ρ₀ g.1.type)
    {j : Nat} {rc : ConLeche.RecShape} {g : ConstantVal × TargetMajor × List Expr}
    (hr : p.recs[j]? = some rc) (hg : out[j]? = some g)
    {i : Nat} {r : ConLeche.RecRule} {gi : Expr} (hri : rc.rules[i]? = some r)
    (hgi : g.2.2[i]? = some gi) (φ : Name → Nat) :
    eval M' φ σ₀ ρ₀ r.rhs = eval M' φ σ₀ ρ₀ gi := by
  obtain ⟨hfacts, -⟩ := ConLeche.Cached.genRecCheck_outFacts hRec hpl hMs
  obtain ⟨mB, hoffB, hagB, -⟩ := bareModel mC hoffC hag hRec hpl hMs hresR hrow
  have hgF := (hfacts g (List.mem_of_getElem? hg)).2.2.2.2 gi (List.mem_of_getElem? hgi)
  have hres : r.rhs.constsResolve
      (ConLeche.consBlockRecsBare p 0 (out.map fun t => (t.1, t.2.1.nIdx)) envC) = true := by
    obtain ⟨-, hall⟩ := ConLeche.streamRecsCheck_inv hS
    obtain ⟨-, -, hcmp⟩ := ConLeche.streamRecCheck_inv (hall j rc g hr hg)
    obtain ⟨-, hrules⟩ := ConLeche.streamRecCompare_inv hcmp
    obtain ⟨-, hallr⟩ := ConLeche.streamRulesCheck_inv hrules
    rcases (hallr i r gi hri hgi).2 with heq | hck
    · rw [heq]; exact hgF.2.2.1
    · rw [← ConLeche.constsResolveF_eq]
      exact (ConLeche.ruleAgree_inv hck).2.2.2.2.1
  rw [← eval_congr_M hagB ρ₀ hres, ← eval_congr_M hagB ρ₀ hgF.2.2.1]
  exact streamRhs_eval mB hoffB hS hr hg hri hgi hgF.2.2.2 φ

/-- **A stream recursor's type agrees binder-wise with the generated one in `M'`**: the
comparison stage (`streamRecCompare`) checks them equal, or binder by binder up to the major
(`recTyCheck`, read by `storedTy_sem` at the comparison environment's model); so their first
`k ≤ mI + 1` binders have one telescope of values. -/
theorem streamTy_tele {envC : Env} (mC : EnvModel V envC) (hoffC : OffBase envC mC.M)
    {M' : Name → List Nat → V} (hag : AgreeOn envC mC.M M')
    {p : BlockShape} {nb : Bool} {params : List Expr} {tbl : List ConLeche.NestCtorNf}
    {rd : ConLeche.ClassRead} {Ms : List TargetMajor} {block : List ConstantInfo}
    {out : List (ConstantVal × TargetMajor × List Expr)}
    (hRec : ConLeche.genRecCheck (pureOps .verified) (mkFEnv envC) p nb params tbl rd Ms block
      = .ok out)
    (hpl : params.length = p.nP) (hMs : ∀ M ∈ Ms, ConLeche.ClassOutParams p.nP M)
    (hresR : ∀ rc ∈ p.recs, ConLeche.reservedBasisNames.contains rc.cvR.name = false)
    (hS : ConLeche.streamRecsCheck (m := ConLeche.CheckM) (pureOps .verified)
      (mkFEnv (ConLeche.consBlockRecsBare p 0 (out.map fun t => (t.1, t.2.1.nIdx)) envC))
      p.recs out = .ok ())
    (hrow : ∀ g ∈ out, ∀ vals : List Nat, vals.length = g.1.levelParams.length →
      M' g.1.name vals ∈ˢ eval M' (Level.assign g.1.levelParams vals) σ₀ ρ₀ g.1.type)
    {j : Nat} {rc : ConLeche.RecShape} {g : ConstantVal × TargetMajor × List Expr}
    (hr : p.recs[j]? = some rc) (hg : out[j]? = some g) (φ : Name → Nat) {k : Nat}
    (hk : k ≤ rc.mI + 1) :
    SetTheory.Tower.TeleEq (evalTele M' φ σ₀ k ρ₀ rc.cvR.type) (evalTele M' φ σ₀ k ρ₀ g.1.type) := by
  obtain ⟨-, hall⟩ := ConLeche.streamRecsCheck_inv hS
  obtain ⟨-, -, hcmp⟩ := ConLeche.streamRecCheck_inv (hall j rc g hr hg)
  rcases (ConLeche.streamRecCompare_inv hcmp).1 with heq | hck
  · rw [heq]; exact SetTheory.Tower.TeleEq.refl _
  obtain ⟨hfacts, -⟩ := ConLeche.Cached.genRecCheck_outFacts hRec hpl hMs
  obtain ⟨mB, hoffB, hagB, hagCB⟩ := bareModel mC hoffC hag hRec hpl hMs hresR hrow
  have hgm := List.mem_of_getElem? hg
  have hGr := (hfacts g hgm).2.2.1
  have hGw : ∀ ψ : Name → Nat, WellDenotedTy mB.M ψ σ₀ ρ₀ g.1.type := fun ψ => by
    have hcl := checkSound mC hoffC ψ
    obtain ⟨hW, hT⟩ := classConstOk_wdTy mC.wf hcl.2.1 hcl.2.2.1 hcl.2.2.2.1
      (genRecCheck_outOk hRec g hgm)
    exact ⟨(WD_congr_M hagCB ρ₀ hGr).mp hW, by rwa [← eval_congr_M hagCB ρ₀ hGr]⟩
  obtain ⟨-, hsS, hsG, hte, -⟩ := storedTy_sem mB hoffB hck (hfacts g hgm).2.2.2.1 hGw φ
  have hSr : rc.cvR.type.constsResolve
      (ConLeche.consBlockRecsBare p 0 (out.map fun t => (t.1, t.2.1.nIdx)) envC) = true := by
    rw [← ConLeche.constsResolveF_eq]; exact (ConLeche.recTyCheck_inv hck).2.2.2.2.1
  have h := teleEq_evalTele_le _ k hk ρ₀ _ _ hsS hsG hte
  rwa [evalTele_congr_M hagB k ρ₀ hSr, ← evalTele_congr_M hagCB k ρ₀ hGr,
    evalTele_congr_M hag k ρ₀ hGr] at h

/-- The walk's parameters are the block's (`blockRecsWF`'s first step). -/
theorem _root_.ConLeche.RunView.hpl {env env₂ : Env} {block : List ConstantInfo} {p₀ : BlockShape}
    (v : RunView env block p₀ env₂) : v.ctx.params.length = v.p₁.nP := by
  obtain ⟨cvTa0, fvsP, rest, -, hop, h, -⟩ := ConLeche.blockNestCtx_inv v.hctx
  rw [h]; exact ConLeche.Verify.openPisAtFvars_length _ hop

/-- An outside class's parameters are the block's (`blockRecsWF`'s second step). -/
theorem _root_.ConLeche.RunView.hMs {env env₂ : Env} {block : List ConstantInfo} {p₀ : BlockShape}
    (v : RunView env block p₀ env₂) : ∀ M ∈ v.Ms, ConLeche.ClassOutParams v.p₁.nP M := by
  intro M hM
  obtain ⟨C⟩ := ConLeche.checkBlockClasses_run v.hcls
  obtain ⟨hlenK, hallK⟩ := ConLeche.classMajors_run C.hMs
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hM
  obtain ⟨key, hkey⟩ : ∃ key, C.keys[i]? = some key := by
    have := (List.getElem?_eq_some_iff.mp hi).1
    exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨M', hM', ⟨R⟩⟩ := hallK i key hkey
  obtain rfl := Option.some.inj (hi.symm.trans hM')
  cases R.major with
  | member => intro h; exact nomatch h
  | outside I us nPc nIdx ctors sI hfn ht hnq hct hdsLen hdsSc => exact fun _ => ⟨hdsLen, hdsSc⟩

/-- **The stream's recursors read in a model of the block** (task #643, handover item 1).
`M'` agrees with the pre-block model on its environment, holds the formers, the constructors
(the point off their level count) and the stream's recursors in their types.  Then each
generated recursor carries its stream recursor's name and level parameters, the two types have
one value in `M'`, and so do a stream rule's right-hand side and the generated rule's. -/
theorem _root_.ConLeche.RunView.reads {env env₂ : Env} {block : List ConstantInfo} {p₀ : BlockShape}
    (v : RunView env block p₀ env₂)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out)
    (m : EnvModel V env) (hoff : OffBase env m.M)
    (hcov : LfpCover m []) (M' : Name → List Nat → V) (hag : AgreeOn env m.M M')
    (hF : ∀ c, c < v.p₁.k → ∀ vals : List Nat, vals.length = v.p₁.lps.length →
      M' (blkMem v.p₁ c).cvT.name vals ∈ˢ
        eval M' (Level.assign v.p₁.lps vals) σ₀ ρ₀ (blkMem v.p₁ c).declared.type)
    (hC : ∀ c, c < v.p₁.k → ∀ j, j < (blkMem v.p₁ c).ctors.length → ∀ vals : List Nat,
      vals.length = v.p₁.lps.length →
      M' (blkCtor v.p₁ c j).1.name vals ∈ˢ
        eval M' (Level.assign v.p₁.lps vals) σ₀ ρ₀ (blkCtor v.p₁ c j).1.type)
    (hCoff : ∀ c, c < v.p₁.k → ∀ j, j < (blkMem v.p₁ c).ctors.length → ∀ vals : List Nat,
      vals.length ≠ v.p₁.lps.length → M' (blkCtor v.p₁ c j).1.name vals = pt)
    (hR : ∀ rc ∈ v.p₁.recs, ∀ vals : List Nat, vals.length = rc.cvR.levelParams.length →
      M' rc.cvR.name vals ∈ˢ eval M' (Level.assign rc.cvR.levelParams vals) σ₀ ρ₀ rc.cvR.type) :
    (∀ (j : Nat) (rc : ConLeche.RecShape) (g : ConstantVal × TargetMajor × List Expr),
      v.p₁.recs[j]? = some rc → v.out[j]? = some g →
        g.1.name = rc.cvR.name ∧ g.1.levelParams = rc.cvR.levelParams ∧
        (∀ φ : Name → Nat, eval M' φ σ₀ ρ₀ rc.cvR.type = eval M' φ σ₀ ρ₀ g.1.type) ∧
        ∃ c, v.rd.recCls[j]? = some c ∧
          Nonempty (ConLeche.ClassRecTyRun .verified
            (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) R.g v.p₁.k rc c
            g.1)) ∧
    (∀ (j : Nat) (rc : ConLeche.RecShape) (g : ConstantVal × TargetMajor × List Expr),
      v.p₁.recs[j]? = some rc → v.out[j]? = some g →
      ∀ (i : Nat) (r : ConLeche.RecRule) (gi : Expr), rc.rules[i]? = some r →
        g.2.2[i]? = some gi → ∀ φ : Name → Nat,
          eval M' φ σ₀ ρ₀ r.rhs = eval M' φ σ₀ ρ₀ gi) ∧
    (∀ (j : Nat) (rc : ConLeche.RecShape) (g : ConstantVal × TargetMajor × List Expr),
      v.p₁.recs[j]? = some rc → v.out[j]? = some g → ∀ (φ : Name → Nat) (k : Nat),
        k ≤ rc.mI + 1 →
        SetTheory.Tower.TeleEq (evalTele M' φ σ₀ k ρ₀ rc.cvR.type)
          (evalTele M' φ σ₀ k ρ₀ g.1.type)) := by
  obtain ⟨mC, -, -, -, hoffC, hagF⟩ := blockCtors_leaves m hoff hcov v.hInd v.hAt v.hlps v.hClps
    v.hresM v.hresC v.hnd v.hndC v.hCtors M' hag hF hC
  have hagC := hagF hCoff
  obtain ⟨-, hallO⟩ := ConLeche.classRecsRulesOk_run R.hrules
  have hty : ∀ (j : Nat) (rc : ConLeche.RecShape) (g : ConstantVal × TargetMajor × List Expr),
      v.p₁.recs[j]? = some rc → v.out[j]? = some g →
        g.1.name = rc.cvR.name ∧ g.1.levelParams = rc.cvR.levelParams ∧
        (∀ φ : Name → Nat, eval M' φ σ₀ ρ₀ rc.cvR.type = eval M' φ σ₀ ρ₀ g.1.type) ∧
        ∃ c, v.rd.recCls[j]? = some c ∧
          Nonempty (ConLeche.ClassRecTyRun .verified
            (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) R.g v.p₁.k rc c
            g.1) := by
    intro j rc g hr hg
    obtain ⟨c, cvG, hc, hG, hT, -, hn, hl, -⟩ := genStage_recTy_eval mC hoffC R hr
    obtain ⟨cvG', hG', -, -, -, hev⟩ := genStage_recTy_agree mC hoffC hagC R hr
    obtain rfl : cvG' = cvG := Option.some.inj (hG'.symm.trans hG)
    obtain ⟨rhss, hoi, -⟩ := hallO j cvG' c hG' hc
    obtain rfl : g = _ := Option.some.inj (hg.symm.trans hoi)
    exact ⟨hn, hl, hev, c, hc, hT⟩
  have hrow : ∀ g ∈ v.out, ∀ vals : List Nat, vals.length = g.1.levelParams.length →
      M' g.1.name vals ∈ˢ eval M' (Level.assign g.1.levelParams vals) σ₀ ρ₀ g.1.type := by
    intro g hg vals hvl
    obtain ⟨j', hj'⟩ := List.getElem?_of_mem hg
    have hlen := (ConLeche.Cached.genRecCheck_outCv v.hRec).1
    have hjl : j' < v.p₁.recs.length := by
      have := (List.getElem?_eq_some_iff.mp hj').1; omega
    obtain ⟨hn, hl, hev, -⟩ := hty j' _ g (List.getElem?_eq_getElem hjl) hj'
    rw [hn, ← hev, hl]
    exact hR _ (List.getElem_mem hjl) vals (hl ▸ hvl)
  exact ⟨hty, fun j rc g hr hg i r gi hri hgi φ =>
    streamRhs_agree mC hoffC hagC v.hRec v.hpl v.hMs v.hresR v.hS hrow hr hg hri hgi φ,
    fun j rc g hr hg φ k hk =>
      streamTy_tele mC hoffC hagC v.hRec v.hpl v.hMs v.hresR v.hS hrow hr hg φ hk⟩

end ConLeche.Unique
