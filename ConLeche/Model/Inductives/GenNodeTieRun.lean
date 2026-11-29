module

public import ConLeche.Model.Inductives.GenNodeListRun
public import ConLeche.Model.Inductives.GenOutLive
import ConLeche.Model.Inductives.GenParamsLive
import ConLeche.Model.Inductives.GenSplitS
import ConLeche.Verify.Denote.IndFrame
import ConLeche.Verify.Inductives.GenRecScoped
import ConLeche.Verify.Inductives.GenNodeFacts
import ConLeche.Model.Inductives.GenExtraRun
import ConLeche.Model.Inductives.ContKeyS
import ConLeche.Model.Inductives.GenWOutRun
import ConLeche.Model.Inductives.BlockRecsS
import ConLeche.Model.Inductives.RunEnv
import ConLeche.Model.Inductives.GenRecTypingS
import ConLeche.Model.Inductives.GenClsRhs
import ConLeche.Model.Capstone
import ConLeche.Model.RulesS.IotaSound
import ConLeche.Model.RulesS.Kit
import ConLeche.Model.RulesS.Sound
import ConLeche.Semantics.Inductives.BlockConsFind
import ConLeche.Verify.EnvExt
import ConLeche.Verify.CheckerF
import ConLeche.Verify.Inductives.NestContInv
import ConLeche.Semantics.BasisTypesEqS
import ConLeche.Verify.Level

public section

/-!
# The frame tie's syntactic premises at the run (task NOTERM, Gen bulk W9)

`nodeFrameTieS_of` (`TargetDefeqTie.lean`) asks, besides the read-back key's fit, two premises
the run discharges:

* `genRun_tiePre` — `hpre`: every class's prefix openers are the canonical parameters
  (`ClassMajorRun.pfvs_eq`), `fvar i` over the earlier ones (`ClassGenScoped.params`), their
  leaves bounded, and placed at the prefix of every fit of the generator's prefix telescope (the
  prefix's first binders are the parameters' types, `ClassGen.pre_params`; the leaves of an
  opened telescope's openers are openers, `openPisAtFvars_leaves`; the binders graded,
  `genRun_preWD`).
* `genRun_tieHoles` — `hholes`: the members' values at the block's own levels, each in its
  closed graded former type (the stored declared former's `const_ty`, its value the former
  type's, `blockFormers_hmem`, `blockFormer_sem`).
* `genRun_nodeFrameTie` — `NodeFrameTieS` at the run's classes from the read-back key's fit
  (`NodeKeyFitS`) alone.
* `genRun_classFamFit` — an outside class's parameters fit its family telescope at its levels,
  a telescope of types (the outside key's certificate route of `GenOutLive.lean`).
* `genRun_nodeKeyFit` — `NodeKeyFitS` at the run from `NodeFamFitS` (every listed node's key
  fits the family telescope of each member of its group at its own levels, at its TRUE
  valuation — K.52 on values, the open node half): the shared telescope is the class's family
  telescope, the class match's levels equivalent (`substFn_congr_eval`), the read-back key's
  value the key's at the true valuation (`eval_nodeRb`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal BlockShape TargetMajor ClassGen
  ClassRead GenRecRun NestCtx PosTree mkFEnv σ₀ ρ₀ pureOps)

universe w

variable {V : Type w} [SetTheory V]

section Run

variable {envI envC : Env} {pp : BlockShape} {nb : Bool} {pos : ConLeche.NestState}
  {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}

omit [SetTheory V] in
/-- **Every class's prefix openers are the canonical parameters** (or none, off the classes). -/
theorem genRun_cls_pfvs
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out) (k : Nat) :
    (R.g.cls.getD k default).pfvs = R.ctx.params ∨ (R.g.cls.getD k default).pfvs = [] := by
  rw [List.getD_eq_getElem?_getD]
  cases hM : R.g.cls[k]? with
  | none => exact Or.inr rfl
  | some M =>
    obtain ⟨M₀, key, nfs, rfl, ⟨C⟩⟩ := R.cls_run hM
    exact Or.inl C.pfvs_eq

omit [SetTheory V] in
/-- **The canonical parameters' leaves are canonical parameters** (the first former's type is
closed). -/
theorem genRun_params_leaves
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (hT : ∀ cv ∈ pp.formers, ConLeche.ScB 0 cv.type) :
    ∀ x ∈ R.ctx.params, ∀ l ∈ x.fvarLeaves, Expr.fvar l.1 l.2 ∈ R.ctx.params := by
  obtain ⟨cvTa0, rest, h0, hop, -, -⟩ := ConLeche.genRun_ctx R
  have hT0 : cvTa0.type.hasFvar = false :=
    (ConLeche.ScB.closed (hT _ (List.mem_of_mem_head? h0))).1
  intro x hx l hl
  rcases ConLeche.Verify.openPisAtFvars_leaves _ hop l (.inr ⟨x, hx, hl⟩) with h | h
  · rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar hT0] at h; exact nomatch h
  · exact h

/-- **`nodeFrameTieS_of`'s `hpre` at the run** (see the module docstring), at every class. -/
theorem genRun_tiePre
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModelS V envC) (hoff : OffBase envC mC.M) (hg : ConLeche.ClassGenScoped R.g)
    (hT : ∀ cv ∈ pp.formers, ConLeche.ScB 0 cv.type) {c₀ : Nat} (hc₀ : c₀ < out.length)
    (ψ : Name → Nat) {xs : List V} (hfit : FitsS (openTele mC.M ψ ρ₀ σ₀ 0 R.g.pre) xs)
    (k : Nat) :
    (∀ (i : Nat) (x : Expr), (R.g.cls.getD k default).pfvs[i]? = some x →
        ∃ ty, x = .fvar i ty ∧ ConLeche.ScB i ty) ∧
      (∀ x ∈ (R.g.cls.getD k default).pfvs, Expr.LeavesBounded x) ∧
      ∀ x ∈ (R.g.cls.getD k default).pfvs, FvarsOk mC.M ψ (prefixVal xs) x := by
  rcases genRun_cls_pfvs R k with hk | hk
  · rw [hk]
    have hpar : ∀ (i : Nat) (x : Expr), R.ctx.params[i]? = some x →
        ∃ ty, x = .fvar i ty ∧ ConLeche.ScB i ty := fun i x hx => hg.params i x hx
    obtain ⟨slotBs, hpreEq⟩ := ClassGen.pre_params hg
    obtain ⟨-, hpreS⟩ := ConLeche.ClassGen.prefixBinders_scoped hg hg.pre
    have hxl : xs.length = R.g.pre.length := by simpa using hfit.length_eq
    have hleaf : ∀ x ∈ R.ctx.params, ∀ l ∈ x.fvarLeaves, l.1 < R.ctx.params.length ∧
        R.g.pre.getD l.1 default = l.2 ∧ ConLeche.ScB l.1 l.2 := by
      intro x hx l hl
      obtain ⟨i, hi⟩ := List.getElem?_of_mem (genRun_params_leaves R hT x hx l hl)
      obtain ⟨ty, he, hty⟩ := hpar i _ hi
      obtain ⟨rfl, rfl⟩ : l.1 = i ∧ l.2 = ty := by injection he with e1 e2; exact ⟨e1, e2⟩
      have hil : l.1 < R.ctx.params.length := (List.getElem?_eq_some_iff.mp hi).1
      refine ⟨hil, ?_, hty⟩
      have hil' : l.1 < R.g.params.length := hil
      rw [hpreEq, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hil'),
        List.getElem?_map]
      change (Option.map Expr.fvarTypeD R.ctx.params[l.1]?).getD default = l.2
      rw [hi]
      rfl
    have hplen : R.ctx.params.length ≤ R.g.pre.length := by
      rw [hpreEq]; simp only [List.length_append, List.length_map]
      exact Nat.le_add_right _ _
    refine ⟨hpar, fun x hx l hl => (hleaf x hx l hl).2.2.2, fun x hx l hl => ?_⟩
    obtain ⟨hi, hget, -⟩ := hleaf x hx l hl
    have hip : l.1 < R.g.pre.length := by omega
    rw [prefixVal_eq_setFs]
    refine ⟨?_, ?_⟩
    · have hmem := FitsS_openTele_mem ρ₀ R.g.pre (fun k b hb => by
          have := (hpreS k b hb).1.fvarsBelow; simpa using this) hfit l.1
        (xs.getD l.1 empty) (R.g.pre.getD l.1 default)
        (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl)
        (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hip]; rfl)
      have hv : setFs σ₀ 0 xs l.1 = xs.getD l.1 empty := by
        have := setFs_at xs (σ := σ₀) (i := 0) (k := l.1) (by omega)
        rwa [Nat.zero_add] at this
      rw [hv, ← hget]; exact hmem
    · rw [← hget]; exact genRun_preWD R mC hoff hg hc₀ ψ hfit hip
  · rw [hk]
    exact ⟨fun i x h => by simp at h, fun x hx => by simp at hx, fun x hx => by simp at hx⟩

end Run

section Holes

variable {env env₁ : Env} {p p₁ : BlockShape} {isRec : Bool}

/-- **`nodeFrameTieS_of`'s `hholes` at the block install**: the members' values at the block's
own levels, each in its closed graded former type (the stored declared former, `const_ty`, whose
value is the former type's, `blockFormers_hmem`). -/
theorem genRun_tieHoles (m : EnvModelS V env) (hoff : OffBase env m.M)
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps) (hnd : p.memberNames.Nodup)
    {envC : Env} (mC : EnvModelS V envC)
    (hext : ∀ n ci, env₁.find? n = some ci → envC.find? n = some ci)
    (hagC : AgreeOn env m.M mC.M) (ψ : Name → Nat) :
    ∃ hv : List V,
      (∀ t, t < (p₁.formers.map ConstantVal.type).length →
        ((p₁.formers.map ConstantVal.type).getD t default).hasFvar = false ∧
        ((p₁.formers.map ConstantVal.type).getD t default).looseBVarsBounded 0 = true ∧
        hv.getD t empty ∈ˢ eval mC.M ψ σ₀ ρ₀ ((p₁.formers.map ConstantVal.type).getD t default) ∧
        WellDenotedTy mC.M ψ σ₀ ρ₀ ((p₁.formers.map ConstantVal.type).getD t default)) ∧
      ∀ (n : Name) (t : Nat), p₁.memberNames.findIdx? (· == n) = some t →
        t < (p₁.formers.map ConstantVal.type).length →
          hv.getD t empty = mC.M n ((p₁.lps.map Level.param).map (Level.eval ψ)) := by
  have hvals : (p₁.lps.map Level.param).map (Level.eval ψ) = p₁.lps.map ψ := by
    rw [List.map_map]; rfl
  have hassign : ∀ q ∈ p₁.lps, Level.assign p₁.lps (p₁.lps.map ψ) q = ψ q :=
    assign_map_self ψ p₁.lps
  have hlenF : (p₁.formers.map ConstantVal.type).length = p₁.k := by
    simp [BlockShape.formers, BlockShape.k]
  have hget : ∀ t, t < p₁.k → (p₁.formers.map ConstantVal.type).getD t default = (blkMem p₁ t).cvT.type := by
    intro t ht
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    simp only [BlockShape.formers, List.getElem?_map, blkMem_getElem? ht, Option.map_some,
      Option.getD_some]
  refine ⟨(List.range p₁.k).map fun t => mC.M (p₁.memberNames.getD t .anonymous) (p₁.lps.map ψ),
    fun t ht => ?_, fun n t hn ht => ?_⟩
  · rw [hlenF] at ht
    rw [hget t ht]
    obtain ⟨hres, hfv, hlb, hlpd, -⟩ := blockFormer_facts hInd hAt hlps ht
    obtain ⟨cv, caps, hfC, -, heqv, hcvl, -⟩ :=
      blockFormers_hmem m hoff hInd hAt hlps hnd hext hagC t ht
    obtain ⟨hWm, -, -, -⟩ := blockFormer_sem m hoff hInd hAt ht ψ
    have hev : ∀ ψ', eval mC.M ψ' σ₀ ρ₀ (blkMem p₁ t).cvT.type = eval mC.M ψ' σ₀ ρ₀ cv.type :=
      fun ψ' => (eval_congr_M hagC ρ₀ hres).symm.trans (heqv ψ').symm
    refine ⟨hfv, hlb, ?_, ?_⟩
    · have hgv : ((List.range p₁.k).map fun t =>
          mC.M (p₁.memberNames.getD t .anonymous) (p₁.lps.map ψ)).getD t empty
          = mC.M (p₁.memberNames.getD t .anonymous) (p₁.lps.map ψ) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht]; rfl
      rw [hgv]
      have hmem := (mC.const_ty _ _ hfC (p₁.lps.map ψ) (by simp only [ConstantInfo.toConstantVal, hcvl, List.length_map])).2
      simp only [ConstantInfo.toConstantVal] at hmem
      rw [hcvl, ← hev] at hmem
      rwa [eval_congr_φ hassign ρ₀ hlpd] at hmem
    · refine ⟨(WD_congr_M hagC ρ₀ hres).mp hWm.1, ?_⟩
      rw [← eval_congr_M hagC ρ₀ hres]; exact hWm.2
  · rw [hlenF] at ht
    obtain ⟨htl, hbeq, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hn
    have hmn : p₁.memberNames[t] = n := by simpa using hbeq
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht, hvals]
    show mC.M (p₁.memberNames.getD t .anonymous) _ = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htl, Option.getD_some, hmn]

end Holes

section Tie

variable {env env₁ : Env} {p p₁ : BlockShape} {isRec : Bool} {nb : Bool}
  {pos : ConLeche.NestState} {block : List ConstantInfo}
  {out : List (ConstantVal × TargetMajor × List Expr)}

/-- **THE FRAME TIE AT THE RUN, from the read-back key's fit** (`nodeFrameTieS_keyFit` with
`genRun_tiePre` and `genRun_tieHoles`): at the run's classes (`genClsS`), every fit of the
generator's prefix telescope. -/
theorem genRun_nodeFrameTie (m : EnvModelS V env) (hoff : OffBase env m.M)
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps) (hnd : p.memberNames.Nodup)
    {envC : Env} (mC : EnvModelS V envC)
    (hext : ∀ n ci, env₁.find? n = some ci → envC.find? n = some ci)
    (hagC : AgreeOn env m.M mC.M) (hoffC : OffBase envC mC.M)
    (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p₁ nb pos block out)
    (hg : ConLeche.ClassGenScoped R.g) (hT : ∀ cv ∈ p₁.formers, ConLeche.ScB 0 cv.type)
    (h0 : 0 < out.length) {DB : LfpDatumS V} {Dc : Nat → LfpDatumS V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal} (ψ : Name → Nat) {xs : List V}
    (hfit : FitsS (openTele mC.M ψ ρ₀ σ₀ 0 R.g.pre) xs) {ctx : NestCtx} {ns : List PosTree}
    (hkey : NodeKeyFitS envC mC ctx p₁ (p₁.formers.map ConstantVal.type)
      (genClsS mC.M ψ R.g R.rd DB Dc mc cvc) (fun c => R.g.cls.getD (genClsOf R.rd c) default)
      ns ψ xs out.length) :
    NodeFrameTieS envC mC ctx p₁ (p₁.formers.map ConstantVal.type)
      (genClsS mC.M ψ R.g R.rd DB Dc mc cvc) (fun c => R.g.cls.getD (genClsOf R.rd c) default)
      ns ψ xs out.length :=
  nodeFrameTieS_keyFit hoffC
    (fun c _ _ => genRun_tiePre R mC hoffC hg hT h0 ψ hfit (genClsOf R.rd c))
    (genRun_tieHoles m hoff hInd hAt hlps hnd mC hext hagC ψ) hkey

end Tie


/-! ## The class's half of the shared telescope -/

section ClassFam

open ConLeche.Verify (Res EnvExt res_inst)

variable {env env₁ : Env} {block : List ConstantInfo} {p p₁ : BlockShape} {isRec : Bool}
  {sortsss : List (List (List Level))} {kinds : List (List (List ConLeche.NestFieldKind))}
  {nfs : List (List Expr)} {pos : ConLeche.NestState} {nb : Bool}
  {out : List (ConstantVal × TargetMajor × List Expr)}

/-- **An outside class's parameters fit its family telescope at the class's levels** (the class
check's `familyKeyCheck` at the formers' environment moved to the constructors' environment and
read on values by `certsF_sound`, the outside key's certificate route of `GenOutLive.lean`), a
telescope of types (`teleTy_of_WD`). -/
theorem genRun_classFamFit (m : EnvModelS V env) (hoff : OffBase env m.M)
    (hcov : LfpCover m []) (hN : NatFacts env)
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    (hresM : ∀ ms ∈ p.members, ConLeche.reservedBasisNames.contains ms.cvT.name = false)
    (hnd : p.memberNames.Nodup)
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss)
    (hPos : ConLeche.PositivityRun (pureOps .verified) env₁ env₁.find? p₁ kinds nfs pos)
    (mC : EnvModelS V (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁))
    (hoffC : OffBase (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) mC.M)
    (hcovC : LfpCover mC []) (DB : LfpDatumS V)
    (R : GenRecRun .verified (mkFEnv env₁) env₁
      (mkFEnv (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) p₁ nb pos block out)
    (ψ : Name → Nat) {xs : List V} (hfit : FitsS (openTele mC.M ψ ρ₀ σ₀ 0 R.g.pre) xs)
    {c : Nat} (hc : c < out.length) (hm : (genCi R.g R.rd c).member = none) :
    ∃ cv caps tyC,
      (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁).find? (genCi R.g R.rd c).ind =
        some (.indInfo cv caps) ∧
      ConLeche.familyTelescope (pureOps .verified)
        (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) cv caps = .ok tyC ∧
      TeleTy (teleS mC.M ψ (genCi R.g R.rd c).ds.length
        (tyC.instantiateLevelParams cv.levelParams (genCi R.g R.rd c).lvls)) ∧
      FitsS (teleS mC.M ψ (genCi R.g R.rd c).ds.length
          (tyC.instantiateLevelParams cv.levelParams (genCi R.g R.rd c).lvls))
        ((genCi R.g R.rd c).ds.map (eval mC.M ψ (prefixVal xs) ρ₀)) := by
  -- the formers' environment and its extension
  obtain ⟨m₁, -, -, -, -, -⟩ := blockFormers_dummy m hoff hcov hInd hAt hresM hnd
  have hg := blockGenScoped m₁.wf mC.wf hInd hAt hlps hCtors hPos R
  have hS₁ : ConLeche.Verify.StoredFacts env₁ :=
    EnvModelS.storedFacts m₁ (natFacts_formers hN hInd hAt hresM)
  have hx : EnvExt env₁ (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) :=
    envExt_blockCtors hS₁ hCtors
  have hx₁ : EnvExt env₁ env₁ := ⟨fun _ _ h => h, fun _ _ => rfl, hS₁⟩
  have hfindI : ∀ n cv caps,
      (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁).find? n = some (.indInfo cv caps) →
      env₁.find? n = some (.indInfo cv caps) :=
    fun _ _ _ h => ConLeche.Semantics.consBlockCtors_find?_indInfo h
  -- the class's record
  obtain ⟨hrec, hlv, hdl, -, -⟩ :=
    genRun_outLink R mC hoffC hcovC DB hfindI c hc hm
  generalize genOutDc mC DB R.g R.rd c = D at hrec hdl
  generalize genOutMc mC DB R.g R.rd c = mm at hrec
  generalize genOutCvc mC DB R.g R.rd c = cv at hrec hlv
  obtain ⟨hRun, hkey⟩ := genRun_out_key R hc hm
  generalize hMj : genCi R.g R.rd c = Mj at hrec hlv hdl hRun hkey hm ⊢
  obtain ⟨caps, hfC⟩ := hrec.hfind
  have hfCm : (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁).find? (D.member mm) =
      some (.indInfo cv caps) := by rw [hrec.hmem]; exact hfC
  obtain ⟨-, -, hRd, -, -⟩ := mC.lfp_ok _ hrec.hD
  obtain ⟨cv', caps', hf', hlpsD, -⟩ := hRd _ hrec.hmm
  rw [hfCm] at hf'
  obtain ⟨hcv, -⟩ : cv = cv' ∧ caps = caps' := by simpa using hf'
  subst hcv
  have hul : Mj.lvls.length = D.lps.length := by rw [hlv, hlpsD]
  -- the key, at the formers' environment
  have hfI₁ := hfindI _ _ _ hfC
  obtain ⟨tyC, hfam₁, hsp₁⟩ := familyKeyCheck_invS hfI₁ hkey
  have hr : Res env₁ cv.type := (hS₁.wf.consts _ (ConLeche.Env.find?_mem hfI₁)).2.2.1
  have hfamC : ConLeche.familyTelescope (pureOps .verified)
      (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) cv caps = .ok tyC :=
    (familyTelescope_ext hx caps hr).trans hfam₁
  have hRT : Res env₁ (tyC.instantiateLevelParams cv.levelParams Mj.lvls) :=
    res_inst _ _ (familyTelescope_res hx₁ hr hfam₁)
  have certs₁ := checkSpineAt_certsS hsp₁
  -- the key's parameters: over the canonical parameters, resolving at the formers' environment
  have hT : ∀ cv ∈ p₁.formers, ConLeche.ScB 0 cv.type := fun cv hcv => by
    obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hcv
    obtain ⟨c', hc', rfl⟩ := List.getElem_of_mem hms
    have hb : blkMem p₁ c' = p₁.members[c'] :=
      Option.some.inj ((blkMem_getElem? hc').symm.trans (List.getElem?_eq_getElem hc'))
    rw [← hb]
    exact ConLeche.ScB.of_closed (blockFormer_facts hInd hAt hlps hc').2.1
      (blockFormer_facts hInd hAt hlps hc').2.2.1 0
  have hleaves := ConLeche.genRun_out_leaves R hT hRun hm
  obtain ⟨cv0, rest, h0, hop, -, -⟩ := ConLeche.genRun_ctx R
  have hcv0 : cv0 = (blkMem p₁ 0).cvT := by
    simp only [ConLeche.BlockShape.formers, List.head?_map, Option.map_eq_some_iff] at h0
    obtain ⟨ms, hms, rfl⟩ := h0
    simp only [blkMem]
    cases hmb : p₁.members with
    | nil => rw [hmb] at hms; exact nomatch hms
    | cons a as => rw [hmb] at hms; simp at hms; subst hms; rfl
  have hR0 : Res env₁ cv0.type := by
    rw [hcv0]
    refine Expr.constsResolve_of_find (fun n hn => ?_) (blockFormer_facts hInd hAt hlps R.hk).1
    cases hc' : p₁.memberNames.contains n with
    | true =>
      obtain ⟨c', -, hf, -⟩ := blockInds_find_member hInd hAt
        (by obtain ⟨-, -, -, hnm, -, -⟩ := blockInds_keeps hInd; rw [hnm]; exact hnd) hc'
      rw [hf]; rfl
    | false => rw [blockInds_find_off hInd hAt hc']; exact hn
  have hparR : ∀ x ∈ R.ctx.params, Res env₁ x := res_openPisAtFvars_fvs _ 0 hR0 hop
  have hdsR : ∀ a ∈ Mj.ds, Res env₁ a := fun a ha => by
    obtain ⟨ta, hta⟩ := CertsF.infer certs₁ a ha
    refine res_of_rnf (Infer.rnf hta rfl) fun l hl => ?_
    have := hparR _ (hleaves a ha l hl)
    simpa [Res, Expr.constsResolve] using this
  -- the key, at the constructors' environment
  have hspC : ConLeche.checkSpineAt (pureOps .verified)
      (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) p₁.nP
      (tyC.instantiateLevelParams cv.levelParams Mj.lvls) Mj.ds = .ok () :=
    (checkSpineAt_ext hx _ _ hRT hdsR).trans hsp₁
  have certsC := checkSpineAt_certsS hspC
  obtain ⟨-, hcl, hbcl, hST, hsem⟩ := familyInstS mC hoffC hrec.hD hrec.hmm hfCm hfamC hul ψ
  -- the leaves of the key's parameters: the prefix's first binders
  obtain ⟨slotBs, hpreEq⟩ := ClassGen.pre_params hg
  obtain ⟨hplen, hpreS⟩ := ConLeche.ClassGen.prefixBinders_scoped hg hg.pre
  have hxl : xs.length = R.g.pre.length := by simpa using hfit.length_eq
  have hpl : R.g.params.length = p₁.nP := hg.params_len
  have hnP : R.g.nP = p₁.nP := rfl
  have hleaf : ∀ a ∈ Mj.ds, ∀ l ∈ a.fvarLeaves, l.1 < p₁.nP ∧
      R.g.pre.getD l.1 default = l.2 ∧ ConLeche.ScB l.1 l.2 := by
    intro a ha l hl
    obtain ⟨i, hi⟩ := List.getElem?_of_mem (hleaves a ha l hl)
    replace hi : R.g.params[i]? = some (Expr.fvar l.1 l.2) := hi
    obtain ⟨ty, he, hty⟩ := hg.params i _ hi
    obtain ⟨rfl, rfl⟩ : l.1 = i ∧ l.2 = ty := by injection he with e1 e2; exact ⟨e1, e2⟩
    have hil : l.1 < R.g.params.length := (List.getElem?_eq_some_iff.mp hi).1
    refine ⟨by omega, ?_, hty⟩
    rw [hpreEq, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hil),
      List.getElem?_map, hi]
    rfl
  have hFv : ∀ a ∈ Mj.ds, FvarsOk mC.M ψ (setFs σ₀ 0 xs) a := fun a ha l hl => by
    obtain ⟨hi, hget, -⟩ := hleaf a ha l hl
    have hip : l.1 < R.g.pre.length := by omega
    refine ⟨?_, ?_⟩
    · have hmem := FitsS_openTele_mem ρ₀ R.g.pre (fun k b hb => by
          have := (hpreS k b hb).1.fvarsBelow; simpa using this) hfit l.1
        (xs.getD l.1 empty) (R.g.pre.getD l.1 default)
        (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl)
        (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hip]; rfl)
      have hv : setFs σ₀ 0 xs l.1 = xs.getD l.1 empty := by
        have := setFs_at xs (σ := σ₀) (i := 0) (k := l.1) (by omega)
        rwa [Nat.zero_add] at this
      rw [hv, ← hget]; exact hmem
    · rw [← hget]; exact genRun_preWD R mC hoffC hg hc ψ hfit hip
  have hdsS : ∀ a ∈ Mj.ds, ConLeche.ScB p₁.nP a := fun a ha => by
    have := hg.ds (genClsOf R.rd c) a (by rw [← hMj] at ha; exact ha)
    exact this
  have hnl : (tyC.instantiateLevelParams cv.levelParams Mj.lvls).fvarLeaves = [] :=
    Expr.fvarLeaves_eq_nil_of_not_hasFvar hcl
  have hfrT : Frame p₁.nP (tyC.instantiateLevelParams cv.levelParams Mj.lvls) :=
    ⟨ConLeche.Expr.WScoped.of_not_hasFvar hcl, hbcl, fun l hl => by
      rw [hnl] at hl; exact absurd hl List.not_mem_nil⟩
  -- the certificates on values, at the prefix
  obtain ⟨-, hpeel⟩ := RulesS.certsF_sound mC (rulesInputsS_of mC hoffC ψ) certsC hfrT
    (fun a ha => ⟨(hdsS a ha).1, (hdsS a ha).2, fun l hl => (hleaf a ha l hl).2.2.2⟩)
    (setFs σ₀ 0 xs) (fun l hl => by rw [hnl] at hl; exact absurd hl List.not_mem_nil) hFv
    (hsem (setFs σ₀ 0 xs) ρ₀).1.1
  have hstrip : ((tyC.instantiateLevelParams cv.levelParams Mj.lvls).stripPis
      Mj.ds.length).isSome = true :=
    RulesS.stripPis_mono (SortTele.stripPis _ _ hST) (by omega)
  have hfitT := RulesS.fitsS_of_peelFit Mj.ds (fun a ha => (hdsS a ha).2) hstrip hpeel
  rw [RulesS.evalTele_fvar_irrel (setFs σ₀ 0 xs) σ₀ _ ρ₀ hcl] at hfitT
  refine ⟨cv, caps, tyC, hfC, hfamC, ?_, ?_⟩
  · exact teleTy_of_WD _ hstrip (hsem σ₀ ρ₀).1.1
  · rw [prefixVal_eq_setFs]; exact hfitT

end ClassFam

/-! ## The read-back key's fit, from the nodes' family fits -/

section KeyFit

omit [SetTheory V] in
/-- The substituted level assignment reads the levels only through their values. -/
theorem substFn_congr_eval (φ : Name → Nat) :
    ∀ (ks : List Name) {us vs : List Level}, us.map (Level.eval φ) = vs.map (Level.eval φ) →
      ConLeche.Level.substFn φ ks us = ConLeche.Level.substFn φ ks vs
  | [], us, vs, _ => by
    funext n; cases us <;> cases vs <;> rfl
  | k :: ks, [], [], _ => rfl
  | k :: ks, [], _ :: _, h => nomatch h
  | k :: ks, _ :: _, [], h => nomatch h
  | k :: ks, u :: us, v :: vs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    funext n
    simp only [ConLeche.Level.substFn, h.1, substFn_congr_eval φ ks h.2]

/-- **Every listed node's key fits the family telescope of every member of its group** at its
own levels, read at its true valuation (K.52 on values: the frame rule's `familyKeyCheck`, at
the constructors' model, at the true valuation of the node's frame stack). -/
@[expose] def NodeFamFitS (envC : Env) (mC : EnvModelS V envC) (ctx : NestCtx)
    (ns : List PosTree) (ψ : Name → Nat) (xs : List V) : Prop :=
  ∀ t ∈ ns, ∀ n ∈ t.grp.map (·.1), ∀ cv caps tyC,
    envC.find? n = some (.indInfo cv caps) →
    ConLeche.familyTelescope (pureOps .verified) envC cv caps = .ok tyC →
    FitsS (teleS mC.M ψ t.key.ds.length (tyC.instantiateLevelParams cv.levelParams t.key.lvls))
      (nodeFrS mC.M ψ ctx t xs)

variable {env env₁ : Env} {block : List ConstantInfo} {p p₁ : BlockShape} {isRec : Bool}
  {sortsss : List (List (List Level))} {kinds : List (List (List ConLeche.NestFieldKind))}
  {nfs : List (List Expr)} {pos : ConLeche.NestState} {nb : Bool}
  {out : List (ConstantVal × TargetMajor × List Expr)}

/-- **THE READ-BACK KEY'S FIT AT THE RUN** (`NodeKeyFitS`) from the nodes' family fits: the
shared telescope is the class's family telescope at the class's levels (`genRun_classFamFit`),
the node's at its own levels the same telescope (the class match's levels are equivalent, its
parameter lists of one length), and the read-back key's value the key's at the true valuation
(`eval_nodeRb`). -/
theorem genRun_nodeKeyFit (m : EnvModelS V env) (hoff : OffBase env m.M)
    (hcov : LfpCover m []) (hN : NatFacts env)
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    (hresM : ∀ ms ∈ p.members, ConLeche.reservedBasisNames.contains ms.cvT.name = false)
    (hnd : p.memberNames.Nodup)
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss)
    (hPos : ConLeche.PositivityRun (pureOps .verified) env₁ env₁.find? p₁ kinds nfs pos)
    (mC : EnvModelS V (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁))
    (hoffC : OffBase (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) mC.M)
    (hcovC : LfpCover mC []) (DB : LfpDatumS V) {Dc : Nat → LfpDatumS V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal}
    (R : GenRecRun .verified (mkFEnv env₁) env₁
      (mkFEnv (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) p₁ nb pos block out)
    (ψ : Name → Nat) {xs : List V} (hfit : FitsS (openTele mC.M ψ ρ₀ σ₀ 0 R.g.pre) xs)
    {ctx : NestCtx} {formerTys : List Expr} {ns : List PosTree}
    (hF : NodeListFactsS mC ctx ns)
    (hfam : NodeFamFitS (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) mC ctx ns ψ xs) :
    NodeKeyFitS (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) mC ctx p₁ formerTys
      (genClsS mC.M ψ R.g R.rd DB Dc mc cvc) (fun c => R.g.cls.getD (genClsOf R.rd c) default)
      ns ψ xs out.length := by
  intro c hc t ht hNM _
  obtain ⟨hm, hgrp, hmatch⟩ := hNM
  obtain ⟨cv, caps, tyC, hf, hfamC, hTT, hfitC⟩ :=
    genRun_classFamFit m hoff hcov hN hInd hAt hlps hresM hnd hCtors hPos mC hoffC hcovC DB R ψ
      hfit hc hm
  obtain ⟨hlv, hdefeq⟩ := ConLeche.targetClassMatch_true hmatch
  obtain ⟨hlen, -⟩ := ConLeche.targetParamsDefEq_true hdefeq
  have hfitN := hfam t ht _ hgrp cv caps tyC hf hfamC
  have hlen' : t.key.ds.length = (genCi R.g R.rd c).ds.length := by
    simp only [List.length_map] at hlen; exact hlen.symm
  rw [hlen'] at hfitN
  have hT : teleS mC.M ψ (genCi R.g R.rd c).ds.length
        (tyC.instantiateLevelParams cv.levelParams t.key.lvls) =
      teleS mC.M ψ (genCi R.g R.rd c).ds.length
        (tyC.instantiateLevelParams cv.levelParams (genCi R.g R.rd c).lvls) := by
    unfold teleS
    rw [ConLeche.Sem.evalTele_instLevels, ConLeche.Sem.evalTele_instLevels,
      substFn_congr_eval ψ cv.levelParams (map_eval_of_isEquivList ψ hlv).symm]
    rfl
  rw [hT] at hfitN
  refine ⟨_, _, hTT, hfitC, ?_⟩
  have hrb : (t.key.ds.map (nodeRb ctx t.occ)).map (eval mC.M ψ (prefixVal xs) ρ₀) =
      nodeFrS mC.M ψ ctx t xs := by
    rw [nodeFrS, List.map_map]
    exact List.map_congr_left fun x _ => eval_nodeRb hF.par (hF.sc t ht) x (prefixVal xs) ρ₀
  rw [hrb]
  exact hfitN

end KeyFit

end ConLeche.Model
