module

public import ConLeche.Model.Inductives.GenNodeListRun
public import ConLeche.Model.Inductives.GenOutLive
import ConLeche.Model.Inductives.GenParamsLive
import ConLeche.Model.Inductives.GenSplitS
import ConLeche.Verify.Denote.IndFrame
import ConLeche.Verify.Inductives.GenRecScoped
import ConLeche.Verify.Inductives.GenNodeFacts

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

end ConLeche.Model
