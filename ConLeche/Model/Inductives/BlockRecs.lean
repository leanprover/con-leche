module

public import ConLeche.Model.Inductives.BlockCtorsStage
public import ConLeche.Model.Inductives.GenRecStageRun
public import ConLeche.Semantics.Inductives.DeclBlock
import ConLeche.Verify.EnvExt.Reads
import ConLeche.Verify.EnvBound
import ConLeche.Verify.EnvGuards
import ConLeche.Verify.Cached.GenRecC
import ConLeche.Verify.Inductives.NestNfScope
import ConLeche.Verify.Inductives.GenRecScoped
import ConLeche.Semantics.Inductives.BlockConsFind

public section

/-!
# The generated recursors' stage of a uniform block, from its run (task NOTERM, L5 Block
install, sub-lane S)

What the block step gives the generated recursors' stage (`genRecStage_run`,
`GenRecStageRun.lean`) beyond the Gen lane's open rows (`GenOpenRows`):

* **the post-recursor environment's well-formedness** (`genRecCheck_recsWF`);
* **a member class, read off its major's run** (`genRun_memberMajor`).

The stage's run record (`blockGenRecRun`) and its generator's scoping (`blockGenScoped`) are
syntactic: `Verify/Inductives/BlockRunView`.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal IndCaps BlockShape MemberShape
  NestFieldKind ProjTable TargetMajor ClassRead NestCtx GenRecRun mkFEnv σ₀ ρ₀ pureOps)

universe w

variable {V : Type w} [SetTheory V]

/-! ## The stored facts of a model's environment -/

/-- **What a run reads of an environment past the term in hand**, off a model (the old
`EnvModelM.storedFacts` on values). -/
theorem EnvModel.storedFacts {env : Env} (m : EnvModel V env) (hN : NatFacts env) :
    ConLeche.Verify.StoredFacts env where
  wf := m.wf
  natTrio := hN.trio
  recCtors := m.laws.rec_ctors
  tableCtors := fun _ _ hf => by
    obtain ⟨-, -, -, -, cvC, _, hc, -⟩ := m.laws.proj_ok _ _ hf
    rw [hc]; rfl
  boolCtors := by
    have hg : ∀ c, c ∈ ConLeche.natOpNames → (c = ConLeche.natBeqName ∨ c = ConLeche.natBleName) →
        (env.find? c).isSome = true →
        (env.find? ConLeche.boolTrueName).isSome = true ∧
          (env.find? ConLeche.boolFalseName).isSome = true := by
      intro c hmemc hc hs
      obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hs
      obtain ⟨-, -, hb⟩ := ConLeche.natOpGuard_inv (m.laws.nat_ops c hmemc ci hci).1
      obtain ⟨⟨ciT, hT, -⟩, ⟨ciF, hF', -⟩⟩ := hb (by rcases hc with h | h <;> simp [h])
      rw [hT, hF']
      exact ⟨rfl, rfl⟩
    rintro (h | h)
    · exact hg _ (by simp [ConLeche.natOpNames]) (Or.inl rfl) h
    · exact hg _ (by simp [ConLeche.natOpNames]) (Or.inr rfl) h

section Stage

variable {env env₁ : Env} {p p₁ : BlockShape} {isRec : Bool} {block : List ConstantInfo}
  {sortsss : List (List (List Level))} {kinds : List (List (List NestFieldKind))}
  {nfs : List (List Expr)} {pos st : ConLeche.NestState} {ctx : NestCtx} {holes : List Expr}
  {rd : ClassRead} {Ms : List TargetMajor} {out : List (ConstantVal × TargetMajor × List Expr)}

omit [SetTheory V] in
/-- **The generated recursors' environment is well formed** (`genRecCheck_recsWF`). -/
theorem blockRecsWF {envC : Env} (hwfC : ConLeche.EnvWF envC) {nb : Bool}
    (hctx : ConLeche.blockNestCtx (m := ConLeche.CheckM) p₁ env₁.find? = .ok (ctx, holes))
    (hcls : ConLeche.checkBlockClasses (pureOps .verified) (mkFEnv env₁) p₁ ctx.params
      = .ok (rd, Ms))
    {tbl : List ConLeche.NestCtorNf}
    (hRec : ConLeche.checkBlockRec (m := ConLeche.CheckM) (pureOps .verified) envC p₁ nb
      ctx.params tbl rd Ms block = .ok out) :
    ConLeche.EnvWF (ConLeche.consBlockRecsT p₁ 0 out envC) := by
  have hRec' : ConLeche.genRecCheck (pureOps .verified) (mkFEnv envC) p₁
      nb ctx.params tbl rd Ms block = .ok out := hRec
  have hpl : ctx.params.length = p₁.nP := by
    obtain ⟨cvTa0, fvsP, rest, -, hop, rfl, -⟩ := ConLeche.blockNestCtx_inv hctx
    exact ConLeche.Verify.openPisAtFvars_length _ hop
  have hMs : ∀ M ∈ Ms, ConLeche.ClassOutParams p₁.nP M := by
    intro M hM
    obtain ⟨C⟩ := ConLeche.checkBlockClasses_run hcls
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
  exact ConLeche.Cached.genRecCheck_recsWF hwfC hRec' hpl hMs

omit [SetTheory V] in
/-- **A member class, read off its major's run**: the block's member at its levels and canonical
parameters, its former type the member's. -/
theorem genRun_memberMajor {envC : Env} {nb : Bool}
    (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p₁ nb pos block out)
    (hg : ConLeche.ClassGenScoped R.g) :
    ∀ (cls t : Nat), (R.stage.Ms.getD cls default).member = some t →
    ∃ ms, p₁.members[t]? = some ms ∧ R.stage.Ms.getD cls default =
    ({ ind := p₁.memberNames.getD t Name.anonymous, lvls := p₁.lps.map Level.param,
       ds := R.ctx.params, nPc := p₁.nP, nIdx := ms.nIdx, ctors := ms.ctors,
       member := some t, nfs := (R.stage.Ms.getD cls default).nfs, pfvs := R.ctx.params } : TargetMajor) ∧
    R.stage.formerTysC.getD cls default = ms.cvT.type := by
  intro cls t hm
  have hi : cls < R.stage.Ms.length := by
    rcases Nat.lt_or_ge cls R.stage.Ms.length with hl | hl
    · exact hl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hl] at hm
      exact nomatch hm
  obtain ⟨key, M₀, nfs, hMs, -, ⟨CR⟩⟩ := genRun_class R hi
  have hget : R.stage.Ms.getD cls default = { M₀ with nfs := nfs } := by
    rw [List.getD_eq_getElem?_getD, hMs, Option.getD_some]
  have hpl : R.ctx.params.length = p₁.nP := hg.params_len
  obtain ⟨hlF, hallF⟩ := ConLeche.except_mapM_getElem? R.stage.hformer
  obtain ⟨b, hb, hrun⟩ := hallF cls _ (List.getElem?_eq_getElem hi)
  rw [hget] at hm ⊢
  have hmaj := CR.major
  cases hmaj with
  | member I t' ms hfn ht hms hpar nfs' =>
    obtain rfl : t' = t := by simpa using hm
    have hI : p₁.memberNames.getD t' .anonymous = I := by
      obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp ht
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      simpa using hp
    have hgetM : R.stage.Ms[cls] = R.stage.Ms.getD cls default := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    refine ⟨ms, hms, ?_, ?_⟩
    · rw [hI, List.take_of_length_le (Nat.le_of_eq hpl)]
    · rw [List.getD_eq_getElem?_getD, hb, Option.getD_some]
      rw [hgetM, hget] at hrun
      unfold ConLeche.classFormerTy at hrun
      simp only [pure, Except.pure, Except.ok.injEq] at hrun
      rw [← hrun]
      have ht' : t' < p₁.members.length := (List.getElem?_eq_some_iff.mp hms).1
      show ((p₁.members.map (fun ms : MemberShape => ms.cvT)).getD t' default).type = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, hms]; rfl
  | outside => exact nomatch hm

/-- **The block's link to the run's member classes** (`GenStageInputs.link`): a member class
is its member of the run's datum at the block's levels and canonical parameters, and the
generator's index binders (the member's former past its parameters, at the prefix's first
values) read as the datum's index telescope. -/
theorem blockGenLink (m : EnvModel V env) {isorts : List (List Level)}
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    {envC : Env} (mC : EnvModel V envC) (hag : AgreeOn env m.M mC.M)
    (hLC : mC.lfpBlocks = (BlockData.ofRun m.M p₁ isorts).toLfp :: m.lfpBlocks) {nb : Bool}
    (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p₁ nb pos block out)
    (hg : ConLeche.ClassGenScoped R.g) :
    GenBlockLink mC R.g R.rd out.length (BlockData.ofRun m.M p₁ isorts).toLfp := by
  have hmemb := genRun_memberMajor R hg
  refine ⟨by rw [hLC]; exact List.mem_cons_self, rfl, fun c hc t hm => ?_, ?_⟩
  · obtain ⟨ms, hms, heq, -⟩ := hmemb _ t hm
    have ht : t < p₁.k := (List.getElem?_eq_some_iff.mp hms).1
    have hbm : blkMem p₁ t = ms := Option.some.inj ((blkMem_getElem? ht).symm.trans hms)
    show t < p₁.k ∧ (R.stage.Ms.getD _ default).ind = _ ∧ (R.stage.Ms.getD _ default).lvls = _ ∧
      (R.stage.Ms.getD _ default).ds = _ ∧ (R.stage.Ms.getD _ default).nIdx = _
    rw [heq]
    exact ⟨ht, rfl, rfl, rfl, by rw [← hbm]; rfl⟩
  · intro ψ c hc t hm xs hxl hps ty hty is his
    obtain ⟨ms, hms, heq, hF⟩ := hmemb _ t hm
    have ht : t < p₁.k := (List.getElem?_eq_some_iff.mp hms).1
    have hbm : blkMem p₁ t = ms := Option.some.inj ((blkMem_getElem? ht).symm.trans hms)
    subst hbm
    change ConLeche.instPisWith (R.stage.Ms.getD (genClsOf R.rd c) default).ds
      (R.stage.formerTysC.getD (genClsOf R.rd c) default) = some ty at hty
    change FitsS (evalTele mC.M ψ (setFs σ₀ 0 xs) (R.stage.Ms.getD (genClsOf R.rd c) default).nIdx ρ₀ ty)
      is
    rw [heq] at hty ⊢
    rw [hF] at hty
    dsimp only at hty ⊢
    obtain ⟨hres, hfv, -, -, ⟨s, bs, hst, -⟩, -⟩ := blockFormer_facts hInd hAt hlps ht
    have hpl : R.ctx.params.length = p₁.nP := hg.params_len
    have hds : ∀ a ∈ R.ctx.params, a.looseBVarsBounded 0 = true := fun a ha => by
      obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
      obtain ⟨ty', rfl, -⟩ := hg.params i a hi
      rfl
    have hstr : ((blkMem p₁ t).cvT.type.stripPis
        (R.ctx.params.length + (blkMem p₁ t).nIdx)).isSome = true := by
      rw [hpl, hst]; rfl
    have hgl : p₁.nP ≤ xs.length := by
      rw [hxl]; show p₁.nP ≤ R.stage.pre.length; rw [genRun_pre_length R hg]; omega
    rw [(ConLeche.Sem.evalTele_instPisWith (M := mC.M) (φ := ψ) (setFs σ₀ 0 xs) R.ctx.params
      ρ₀ (blkMem p₁ t).nIdx hty hds hstr).1, show R.ctx.params = R.g.params from rfl,
      map_params_eval hg (by exact hgl), show R.g.params = R.ctx.params from rfl, hpl,
      show R.g.nP = p₁.nP from rfl]
    rw [evalTele_fvar_irrel (setFs σ₀ 0 xs) σ₀ _ _
        (hasFvar_piBody _ hfv),
      ← evalTele_congr_M hag _ _ (piBody_constsResolve _ hres)]
    exact his

/-- **The block install's records the generated stage reads** (`GenBlockRecords`): the block's
link, a member class's constructors (the block's), the recorded blocks' result indices, the
class data's ownership (coverage), the block's width and constructor count, the post-recursor
environment's well-formedness; from the outside classes' records (`GenOutLink`) and the three
open rows (an outside class's width, the large `Prop` block's fields, the class data's `Prop`
fields: the Gen lane's). -/
theorem blockGenRecords (m : EnvModel V env) {isorts : List (List Level)}
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    (hndC : (p.allCtors.map (·.1.name)).Nodup)
    (mC : EnvModel V (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁))
    (hag : AgreeOn env m.M mC.M) (hcovC : LfpCover mC [])
    (hLC : mC.lfpBlocks = (BlockData.ofRun m.M p₁ isorts).toLfp :: m.lfpBlocks) {nb : Bool}
    (R : GenRecRun .verified (mkFEnv env₁) env₁
      (mkFEnv (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) p₁ nb pos block out)
    (hg : ConLeche.ClassGenScoped R.g) {Dc : Nat → LfpDatum V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal}
    (hO : GenOutLink mC R.g R.rd out.length (BlockData.ofRun m.M p₁ isorts).toLfp Dc mc cvc)
    (hwf : ConLeche.EnvWF (ConLeche.consBlockRecsT p₁ 0 out
      (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)))
    (hwOut : ∀ (ψ : Name → Nat) (xs : List V) (c : Nat), c < out.length →
      (genCi R.g R.rd c).member = none → ∀ i : V,
      i ∈ˢ (genCls mC.M ψ R.g R.rd (BlockData.ofRun m.M p₁ isorts).toLfp Dc mc cvc).Is xs c →
      (Dc c).w ((genCls mC.M ψ R.g R.rd (BlockData.ofRun m.M p₁ isorts).toLfp Dc mc cvc).ψ c)
        = Level.eval ψ p₁.resSort)
    (hfields : p₁.large = true → ∀ (ψ : Name → Nat),
      (BlockData.ofRun m.M p₁ isorts).toLfp.w ψ = 0 → ∀ (ps : List V),
      FitsS ((BlockData.ofRun m.M p₁ isorts).toLfp.params ψ) ps → ∀ (t : V) (m' j : Nat)
      (fs fs' : List V),
      (BlockData.ofRun m.M p₁ isorts).toLfp.HFits ψ ps
        ((BlockData.ofRun m.M p₁ isorts).toLfp.carrier ψ ps) t m' j fs →
      (BlockData.ofRun m.M p₁ isorts).toLfp.HFits ψ ps
        ((BlockData.ofRun m.M p₁ isorts).toLfp.carrier ψ ps) t m' j fs' → fs = fs')
    (hprop : p₁.large = true → LfpPropFields (BlockData.ofRun m.M p₁ isorts).toLfp) :
    GenBlockRecords R mC (BlockData.ofRun m.M p₁ isorts).toLfp Dc mc cvc := by
  obtain ⟨hm, -, -, -, -, -⟩ := blockInds_keeps hInd
  have hallC : p₁.allCtors = p.allCtors := by unfold BlockShape.allCtors; rw [hm]
  have hmemb := genRun_memberMajor R hg
  refine ⟨blockGenLink m hInd hAt hlps mC hag hLC R hg, fun c hc t hmt => ?_,
    fun D hD => (mC.lfp_ok D hD).2.2.2.2.2.2, ⟨fun ψ => rfl, hwOut, fun t ht => ?_, hfields⟩, hwf,
    fun ψ c hc => ?_, hprop⟩
  · obtain ⟨ms, hms, heq, -⟩ := hmemb _ t hmt
    have ht : t < p₁.k := (List.getElem?_eq_some_iff.mp hms).1
    have hbm : blkMem p₁ t = ms := Option.some.inj ((blkMem_getElem? ht).symm.trans hms)
    subst hbm
    change (BlockData.ofRun m.M p₁ isorts).toLfp.nctors t =
        (R.stage.Ms.getD (genClsOf R.rd c) default).ctors.length ∧
      ∀ i ctor, (R.stage.Ms.getD (genClsOf R.rd c) default).ctors[i]? = some ctor → _
    rw [heq]
    refine ⟨rfl, fun i ctor hi => ?_⟩
    have hil : i < (blkMem p₁ t).ctors.length := (List.getElem?_eq_some_iff.mp hi).1
    have hbc : blkCtor p₁ t i = ctor := by
      unfold blkCtor; rw [List.getD_eq_getElem?_getD, hi]; rfl
    subst hbc
    exact ⟨rfl, p₁.nP, (blkMem p₁ t).cvT.name, blockCtors_find (hallC ▸ hndC) ht hil⟩
  · -- a member's constructors are among the block's
    show (blkMem p₁ t).ctors.length ≤ ConLeche.numCtorsOf p₁.members
    have key : ∀ (l : List MemberShape) (i : Nat), i < l.length →
        (l.getD i default).ctors.length ≤ ConLeche.numCtorsOf l := by
      intro l
      induction l with
      | nil => intro i hi; exact absurd hi (Nat.not_lt_zero _)
      | cons a l ih =>
        intro i hi
        cases i with
        | zero => simp [ConLeche.numCtorsOf]
        | succ i =>
          have := ih i (by simpa using hi)
          simp only [List.getD_cons_succ, ConLeche.numCtorsOf]
          omega
    exact key p₁.members t ht
  · -- the class data are recorded blocks, which coverage owns
    cases hmc : (R.g.cls.getD (genClsOf R.rd c) default).member with
    | some t =>
      rw [(genClsS_member (M := mC.M) (ψ := ψ) (DB := (BlockData.ofRun m.M p₁ isorts).toLfp)
        (Dc := Dc) (mc := mc) (cvc := cvc) (by rw [hmc]; rfl)).1]
      exact hcovC.own _ (by rw [hLC]; exact List.mem_cons_self)
    | none =>
      rw [(genClsS_out (M := mC.M) (ψ := ψ) (DB := (BlockData.ofRun m.M p₁ isorts).toLfp)
        (Dc := Dc) (mc := mc) (cvc := cvc) hmc).1]
      exact hcovC.own _ (hO c hc hmc).1.hD

end Stage

end ConLeche.Model
