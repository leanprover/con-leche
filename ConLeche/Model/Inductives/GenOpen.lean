module

public import ConLeche.Model.Inductives.BlockStep
import ConLeche.Model.Inductives.ClassInduction
import ConLeche.Model.Inductives.ClassComparisonRun
import ConLeche.Model.Inductives.BlockCtorsStage
import ConLeche.Model.Inductives.BlockGaps
import ConLeche.Model.Inductives.GenParamsLive
import ConLeche.Model.Inductives.GenRunRowsMF
import ConLeche.Model.Inductives.ContCover
import ConLeche.Model.Inductives.GenRulesRun
import ConLeche.Model.Inductives.GenSplitRun
import ConLeche.Model.Inductives.GenRecPreRun
import ConLeche.Model.Inductives.BlockRecs
import ConLeche.Model.Inductives.BlockInstall
import ConLeche.Model.Inductives.GenOpenRun
import ConLeche.Model.Inductives.BlockFormers
import ConLeche.Model.Inductives.BlockOff
import ConLeche.Semantics.Inductives.BlockConsFind

public section

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory ConLeche.SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal BlockShape TargetMajor
  GenRecRun NestCtx NestHole NestFieldKind pureOps mkFEnv ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

variable {env env₁ : Env} {block : List ConstantInfo} {p p₁ : BlockShape} {isRec : Bool}
  {sortsss : List (List (List Level))} {kinds : List (List (List NestFieldKind))}
  {nfs : List (List Expr)} {pos : ConLeche.NestState} {nb : Bool}
  {out : List (ConstantVal × TargetMajor × List Expr)}

/-! ## The walk's model -/

/-- **A model of the formers' environment agreeing with the constructors' model on it**: the
formers valued by their true leaves (`blockFormers_real`), which the constructors' model holds at
the members' names. -/
theorem blockFormers_agreeC (m : EnvModel V env) (hoff : OffBase env m.M)
    (hcov : LfpCover m [])
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    (hresM : ∀ ms ∈ p.members, ConLeche.reservedBasisNames.contains ms.cvT.name = false)
    (hnd : p.memberNames.Nodup) (isorts : List (List Level)) {envC : Env}
    (mC : EnvModel V envC) (hagC : AgreeOn env m.M mC.M)
    (hformC : ∀ c, c < p₁.k →
      mC.M (blkMem p₁ c).cvT.name = (BlockData.ofRun m.M p₁ isorts).formerLeaf c) :
    ∃ m₁ : EnvModel V env₁, AgreeOn env₁ m₁.M mC.M ∧ m₁.lfpBlocks = m.lfpBlocks ∧
      OffBase env₁ m₁.M ∧ LfpCover m₁ p₁.memberNames ∧ AgreeOn env m.M m₁.M := by
  have ⟨m₁, hag, hL, hoff₁, hcov₁, hval⟩ :=
    blockFormers_real m hoff hcov hInd hAt hlps hresM hnd isorts
  refine ⟨m₁, fun n hn => ?_, hL, hoff₁, hcov₁, hag⟩
  have hnd₁ : p₁.memberNames.Nodup := by rw [(blockInds_keeps hInd).2.2.2.1]; exact hnd
  cases hc : p₁.memberNames.contains n with
  | false =>
    have he : (env.find? n).isSome = true := by rw [← blockInds_find_off hInd hAt hc]; exact hn
    exact (hag n he).symm.trans (hagC n he)
  | true =>
    obtain ⟨c, hck, -, hname, -⟩ := blockInds_find_member hInd hAt hnd₁ hc
    have hn' : (blkMem p₁ c).cvT.name = n := by
      rw [← hname]; exact (blockMemberAt hInd hAt hck).name
    rw [← hn', hval c hck, hformC c hck]


/-! ## At the run -/

theorem genOpenS_of : GenOpen V := by
  intro env env₁ block p p₁ isRec sortsss kinds nfs pos isorts nb out m hoff hcov hN hInd hAt
    hlps hClps hresM hresC hnd hndC hCtors hPos hsorts mC hagC hformC hctorC hLC hoffC hcovC R
    hndO hres
  have hDB : (BlockData.ofRun m.M p₁ isorts).toLfp ∈ mC.lfpBlocks := by
    rw [hLC]; exact List.mem_cons_self
  have ⟨m₁, hag₁, hL₁, hoff₁, hcov₁, hag⟩ :=
    blockFormers_agreeC m hoff hcov hInd hAt hlps hresM hnd isorts mC hagC hformC
  have ⟨hg, hTbl, hMc, hresolve, hT, _⟩ :=
    blockGenScoped m₁.wf mC.wf hInd hAt hlps hCtors hPos R
  have L := blockGenLink m hInd hAt hlps mC hagC hLC R hg
  have hC := genClsS_ok_run R mC hcovC hDB (fun c hc t hm => (L.mem c hc t hm).1)
  have hfindI : ∀ n cv caps,
      (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁).find? n = some (.indInfo cv caps) →
      env₁.find? n = some (.indInfo cv caps) :=
    fun _ _ _ h => ConLeche.Semantics.consBlockCtors_find?_indInfo h
  have O := genRun_outLink R mC hoffC hcovC (BlockData.ofRun m.M p₁ isorts).toLfp hfindI
  have hwOut := genRun_wOut R mC hoffC hcovC (BlockData.ofRun m.M p₁ isorts).toLfp hfindI
  have hfields := blockFields_run m hoff hcov hInd hAt hlps hClps hresM hresC hnd hndC hCtors
    hPos hsorts
  have hmaj := genRun_majNames hInd hndC mC hcovC R
  have hwf := genRun_recsWF mC.wf R
  have B := blockGenRecords m hInd hAt hlps hndC mC hagC hcovC hLC R hg O hwf hwOut hfields
  refine genRecStage_run R mC hC hoffC hg B O hmaj (genLpsSubS_ofRun m.M p₁ isorts)
    (fun _ hrec => genLaws_of hInd hndC R mC hndO hres
      (agreeOn_recConsM (genRun_names_fresh R)) hrec) ?_
  intro ψ xs hxs Q step
  let DB := (BlockData.ofRun m.M p₁ isorts).toLfp
  let J := genCalls R mC DB ψ xs Q
  have hnames := (blockInds_keeps hInd).2.2.2.1
  have nd : p₁.memberNames.Nodup := hnames.symm ▸ hnd
  have off : ∀ n, (env.find? n).isSome = true → n ∉ p₁.memberNames := by
    intro n hn h
    rw [hnames] at h
    obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp h
    have fresh : env.find? ms.cvT.name = none :=
      ConLeche.Semantics.checkBlockInds_fresh hInd ms.cvT (List.mem_map_of_mem hms)
    rw [fresh] at hn; exact nomatch hn
  have ext : ∀ n, (env.find? n).isSome = true → (env₁.find? n).isSome = true := by
    intro n hn
    rw [blockInds_find_off hInd hAt (by simpa using off n hn)]
    exact hn
  have fresh : ∀ D ∈ m₁.lfpBlocks, ∀ n ∈ D.names, n ∉ DB.names := by
    rw [hL₁]
    intro D hd n hn
    obtain ⟨i, hi, rfl⟩ := lfp_mem_names hcov hd hn
    have ⟨_, _, he⟩ := LfpCover.member_find hd hi
    exact off _ (by rw [he]; rfl)
  have run := rootRunS_of m₁.wf hInd hAt hlps hClps hCtors hPos
  have ⟨ctx, holes, hk⟩ := genRoot R
  have fit := genParamsLive_member R hg m.M mC.M hagC (hresolve _ (blkMem_mem hk))
    (hMc _ (blkMem_mem hk)) isorts ψ xs hxs
  have trace := genTrace R mC DB hg hTbl (genCtorNamesS_of R hmaj) L B.memCtors O ψ xs
    hxs.length_eq Q
  have np : R.g.nP ≤ xs.length := by
    have ht : R.ctx.nP ≤ xs.length := trace.pre
    rw [R.ctx_params_length.2] at ht; exact ht
  have members := genMembers R mC L hg nd np fit Q
  have base := genBase m m₁ hoff hag isorts hInd hAt run
    (fun ms hm => Expr.constsResolve_of_find ext (hresolve ms hm)) R fit
  have par : ∀ x ∈ R.ctx.params, Expr.LeavesBounded x ∧ FvarsOk m₁.M ψ (prefixVal xs) x := by
    intro x hx
    have ⟨bounded, _, placed⟩ := base x (List.mem_append_left _ hx)
    refine ⟨bounded, FvarsOk.congr_σ ?_ (R.ctx_params_scb hg x hx).1 placed⟩
    intro i hi
    rw [R.ctx_params_length.2] at hi
    change blockFrame p₁.nP p₁.k (xs.take p₁.nP) _ [] i = xs.getD i empty
    simp [blockFrame, hi, List.getD_eq_getElem?_getD]
  have keys : J.Keys m₁ := genKeys hoff₁ hoffC hag₁ hg hT hcovC (by rw [hL₁]; exact hLC)
    fresh L O par (fun _ hc => genRun_comparison m hoff hInd hAt hlps hnd mC
      (blockCtors_ext hCtors) hagC hoffC R hg hT hxs hc)
  have deriv : J.Derivation m₁ R.st.ctorNfs.toList (genIhd mC.M ψ R.g R.rd xs) :=
    ⟨m₁.storedFacts (natFacts_formers hN hInd hAt hresM),
      (show ContCover m₁ R.ctx by rw [ctx]; exact rootCtx_contCover hcov₁),
      keys, trace, hC ψ, ⟨step⟩⟩
  have read := ctorReads_of_run m hoff m₁ hag hoff₁ isorts hInd hAt hCtors run nd
    (rootOutS_of_run m₁ hoff₁ run) ψ _ fit
  rw [holes] at base
  exact deriv.induct (genSeeds R hCtors run hg mC DB ψ xs Q) ctx run hCtors members
    (isorts := isorts) (M := m.M) rfl
    (agreeOff_of_run hInd hAt nd m.wf m₁.wf m₁.laws.basis_pinned.natKinds hag) base
    (fun c hc j hj => (read c hc j hj).1.dom)

end ConLeche.Model
