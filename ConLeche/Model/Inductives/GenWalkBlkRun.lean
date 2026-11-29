module

public import ConLeche.Model.Inductives.GenWalkDomRun
public import ConLeche.Model.Inductives.GenIndRun
public import ConLeche.Model.Inductives.BlockCtorsStageS
import ConLeche.Model.Inductives.BlockOffS

public section

/-!
# The walk premise of the class induction at a plain block, at the block install's situation
(task NOTERM, wave B, L5 Gen bulk, phase 4)

* `GenWalkSynS` — the model-free reading of one recursive field of a member class's
  constructor that the value proof needs, stated exactly: at every root telescope derivation
  of the constructor's crest whose outputs close to the recorded normal form, the walk's kind of
  the field is recursive or reflexive at a member `t` that is the callee class's member, the
  walked field resolves (annotations forgotten), and one parallel substitution `s` moves it to
  the rule's frame (parameters kept, the earlier fields renamed to the declared fields, member
  `t`'s hole read back as its inductive at the canonical parameters), the root entry's field
  being the moved walked field up to annotations and K.53′ holding between it and the datum's
  field `W` that the generator opens (`ClassGen.ihParts`).  Producer: the generated stage's run
  (`genK53_entry` at the root entry `rootEntry_mem`, `targetPiDomsWith_close`,
  `replaceFVars_erasedEq_substFvars`, the kind exclusion by the leaf's head) — not yet assembled.
* `genWalkDomBlkS_of` — `GenWalkDomBlkS` at the situation of `GenOpenS`, from `GenWalkSynS`:
  the crest's readings `RootReadsS` at the dummy model of the formers' environment
  (`rootReads_of_run`), the walk's derivation (`rootWalk_outTele`), one field by `walkField_dom`.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche.SetTheory (InTupleSpace TupleLe)
open ConLeche.SetTheory.Tower (TeleS FitsS teleNth)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal NestFieldKind PosD PosTree pureOps
  ρ₀ BlockShape TargetMajor ClassGen ClassCtor ClassRead GenRecRun NestState mkFEnv
  closeTelescope openPisAtFvars targetPiDomsWith)

universe w

variable {V : Type w} [SetTheory V]

/-- The generator's declared fields of a constructor, opened at the rule prefix. -/
@[expose] def genFvs (g : ClassGen) (x : ClassCtor) : List Expr :=
  ((openPisAtFvars x.nF x.tyD g.pre.length).map (·.1)).getD []

/-- The generator's walked field `i` of a constructor, at the declared fields. -/
@[expose] def genW (g : ClassGen) (x : ClassCtor) (i : Nat) : Expr :=
  ((targetPiDomsWith (genFvs g x) x.tyN).getD []).getD i default

/-- **The model-free reading of the recursive fields** (see the module docstring). -/
@[expose] def GenWalkSynS {envI envC : Env} {pp : BlockShape} {nb : Bool} {pos : NestState}
    {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (env₁ : Env) (p : BlockShape) (kinds : List (List (List NestFieldKind))) : Prop :=
  ∀ c, c < out.length → ∀ tc, (genCi R.g R.rd c).member = some tc →
  ∀ j (l : Nat) (r : Nat × Nat × Nat), (genCtorAt R.g R.rd c j).recs[l]? = some r →
  ∀ (ts : List PosTree) (nds : List Expr) (cur : Expr),
    PosD (pureOps .verified) env₁ (rootCtx p env₁)
      (.tele [] ((rootCtx p env₁).hiAt 0) (blkCtor p tc j).2 0 (rootCrest p env₁ tc j)
        ((kinds.getD tc []).getD j []) nds cur) ts →
    ∃ (t : Nat) (s : Nat → Expr) (N : Name) (lps : List Level) (params : List Expr)
      (fR leafR : Expr) (teleR : List Expr) (I : Name) (us us' : List Level)
      (Pw xsO : List Expr) (leaf' : Expr),
      tc < p.k ∧ r.1 < (blkCtor p tc j).2 ∧ r.1 < nds.length ∧
      (((kinds.getD tc []).getD j [])[r.1]? = some (.recursive t) ∨
        ((kinds.getD tc []).getD j [])[r.1]? = some (.reflexive t)) ∧
      (genCi R.g R.rd (genRecIdx R.rd r.2.1)).member = some t ∧
      RNF env₁ (nds.getD r.1 default) ∧
      (∀ v, v < p.nP + p.k + r.1 →
        (s v).fvarsBelow (R.g.pre.length + (genCtorAt R.g R.rd c j).nF) ∧
          (s v).looseBVarsBounded 0 = true) ∧
      (∀ v, v < p.nP → ∃ ty, s v = .fvar v ty) ∧
      (∀ i', i' < r.1 → ∃ ty, s (p.nP + p.k + i') = .fvar (R.g.pre.length + i') ty) ∧
      s (p.nP + t) = Expr.mkAppN (.const N lps) params ∧
      params.length = (R.g.cls.getD r.2.1 default).nPc ∧
      Expr.ErasedEq fR (Expr.substFvars (p.nP + p.k + r.1)
        (R.g.pre.length + (genCtorAt R.g R.rd c j).nF) s (nds.getD r.1 default)) ∧
      (genW R.g (genCtorAt R.g R.rd c j) r.1).stripPis r.2.2 = some (teleR, leafR) ∧
      leafR.getAppFn = .const I us ∧
      fR.eraseFVarTys = (Expr.mkPisOf teleR (Expr.mkAppN (.const I us')
        (Pw ++ leafR.getAppArgs.drop (R.g.cls.getD r.2.1 default).nPc))).eraseFVarTys ∧
      Pw.length = (R.g.cls.getD r.2.1 default).nPc ∧
      openPisAtFvars r.2.2 (genW R.g (genCtorAt R.g R.rd c j) r.1)
        (R.g.pre.length + (genCtorAt R.g R.rd c j).nF) = some (xsO, leaf')

/-- **The walk premise of the class induction at a plain block** (`GenWalkDomBlkS`) at the
situation of `GenOpenS`, from the model-free field reading `GenWalkSynS` (see the module
docstring). -/
theorem genWalkDomBlkS_of {env env₁ : Env} {p p₁ : BlockShape} {isRec : Bool}
    {sortsss : List (List (List Level))} {kinds : List (List (List NestFieldKind))}
    {nfs : List (List Expr)} {pos : NestState} {isorts : List (List Level)}
    {nb : Bool} {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
    (m : EnvModelS V env) (hoff : OffBase env m.M) (hcov : LfpCover m [])
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    (hClps : ∀ c ∈ p.allCtors, c.1.levelParams = p.lps)
    (hresM : ∀ ms ∈ p.members, ConLeche.reservedBasisNames.contains ms.cvT.name = false)
    (hnd : p.memberNames.Nodup)
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss)
    (hPos : ConLeche.PositivityRun (pureOps .verified) env₁ env₁.find? p₁ kinds nfs pos)
    (mC : EnvModelS V (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁))
    (hagC : AgreeOn env m.M mC.M)
    (R : GenRecRun .verified (mkFEnv env₁) env₁
      (mkFEnv (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) p₁ nb pos block out)
    (hsyn : GenWalkSynS R env₁ p₁ kinds)
    (Dc : Nat → LfpDatumS V) (mc : Nat → Nat) (cvc : Nat → ConstantVal) :
    GenWalkDomBlkS mC R.g R.rd out.length (BlockDataS.ofRun m.M p₁ isorts).toLfp Dc mc cvc := by
  intro hall ψ xs hxs Y hY _ c hc hl t₀ _ j fs hf l r q hr hq
  -- the class, a member's
  obtain ⟨hDc, hψc, hmc, hpc⟩ := genClsS_member (M := mC.M) (ψ := ψ)
    (DB := (BlockDataS.ofRun m.M p₁ isorts).toLfp) (Dc := Dc) (mc := mc) (cvc := cvc) (hall c hc)
  obtain ⟨tc, htc⟩ : ∃ tc, (genCi R.g R.rd c).member = some tc :=
    Option.isSome_iff_exists.mp (hall c hc)
  have hmc' : (genClsS mC.M ψ R.g R.rd (BlockDataS.ofRun m.M p₁ isorts).toLfp Dc mc cvc).m c = tc := by
    rw [hmc]; simp only [genCi] at htc; rw [htc]; rfl
  have hps : FitsS ((BlockDataS.ofRun m.M p₁ isorts).params ψ) (xs.take R.g.nP) := by
    have := hl.2; rw [hDc, hψc, hpc] at this; exact this
  rw [hmc'] at hf ⊢
  -- the models
  obtain ⟨hm, -, -, hnm₁, -, -⟩ := blockInds_keeps hInd
  have hnd₁ : p₁.memberNames.Nodup := by rw [hnm₁]; exact hnd
  obtain ⟨m₁, hag₁, -, hoff₁, hcov₁, -⟩ := blockFormers_dummy m hoff hcov hInd hAt hresM hnd
  have hrun := rootRunS_of m₁.wf hInd hAt hlps hClps hCtors hPos
  let K : ∀ ψ : Name → Nat, ContAccKitS m₁.M ψ (p₁.resSort.eval ψ) (rootCtx p₁ env₁) env₁ :=
    fun ψ => ContAccKitS.nested m₁ ψ (p₁.resSort.eval ψ) (rootCtx p₁ env₁)
      (frameStepS_of (frameReadS_of m₁ hoff₁ ψ _ _))
  have hK : ∀ (ψ : Name → Nat) (c : Nat), c < p₁.k → ∀ j, j < (blkMem p₁ c).ctors.length →
      (∃ k ∈ (kinds.getD c []).getD j [], k.flat = false) → (K ψ).ok :=
    fun ψ _ _ _ _ _ =>
      by rw [ContAccKitS.nested_ok]; exact ⟨rootCtx_contCoverS hcov₁, rfl⟩
  have hout := rootOutS_of_run m₁ hoff₁ hrun K hK
  have hO1 := agreeOff_of_run hInd hAt hnd₁ m.wf m₁.wf m₁.laws.basis_pinned.natKinds hag₁
  have hO2 := agreeOff_of_run hInd hAt hnd₁ m.wf m₁.wf m₁.laws.basis_pinned.natKinds hagC
  have hM : AgreeOff env₁ (rootCtx p₁ env₁).names m₁.M mC.M := hO1.symm.trans hO2
  -- the generator's `ih`
  have hrm : r ∈ (genCtorAt R.g R.rd c j).recs := List.mem_of_getElem? hr
  unfold genIhdS at hq
  dsimp only at hq
  rw [List.getElem?_map, hr, Option.map_some, Option.some.injEq] at hq
  subst hq
  -- the member constructor
  have hj : j < (blkMem p₁ tc).ctors.length := hf.1
  have htck : tc < p₁.k := by
    refine Nat.lt_of_not_le fun hk => ?_
    have : blkMem p₁ tc = default := by
      unfold blkMem
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp only [BlockShape.k] at hk; omega)]
      rfl
    have h0 : (default : ConLeche.MemberShape).ctors = [] := rfl
    rw [this, h0] at hj; exact absurd hj (Nat.not_lt_zero _)
  have hRR := rootReads_of_run m hoff m₁ hag₁ hoff₁ isorts hInd hAt hCtors hrun hnd₁ hout ψ _ hps
    tc htck j hj
  obtain ⟨ts, nds, cur, htele, -, -⟩ := rootWalk_outTele m₁ hoff₁ hrun ψ (K ψ) htck hj
    (hK ψ tc htck j hj)
  obtain ⟨A, -, -, -, -, hstA, -, -, hE, hfr, -⟩ := rootCtor_facts hCtors hrun hnd₁ htck hj
  obtain ⟨t, s, N, lps, params, fR, leafR, teleR, I, us, us', Pw, xsO, leaf', -, hi, hin, hk,
    hmt, hres, hsFB, hsP, hsI, hsh, hpl, hfR, hstW, hlf, hK, hPw, hop⟩ :=
    hsyn c hc tc htc j l r hr ts nds cur htele
  have hgd : nds.getD r.1 default = nds[r.1] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hin]; rfl
  rw [hgd] at hres hfR
  have hxl : xs.length = R.g.pre.length := by simpa using hxs.length_eq
  have hpsl : (xs.take R.g.nP).length = p₁.nP := hps.length_eq
  have hfl : fs.length = (blkCtor p₁ tc j).2 := hf.2.1.length_eq
  have hop' : R.g.ihParts r.2.1 r.2.2 (genW R.g (genCtorAt R.g R.rd c j) r.1)
      (R.g.pre.length + (genCtorAt R.g R.rd c j).nF) =
      some (xsO, leaf'.getAppArgs.drop (R.g.cls.getD r.2.1 default).nPc) := by
    unfold ClassGen.ihParts; rw [hop]; rfl
  simp only [genW, genFvs] at hop'
  have hσ : ∀ v, v < (BlockDataS.ofRun m.M p₁ isorts).nP + (BlockDataS.ofRun m.M p₁ isorts).k + r.1 →
      ¬ ((BlockDataS.ofRun m.M p₁ isorts).nP ≤ v ∧
        v < (BlockDataS.ofRun m.M p₁ isorts).nP + (BlockDataS.ofRun m.M p₁ isorts).k) →
      eval mC.M ψ (setFs σ₀ 0 (xs ++ fs)) ρ₀ (s v) =
        blockFrame (BlockDataS.ofRun m.M p₁ isorts).nP (BlockDataS.ofRun m.M p₁ isorts).k
          (xs.take R.g.nP) ((BlockDataS.ofRun m.M p₁ isorts).toLfp.holes ψ (xs.take R.g.nP) Y)
          (fs.take r.1) v := by
    intro v hv hnh
    have hmin := hpsl
    simp only [List.length_take] at hmin
    have hsetAt : ∀ k, k < (xs ++ fs).length → setFs σ₀ 0 (xs ++ fs) k = (xs ++ fs).getD k empty :=
      fun k hk => by have := setFs_at (xs ++ fs) (σ := (σ₀ : Nat → V)) (i := 0) (k := k) hk
                     rwa [Nat.zero_add] at this
    by_cases hvP : v < p₁.nP
    · obtain ⟨ty, hty⟩ := hsP v hvP
      rw [hty, eval_fvar, hsetAt v (by simp; omega)]
      unfold blockFrame
      simp only [show v < (BlockDataS.ofRun m.M p₁ isorts).nP from hvP, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left
        (by omega), List.getElem?_take_of_lt (by omega)]
    · have hv2 : p₁.nP + p₁.k ≤ v := by
        simp only [show (BlockDataS.ofRun m.M p₁ isorts).nP = p₁.nP from rfl,
          show (BlockDataS.ofRun m.M p₁ isorts).k = p₁.k from rfl] at hnh; omega
      obtain ⟨i', rfl⟩ : ∃ i', v = p₁.nP + p₁.k + i' := ⟨v - (p₁.nP + p₁.k), by omega⟩
      have hi' : i' < r.1 := by
        simp only [show (BlockDataS.ofRun m.M p₁ isorts).nP = p₁.nP from rfl,
          show (BlockDataS.ofRun m.M p₁ isorts).k = p₁.k from rfl] at hv; omega
      obtain ⟨ty, hty⟩ := hsI i' hi'
      rw [hty, eval_fvar, hsetAt _ (by simp; omega)]
      unfold blockFrame
      simp only [show ¬ p₁.nP + p₁.k + i' < (BlockDataS.ofRun m.M p₁ isorts).nP by
          show ¬ p₁.nP + p₁.k + i' < p₁.nP; omega,
        show ¬ p₁.nP + p₁.k + i' < (BlockDataS.ofRun m.M p₁ isorts).nP +
          (BlockDataS.ofRun m.M p₁ isorts).k by show ¬ p₁.nP + p₁.k + i' < p₁.nP + p₁.k; omega,
        ↓reduceIte]
      rw [show p₁.nP + p₁.k + i' - ((BlockDataS.ofRun m.M p₁ isorts).nP +
        (BlockDataS.ofRun m.M p₁ isorts).k) = i' from by show p₁.nP + p₁.k + i' - (p₁.nP + p₁.k) = i'; omega]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right
        (by omega), List.getElem?_take_of_lt hi', show R.g.pre.length + i' - xs.length = i' by omega]
  obtain ⟨-, htk, hdom, hfit⟩ := walkField_dom (M := mC.M) hRR (redSoundS_of m₁ hoff₁ ψ)
    (by rw [rootCtx_hiAt]; rfl) rfl hM htele (by rw [rootCtx_hiAt]; exact hfr)
    (by rw [stripPis_isSome_erasedEq _ hE]; exact hstA) hY hf.2.1 hi hin hk
    (fun h => rootCtx_nIdx p₁ env₁ h) hres
    (s := s) (σR := setFs σ₀ 0 (xs ++ fs)) (fun v hv => (hsFB v hv).1) (fun v hv => (hsFB v hv).2)
    hσ hsh hpl hfR hstW hlf hK hPw hop
  obtain ⟨tq, htq⟩ := (⟨t, hmt⟩ : ∃ t', (genCi R.g R.rd (genRecIdx R.rd r.2.1)).member = some t')
  have hmq : (genClsS mC.M ψ R.g R.rd (BlockDataS.ofRun m.M p₁ isorts).toLfp Dc mc cvc).m
      (genRecIdx R.rd r.2.1) = t := by
    rw [(genClsS_member (M := mC.M) (ψ := ψ) (DB := (BlockDataS.ofRun m.M p₁ isorts).toLfp)
      (Dc := Dc) (mc := mc) (cvc := cvc) (c := genRecIdx R.rd r.2.1)
      (by simp only [genCi] at hmt; rw [hmt]; rfl)).2.2.1]
    simp only [genCi] at hmt; rw [hmt]; rfl
  dsimp only
  rw [hop', hmq]
  simp only [Option.getD_some]
  exact ⟨fun bs hbs => hfit bs hbs, hdom⟩

/-- **THE CLASS INDUCTION AT A PLAIN BLOCK, FROM THE RUN** (`genRun_ind`'s branch where every
class is a member, its walk premise `GenWalkDomBlkS` discharged by `genWalkDomBlkS_of`), at the
situation of `GenOpenS`, from the model-free field reading `GenWalkSynS`. -/
theorem genRun_ind_plain {env env₁ : Env} {p p₁ : BlockShape} {isRec : Bool}
    {sortsss : List (List (List Level))} {kinds : List (List (List NestFieldKind))}
    {nfs : List (List Expr)} {pos : NestState} {isorts : List (List Level)}
    {nb : Bool} {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
    (m : EnvModelS V env) (hoff : OffBase env m.M) (hcov : LfpCover m [])
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    (hClps : ∀ c ∈ p.allCtors, c.1.levelParams = p.lps)
    (hresM : ∀ ms ∈ p.members, ConLeche.reservedBasisNames.contains ms.cvT.name = false)
    (hnd : p.memberNames.Nodup)
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss)
    (hPos : ConLeche.PositivityRun (pureOps .verified) env₁ env₁.find? p₁ kinds nfs pos)
    (mC : EnvModelS V (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁))
    (hagC : AgreeOn env m.M mC.M)
    (R : GenRecRun .verified (mkFEnv env₁) env₁
      (mkFEnv (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) p₁ nb pos block out)
    {Dc : Nat → LfpDatumS V} {mc : Nat → Nat} {cvc : Nat → ConstantVal}
    (hC : ∀ ψ, (genClsS mC.M ψ R.g R.rd (BlockDataS.ofRun m.M p₁ isorts).toLfp Dc mc
      cvc).Ok mC.M out.length)
    (hg : ConLeche.ClassGenScoped R.g)
    (L : GenBlockLinkS mC R.g R.rd out.length (BlockDataS.ofRun m.M p₁ isorts).toLfp)
    (O : GenOutLinkS mC R.g R.rd out.length (BlockDataS.ofRun m.M p₁ isorts).toLfp Dc mc cvc)
    (hM : GenMemCtorsS (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) R.g R.rd out.length
      (BlockDataS.ofRun m.M p₁ isorts).toLfp)
    (hmaj : GenMajNamesS R.g)
    (hall : ∀ c, c < out.length → (R.g.cls.getD (genClsOf R.rd c) default).member.isSome = true)
    (hsyn : GenWalkSynS R env₁ p₁ kinds) :
    GenClassIndS mC.M R.g R.rd out.length (genRunTys out) (BlockDataS.ofRun m.M p₁ isorts).toLfp
      Dc mc cvc hC := by
  have hnd' := genCtorNamesS_of R hmaj
  have hW := genWalkDomBlkS_of (isorts := isorts) m hoff hcov hInd hAt hlps hClps hresM hnd
    hCtors hPos mC hagC R hsyn Dc mc cvc
  intro ψ xs hxs
  exact genClsS_classInd_walk (hC ψ) hall
    (fun c hc j hj => genRuleRunS_of_run R hnd' hc (genRun_nCtS R mC hM O ψ c hc j hj)
      (genRun_idxLen R mC.wf hg hnd' c hc j (genRun_nCtS R mC hM O ψ c hc j hj)))
    (fun c hc j hj => genRun_nF_member R mC L hM O ψ hc (hall c hc) hj)
    hxs.length_eq (hW hall ψ xs hxs)

end ConLeche.Model
