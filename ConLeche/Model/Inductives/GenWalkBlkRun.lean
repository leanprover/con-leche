module

public import ConLeche.Model.Inductives.GenWalkDomRun
public import ConLeche.Model.Inductives.GenIndRun
import ConLeche.Model.Inductives.BlockCtorsStage
public import ConLeche.Verify.EnvExt.Reads
import ConLeche.Model.Inductives.BlockOff
import ConLeche.Model.Inductives.GenWalkSynRun
import ConLeche.Model.Inductives.TargetCallTie
import ConLeche.Model.Inductives.GenRecPreRun
import ConLeche.Model.Inductives.GenNodeCalls
import ConLeche.Model.Inductives.GenRuleSyn
import ConLeche.Model.Inductives.GenRuleDec
import ConLeche.Verify.IndFrame
import ConLeche.Verify.Inductives.PosDerivInv
import ConLeche.Verify.Inductives.ClassMatchRun
import ConLeche.Verify.EnvExt
import ConLeche.Verify.InferLeaves
import ConLeche.Verify.Cached.Erase
import ConLeche.Model.Inductives.BlockRecs
import ConLeche.Verify.Inductives.GenRecScoped
import ConLeche.Verify.Inductives.NestNfScope
import ConLeche.Semantics.Inductives.BlockConsFind

public section

/-!
# The walk premise of the class induction at a plain block, at the block install's situation
(task NOTERM, wave B, L5 Gen bulk, phase 4)

* `GenWalkSyn` — the model-free reading of one recursive field of a member class's
  constructor that the value proof needs, stated exactly: at every root telescope derivation
  of the constructor's crest whose outputs close to the recorded normal form, the walk's kind of
  the field is recursive or reflexive at a member `t` that is the callee class's member, the
  walked field resolves (annotations forgotten), and one parallel substitution `s` moves it to
  the rule's frame (parameters kept, the earlier fields renamed to the declared fields, member
  `t`'s hole read back as its inductive at the canonical parameters), the root entry's field
  being the moved walked field up to annotations and K.53′ holding between it and the datum's
  field `W` that the generator opens (`ClassGen.ihParts`).  Stated at a call whose callee class
  is a member (the own-group calls at the root; a nested field lands at an outside class).
* `genWalkSynS_of` (model-free) — `GenWalkSyn` from the run: K.53′ (`genK53_entry`) at the
  root entry (`CtorsRecRoot`, kept by the seeds' walk, `genRun_pos_sub`), the entry's field the
  walked one moved by `callSubst` (`targetPiDomsWith_close`, `dom_erasedEq_callSubst`), the
  ordinary, frame-hole and container kinds excluded by the K.53′ tower's member head
  (`k53_head`, `nestOcc_substFvars_zero`), the normal form resolving (the walk's whnf keeps
  resolution, `knot_ext` at the formers' environment; `posD_teleOut`); `genWalkSynS_run` at the
  premises of `GenOpen`, `genRun_ind_plain_run` the class induction without the premise.
* `genWalkDomBlkS_of` — `GenWalkDomBlk` at the situation of `GenOpen`, from `GenWalkSyn`:
  the crest's readings `RootReads` at the dummy model of the formers' environment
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
@[expose] def GenWalkSyn {envI envC : Env} {pp : BlockShape} {nb : Bool} {pos : NestState}
    {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (env₁ : Env) (p : BlockShape) (kinds : List (List (List NestFieldKind))) : Prop :=
  ∀ c, c < out.length → ∀ tc, (genCi R.g R.rd c).member = some tc →
  ∀ j (l : Nat) (r : Nat × Nat × Nat), (genCtorAt R.g R.rd c j).recs[l]? = some r →
  (genRecIdx R.rd r.2.1 < out.length →
    (genCi R.g R.rd (genRecIdx R.rd r.2.1)).member.isSome = true) →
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

/-- **The walked-field row at the own-group calls of the member classes** (`GenWalkDom` at
one member class and one call whose callee class is a member, no plain-block premise): at a hole
fit at a tuple `Y` of the block's index sets, the `ih`'s index arguments fit the callee's index
telescope along its telescope, and the clause's field domain is `∀ a⃗, hole (indices)` over it. -/
@[expose] def GenWalkDomMem {envC : Env} (mC : EnvModel V envC) (g : ClassGen)
    (rd : ClassRead) (K : Nat) (DB : LfpDatum V) (Dc : Nat → LfpDatum V) (mc : Nat → Nat)
    (cvc : Nat → ConstantVal) : Prop :=
  ∀ (ψ : Name → Nat) (xs : List V), FitsS (openTele mC.M ψ ρ₀ σ₀ 0 g.pre) xs →
  ∀ Y, InTupleSpace (DB.w ψ) DB.N (DB.idx ψ (xs.take g.nP)) Y →
  ∀ c, c < K → (g.cls.getD (genClsOf rd c) default).member.isSome = true →
    (genCls mC.M ψ g rd DB Dc mc cvc).Live xs c →
  ∀ t, t ∈ˢ DB.idx ψ (xs.take g.nP) ((genCls mC.M ψ g rd DB Dc mc cvc).m c) →
  ∀ j fs, DB.HFits ψ (xs.take g.nP) Y t ((genCls mC.M ψ g rd DB Dc mc cvc).m c) j fs →
  ∀ (l : Nat) (r : Nat × Nat × Nat) (q : GenIh V), (genCtorAt g rd c j).recs[l]? = some r →
    (genIhd mC.M ψ g rd xs c j fs)[l]? = some q →
    (q.t < K → (g.cls.getD (genClsOf rd q.t) default).member.isSome = true) →
    (∀ bs, FitsS q.tele bs →
      FitsS (DB.ids ((genCls mC.M ψ g rd DB Dc mc cvc).m q.t) ψ (xs.take g.nP)) (q.is bs)) ∧
    teleNth (DB.fields ψ ((genCls mC.M ψ g rd DB Dc mc cvc).m c) j (xs.take g.nP)
      (DB.holes ψ (xs.take g.nP) Y)) r.1 (fs.take r.1) =
      piTele q.tele (fun bs => appList ((DB.holes ψ (xs.take g.nP) Y).getD
        ((genCls mC.M ψ g rd DB Dc mc cvc).m q.t) empty) (q.is bs))
        q.tele_def (ConLeche.SetTheory.Tower.DefListFun.of_defList fun _ _ _ _ hL => by fo_def)

private theorem piTele_heq {V : Type w} [SetTheory V] {n m : Nat} (hn : n = m)
    {T : TeleS V n} {T' : TeleS V m} {B B' : List V → V}
    {hT : ConLeche.SetTheory.Tower.HasTele T} {hT' : ConLeche.SetTheory.Tower.HasTele T'}
    {hB : ConLeche.SetTheory.Tower.HasListFun n B} {hB' : ConLeche.SetTheory.Tower.HasListFun m B'}
    (hTeq : HEq T T') (hBeq : ∀ bs, FitsS T' bs → B bs = B' bs) :
    piTele T B hT hB = piTele T' B' hT' hB' := by
  subst hn
  obtain rfl := eq_of_heq hTeq
  exact piTele_congr T fun bs hbs => hBeq bs hbs

/-- **The walked-field row at the own-group calls** (`GenWalkDomMem`) at the situation of
`GenOpen`, from the model-free field reading `GenWalkSyn` (see the module docstring). -/
theorem genWalkDomMemS_of {env env₁ : Env} {p p₁ : BlockShape} {isRec : Bool}
    {sortsss : List (List (List Level))} {kinds : List (List (List NestFieldKind))}
    {nfs : List (List Expr)} {pos : NestState} {isorts : List (List Level)}
    {nb : Bool} {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
    (m : EnvModel V env) (hoff : OffBase env m.M) (hcov : LfpCover m [])
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    (hClps : ∀ c ∈ p.allCtors, c.1.levelParams = p.lps)
    (hresM : ∀ ms ∈ p.members, ConLeche.reservedBasisNames.contains ms.cvT.name = false)
    (hnd : p.memberNames.Nodup)
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss)
    (hPos : ConLeche.PositivityRun (pureOps .verified) env₁ env₁.find? p₁ kinds nfs pos)
    (mC : EnvModel V (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁))
    (hagC : AgreeOn env m.M mC.M)
    (R : GenRecRun .verified (mkFEnv env₁) env₁
      (mkFEnv (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) p₁ nb pos block out)
    (hsyn : GenWalkSyn R env₁ p₁ kinds)
    (Dc : Nat → LfpDatum V) (mc : Nat → Nat) (cvc : Nat → ConstantVal) :
    GenWalkDomMem mC R.g R.rd out.length (BlockData.ofRun m.M p₁ isorts).toLfp Dc mc cvc := by
  intro ψ xs hxs Y hY c hc hcm hl t₀ _ j fs hf l r q hr hq hqm
  -- the class, a member's
  obtain ⟨hDc, hψc, hmc, hpc⟩ := genClsS_member (M := mC.M) (ψ := ψ)
    (DB := (BlockData.ofRun m.M p₁ isorts).toLfp) (Dc := Dc) (mc := mc) (cvc := cvc) hcm
  obtain ⟨tc, htc⟩ : ∃ tc, (genCi R.g R.rd c).member = some tc :=
    Option.isSome_iff_exists.mp hcm
  have hmc' : (genCls mC.M ψ R.g R.rd (BlockData.ofRun m.M p₁ isorts).toLfp Dc mc cvc).m c = tc := by
    rw [hmc]; simp only [genCi] at htc; rw [htc]; rfl
  have hps : FitsS ((BlockData.ofRun m.M p₁ isorts).params ψ) (xs.take R.g.nP) := by
    have := hl.2; rw [hDc, hψc, hpc] at this; exact this
  rw [hmc'] at hf ⊢
  -- the models
  obtain ⟨hm, -, -, hnm₁, -, -⟩ := blockInds_keeps hInd
  have hnd₁ : p₁.memberNames.Nodup := by rw [hnm₁]; exact hnd
  obtain ⟨m₁, hag₁, -, hoff₁, hcov₁, -⟩ := blockFormers_dummy m hoff hcov hInd hAt hresM hnd
  have hrun := rootRunS_of m₁.wf hInd hAt hlps hClps hCtors hPos
  let K : ∀ ψ : Name → Nat, ContAccKit m₁.M ψ (p₁.resSort.eval ψ) (rootCtx p₁ env₁) env₁ :=
    fun ψ => ContAccKit.nested m₁ ψ (p₁.resSort.eval ψ) (rootCtx p₁ env₁)
      (frameStepS_of (frameReadS_of m₁ hoff₁ ψ _ _))
  have hK : ∀ (ψ : Name → Nat) (c : Nat), c < p₁.k → ∀ j, j < (blkMem p₁ c).ctors.length →
      (∃ k ∈ (kinds.getD c []).getD j [], k.flat = false) → (K ψ).ok :=
    fun ψ _ _ _ _ _ =>
      by rw [ContAccKit.nested_ok]; exact ⟨rootCtx_contCover hcov₁, rfl⟩
  have hout := rootOutS_of_run m₁ hoff₁ hrun K hK
  have hO1 := agreeOff_of_run hInd hAt hnd₁ m.wf m₁.wf m₁.laws.basis_pinned.natKinds hag₁
  have hO2 := agreeOff_of_run hInd hAt hnd₁ m.wf m₁.wf m₁.laws.basis_pinned.natKinds hagC
  have hM : AgreeOff env₁ (rootCtx p₁ env₁).names m₁.M mC.M := hO1.symm.trans hO2
  -- the generator's `ih`
  have hrm : r ∈ (genCtorAt R.g R.rd c j).recs := List.mem_of_getElem? hr
  unfold genIhd at hq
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
    hsyn c hc tc htc j l r hr hqm ts nds cur htele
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
  have hσ : ∀ v, v < (BlockData.ofRun m.M p₁ isorts).nP + (BlockData.ofRun m.M p₁ isorts).k + r.1 →
      ¬ ((BlockData.ofRun m.M p₁ isorts).nP ≤ v ∧
        v < (BlockData.ofRun m.M p₁ isorts).nP + (BlockData.ofRun m.M p₁ isorts).k) →
      eval mC.M ψ (setFs σ₀ 0 (xs ++ fs)) ρ₀ (s v) =
        blockFrame (BlockData.ofRun m.M p₁ isorts).nP (BlockData.ofRun m.M p₁ isorts).k
          (xs.take R.g.nP) ((BlockData.ofRun m.M p₁ isorts).toLfp.holes ψ (xs.take R.g.nP) Y)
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
      simp only [show v < (BlockData.ofRun m.M p₁ isorts).nP from hvP, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left
        (by omega), List.getElem?_take_of_lt (by omega)]
    · have hv2 : p₁.nP + p₁.k ≤ v := by
        simp only [show (BlockData.ofRun m.M p₁ isorts).nP = p₁.nP from rfl,
          show (BlockData.ofRun m.M p₁ isorts).k = p₁.k from rfl] at hnh; omega
      obtain ⟨i', rfl⟩ : ∃ i', v = p₁.nP + p₁.k + i' := ⟨v - (p₁.nP + p₁.k), by omega⟩
      have hi' : i' < r.1 := by
        simp only [show (BlockData.ofRun m.M p₁ isorts).nP = p₁.nP from rfl,
          show (BlockData.ofRun m.M p₁ isorts).k = p₁.k from rfl] at hv; omega
      obtain ⟨ty, hty⟩ := hsI i' hi'
      rw [hty, eval_fvar, hsetAt _ (by simp; omega)]
      unfold blockFrame
      simp only [show ¬ p₁.nP + p₁.k + i' < (BlockData.ofRun m.M p₁ isorts).nP by
          show ¬ p₁.nP + p₁.k + i' < p₁.nP; omega,
        show ¬ p₁.nP + p₁.k + i' < (BlockData.ofRun m.M p₁ isorts).nP +
          (BlockData.ofRun m.M p₁ isorts).k by show ¬ p₁.nP + p₁.k + i' < p₁.nP + p₁.k; omega,
        ↓reduceIte]
      rw [show p₁.nP + p₁.k + i' - ((BlockData.ofRun m.M p₁ isorts).nP +
        (BlockData.ofRun m.M p₁ isorts).k) = i' from by show p₁.nP + p₁.k + i' - (p₁.nP + p₁.k) = i'; omega]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right
        (by omega), List.getElem?_take_of_lt hi', show R.g.pre.length + i' - xs.length = i' by omega]
  obtain ⟨-, htk, hdom, hfit⟩ := walkField_dom (M := mC.M) hRR (redSoundS_of m₁ hoff₁ ψ)
    (by rw [rootCtx_hiAt]; rfl) rfl hM htele (by rw [rootCtx_hiAt]; exact hfr)
    (by rw [stripPis_isSome_erasedEq _ hE]; exact hstA) hY hf.2.1 hi hin hk
    (fun h => rootCtx_nIdx p₁ env₁ h) hres
    (s := s) (σR := setFs σ₀ 0 (xs ++ fs)) (fun v hv => (hsFB v hv).1) (fun v hv => (hsFB v hv).2)
    hσ hsh hpl hfR hstW hlf hK hPw hop
  obtain ⟨tq, htq⟩ := (⟨t, hmt⟩ : ∃ t', (genCi R.g R.rd (genRecIdx R.rd r.2.1)).member = some t')
  have hmq : (genCls mC.M ψ R.g R.rd (BlockData.ofRun m.M p₁ isorts).toLfp Dc mc cvc).m
      (genRecIdx R.rd r.2.1) = t := by
    rw [(genClsS_member (M := mC.M) (ψ := ψ) (DB := (BlockData.ofRun m.M p₁ isorts).toLfp)
      (Dc := Dc) (mc := mc) (cvc := cvc) (c := genRecIdx R.rd r.2.1)
      (by simp only [genCi] at hmt; rw [hmt]; rfl)).2.2.1]
    simp only [genCi] at hmt; rw [hmt]; rfl
  dsimp only
  refine ⟨fun bs hbs => ?_, ?_⟩
  · rw [hop'] at hbs
    rw [hop', hmq]
    exact hfit bs hbs
  · refine hdom.trans ?_
    have hbi1 : ((R.g.ihParts r.2.1 r.2.2 (((targetPiDomsWith ((Option.map (fun x => x.fst)
          (openPisAtFvars (genCtorAt R.g R.rd c j).nF (genCtorAt R.g R.rd c j).tyD
            R.g.pre.length)).getD []) (genCtorAt R.g R.rd c j).tyN).getD []).getD r.1 default)
        (R.g.pre.length + (genCtorAt R.g R.rd c j).nF)).getD ([], [])).1 = xsO := by
      rw [hop']; rfl
    have hbi2 : ((R.g.ihParts r.2.1 r.2.2 (((targetPiDomsWith ((Option.map (fun x => x.fst)
          (openPisAtFvars (genCtorAt R.g R.rd c j).nF (genCtorAt R.g R.rd c j).tyD
            R.g.pre.length)).getD []) (genCtorAt R.g R.rd c j).tyN).getD []).getD r.1 default)
        (R.g.pre.length + (genCtorAt R.g R.rd c j).nF)).getD ([], [])).2 =
        leaf'.getAppArgs.drop (R.g.cls.getD r.2.1 default).nPc := by
      rw [hop']; rfl
    have hn : (xsO.map Expr.fvarTypeD).length =
        (((R.g.ihParts r.2.1 r.2.2 (((targetPiDomsWith ((Option.map (fun x => x.fst)
          (openPisAtFvars (genCtorAt R.g R.rd c j).nF (genCtorAt R.g R.rd c j).tyD
            R.g.pre.length)).getD []) (genCtorAt R.g R.rd c j).tyN).getD []).getD r.1 default)
        (R.g.pre.length + (genCtorAt R.g R.rd c j).nF)).getD ([], [])).1.map R.g.binder).length := by
      rw [hbi1]; rfl
    refine piTele_heq (V := V) hn ?_ fun bs _ => ?_
    · rw [hbi1]; rfl
    · rw [hbi2, hmq]

/-- **The walk premise of the class induction at a plain block** (`GenWalkDomBlk`) at the
situation of `GenOpen`: `genWalkDomMemS_of` at every class and call, all of them members. -/
theorem genWalkDomBlkS_of {env env₁ : Env} {p p₁ : BlockShape} {isRec : Bool}
    {sortsss : List (List (List Level))} {kinds : List (List (List NestFieldKind))}
    {nfs : List (List Expr)} {pos : NestState} {isorts : List (List Level)}
    {nb : Bool} {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
    (m : EnvModel V env) (hoff : OffBase env m.M) (hcov : LfpCover m [])
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    (hClps : ∀ c ∈ p.allCtors, c.1.levelParams = p.lps)
    (hresM : ∀ ms ∈ p.members, ConLeche.reservedBasisNames.contains ms.cvT.name = false)
    (hnd : p.memberNames.Nodup)
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss)
    (hPos : ConLeche.PositivityRun (pureOps .verified) env₁ env₁.find? p₁ kinds nfs pos)
    (mC : EnvModel V (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁))
    (hagC : AgreeOn env m.M mC.M)
    (R : GenRecRun .verified (mkFEnv env₁) env₁
      (mkFEnv (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) p₁ nb pos block out)
    (hsyn : GenWalkSyn R env₁ p₁ kinds)
    (Dc : Nat → LfpDatum V) (mc : Nat → Nat) (cvc : Nat → ConstantVal) :
    GenWalkDomBlk mC R.g R.rd out.length (BlockData.ofRun m.M p₁ isorts).toLfp Dc mc cvc := by
  intro hall ψ xs hxs Y hY _ c hc hl t₀ ht j fs hf l r q hr hq
  exact genWalkDomMemS_of (isorts := isorts) m hoff hcov hInd hAt hlps hClps hresM hnd hCtors
    hPos mC hagC R hsyn Dc mc cvc ψ xs hxs Y hY c hc (hall c hc) hl t₀ ht j fs hf l r q hr hq
    (hall q.t)

/-- **THE CLASS INDUCTION AT A PLAIN BLOCK, FROM THE RUN** (`genRun_ind`'s branch where every
class is a member, its walk premise `GenWalkDomBlk` discharged by `genWalkDomBlkS_of`), at the
situation of `GenOpen`, from the model-free field reading `GenWalkSyn`. -/
theorem genRun_ind_plain {env env₁ : Env} {p p₁ : BlockShape} {isRec : Bool}
    {sortsss : List (List (List Level))} {kinds : List (List (List NestFieldKind))}
    {nfs : List (List Expr)} {pos : NestState} {isorts : List (List Level)}
    {nb : Bool} {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
    (m : EnvModel V env) (hoff : OffBase env m.M) (hcov : LfpCover m [])
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    (hClps : ∀ c ∈ p.allCtors, c.1.levelParams = p.lps)
    (hresM : ∀ ms ∈ p.members, ConLeche.reservedBasisNames.contains ms.cvT.name = false)
    (hnd : p.memberNames.Nodup)
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss)
    (hPos : ConLeche.PositivityRun (pureOps .verified) env₁ env₁.find? p₁ kinds nfs pos)
    (mC : EnvModel V (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁))
    (hagC : AgreeOn env m.M mC.M)
    (R : GenRecRun .verified (mkFEnv env₁) env₁
      (mkFEnv (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) p₁ nb pos block out)
    {Dc : Nat → LfpDatum V} {mc : Nat → Nat} {cvc : Nat → ConstantVal}
    (hC : ∀ ψ, (genCls mC.M ψ R.g R.rd (BlockData.ofRun m.M p₁ isorts).toLfp Dc mc
      cvc).Ok mC.M out.length)
    {hCdef : ∀ ψ, (genCls mC.M ψ R.g R.rd (BlockData.ofRun m.M p₁ isorts).toLfp Dc mc
      cvc).Def R.g.pre.length out.length}
    (hg : ConLeche.ClassGenScoped R.g)
    (L : GenBlockLink mC R.g R.rd out.length (BlockData.ofRun m.M p₁ isorts).toLfp)
    (O : GenOutLink mC R.g R.rd out.length (BlockData.ofRun m.M p₁ isorts).toLfp Dc mc cvc)
    (hM : GenMemCtors (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) R.g R.rd out.length
      (BlockData.ofRun m.M p₁ isorts).toLfp)
    (hmaj : GenMajNames R.g)
    (hall : ∀ c, c < out.length → (R.g.cls.getD (genClsOf R.rd c) default).member.isSome = true)
    (hsyn : GenWalkSyn R env₁ p₁ kinds) :
    GenClassInd mC.M R.g R.rd out.length (genRunTys out) (BlockData.ofRun m.M p₁ isorts).toLfp
      Dc mc cvc hC hCdef := by
  have hnd' := genCtorNamesS_of R hmaj
  have hW := genWalkDomBlkS_of (isorts := isorts) m hoff hcov hInd hAt hlps hClps hresM hnd
    hCtors hPos mC hagC R hsyn Dc mc cvc
  intro ψ xs hxs
  exact genClsS_classInd_walk (hC ψ) hall
    (fun c hc j hj => genRuleRunS_of_run R hnd' hc (genRun_nCtS R mC hM O ψ c hc j hj)
      (genRun_idxLen R mC.wf hg hnd' c hc j (genRun_nCtS R mC hM O ψ c hc j hj)))
    (fun c hc j hj => genRun_nF_member R mC L hM O ψ hc (hall c hc) hj)
    hxs.length_eq (hW hall ψ xs hxs)
/-! ## The field reading, discharged -/

section Syn

open ConLeche (NestCtx NestCtorNf ClassMajorRun ClassCtorRun ClassCtor)

theorem fvarsBelow_mkAppN_of {d : Nat} :
    ∀ (as : List Expr) (f : Expr), f.fvarsBelow d → (∀ a ∈ as, a.fvarsBelow d) →
      (Expr.mkAppN f as).fvarsBelow d
  | [], _, hf, _ => hf
  | a :: as, f, hf, ha => fvarsBelow_mkAppN_of as (.app f a)
      ⟨hf, ha a List.mem_cons_self⟩ fun x hx => ha x (List.mem_cons_of_mem _ hx)

theorem bounded_mkAppN_of :
    ∀ (as : List Expr) (f : Expr), f.looseBVarsBounded 0 = true →
      (∀ a ∈ as, a.looseBVarsBounded 0 = true) → (Expr.mkAppN f as).looseBVarsBounded 0 = true
  | [], _, hf, _ => hf
  | a :: as, f, hf, ha => bounded_mkAppN_of as (.app f a)
      (by simp [Expr.looseBVarsBounded, hf, ha a List.mem_cons_self])
      fun x hx => ha x (List.mem_cons_of_mem _ hx)

theorem ClassCtor.recs_kind {x : ClassCtor} {q : Nat × Nat × Nat} (hq : q ∈ x.recs) :
    q.1 < x.nF ∧ x.kinds.getD q.1 .ordinary = .recursive q.2.1 q.2.2 := by
  unfold ClassCtor.recs at hq
  obtain ⟨i, hi, hq⟩ := List.mem_filterMap.mp hq
  revert hq
  cases hk : x.kinds.getD i .ordinary with
  | ordinary => intro hq; exact nomatch hq
  | recursive t tele =>
    intro hq
    simp only [Option.some.injEq] at hq
    subst hq
    exact ⟨List.mem_range.mp hi, hk⟩

/-- **The model-free field reading at the block install's situation** (`GenWalkSyn`, see the
module docstring), from the run `R` and the syntactic facts of the formers' and the
constructors' stages: `hSF` (the formers' environment's stored facts, for the walk's whnf
keeping resolution), `hrun` (the positivity stage's run, its formers and constructors closed),
the formers' and the constructors' stored types resolving there (`hTres`, `hCres`), the
generator's scoping `hg` (`blockGenScoped`), the table scoped (`hTbl`, `genRun_tbl_scoped`) and
the members' names distinct. -/
theorem genWalkSynS_of {env₁ envC : Env} {p : BlockShape} {nb : Bool} {pos : NestState}
    {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
    {kinds : List (List (List NestFieldKind))} {nfs : List (List Expr)}
    (hSF : ConLeche.Verify.StoredFacts env₁) (hrun : RootRun env₁ p kinds nfs pos)
    (hTres : ∀ ms ∈ p.members, ms.cvT.type.constsResolve env₁ = true)
    (hCres : ∀ c, c < p.k → ∀ j, j < (blkMem p c).ctors.length →
      (blkCtor p c j).1.type.constsResolve env₁ = true)
    (hndN : p.memberNames.Nodup)
    (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p nb pos block out)
    (hg : ConLeche.ClassGenScoped R.g)
    (hTbl : ∀ e ∈ R.st.ctorNfs.toList, ConLeche.ScB p.nP e.ty) :
    GenWalkSyn R env₁ p kinds := by
  intro c hc tc htc j l r hr hmemT ts nds cur htele
  have hwf := hrun.wf
  -- the walk's whnf keeps bvar-closedness, scoping and resolution
  have hx : ConLeche.Verify.EnvExt env₁ env₁ := .refl hSF
  have hwb : ∀ d e w, (pureOps .verified).whnf env₁ d e = .ok w →
      e.looseBVarsBounded 0 = true → w.looseBVarsBounded 0 = true :=
    fun d e w hw he => ConLeche.whnf_looseBVars hwf hw he
  have hws : ∀ d e w, (pureOps .verified).whnf env₁ d e = .ok w → Expr.WScoped d e →
      Expr.WScoped d w := fun d e w hw he => ConLeche.whnf_WScoped hwf hw he
  have hwr : ∀ d e w, (pureOps .verified).whnf env₁ d e = .ok w →
      e.constsResolve env₁ = true → w.constsResolve env₁ = true :=
    fun d e w hw he => ((ConLeche.Verify.knot_ext .verified hx false).whnf d he).2 w hw
  -- the recursor's class and constructor
  obtain ⟨-, cls₀, cvG₀, rhss₀, M₀', nfs₀, -, hcl₀, -, -, hMs₀, ho₀, -, -, -⟩ := genOut_cls R hc
  obtain ⟨hlenC, hallC⟩ := ConLeche.classesCtors_run R.hctors
  obtain ⟨xs₀, hxs₀, hco₀⟩ := hallC cls₀ _ hMs₀
  obtain ⟨hxl₀, -⟩ := ConLeche.classCtorsOf_run hco₀
  have hgc₀ : genCtorAt R.g R.rd c j = xs₀.getD j default := by
    simp only [genCtorAt, genClsOf, GenRecRun.g, ConLeche.genRecGen, List.getD_eq_getElem?_getD,
      hcl₀, Option.getD_some, hxs₀]
  have hrm : r ∈ (genCtorAt R.g R.rd c j).recs := List.mem_of_getElem? hr
  have hj : j < ((out.getD c default).2.1).ctors.length := by
    have hMeq : (out.getD c default).2.1 = { M₀' with nfs := nfs₀ } := by
      simp [List.getD_eq_getElem?_getD, ho₀]
    rw [hMeq]
    refine Nat.lt_of_not_le fun hge => ?_
    rw [hgc₀, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hxl₀]; exact hge)] at hrm
    exact nomatch hrm
  obtain ⟨cls, M₀, nfs', ctor, x, gen, hcl, -, -, hMs, hMeq, ⟨CM⟩, hnfs, hctor, hxj, hgx, ⟨Rc⟩,
    hgen⟩ := genCtor_at R (by simpa [ConLeche.tgtRs] using hc) hj
  rw [hgx] at hr hrm
  have hci : genCi R.g R.rd c = { M₀ with nfs := nfs' } := by
    simp only [genCi, genClsOf, GenRecRun.g, ConLeche.genRecGen, List.getD_eq_getElem?_getD, hcl,
      Option.getD_some, hMs]
  rw [hci] at htc
  obtain ⟨hfiM, hcsM, hlvM, hdsM, -, hpfM, -⟩ := CM.member_of (m := tc) htc
  obtain ⟨htck, hcsE⟩ := memberCtors_getElem? hcsM
  have hjM : j < (blkMem p tc).ctors.length := by
    rw [← hcsE]; exact (List.getElem?_eq_some_iff.mp hctor).1
  have hctorE : ctor = blkCtor p tc j := by
    rw [hcsE, blkCtor_getElem? hjM] at hctor; exact (Option.some.inj hctor).symm
  subst hctorE
  -- the recursive field `i` and its callee class
  obtain ⟨hiF, hkx⟩ := ClassCtor.recs_kind hrm
  have hnF : x.nF = (blkCtor p tc j).2 := congrArg ClassCtor.nF Rc.hx
  obtain ⟨-, fvs, res, ws, ihs, -, -, hop, hws', -, -, hihs⟩ := classGenRule_spec hgen
  obtain ⟨xsI, idxI, rname, -, -, hpart, hrname, -⟩ := hihs l r hr
  have hlG : R.cvGs.length ≤ R.rd.recCls.length :=
    Nat.le_of_eq (by rw [genRun_recCls_length R, (genRun_lengths R).2])
  have hlo : R.cvGs.length = out.length := by
    rw [(genRun_lengths R).2, (genRun_lengths R).1]
  obtain ⟨hrcT, hltT⟩ := genRecIdx_spec hrname hlG
  rw [hlo] at hltT
  obtain ⟨-, clsT, -, -, M₀t, nfst, -, hclT, -, -, hMsT, -, -, ⟨CMt⟩, -⟩ := genOut_cls R hltT
  rw [hrcT] at hclT; obtain rfl := Option.some.inj hclT
  have hciT : genCi R.g R.rd (genRecIdx R.rd r.2.1) = { M₀t with nfs := nfst } := by
    simp only [genCi, genClsOf, GenRecRun.g, ConLeche.genRecGen, List.getD_eq_getElem?_getD,
      hrcT, Option.getD_some, hMsT]
  have hmemT := hmemT hltT
  rw [hciT] at hmemT
  obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.mp hmemT
  obtain ⟨hfiT, -, -, hdsT, hnPcT, -, -⟩ := CMt.member_of (m := t') ht'
  have hMsT' : R.Ms.getD r.2.1 default = { M₀t with nfs := nfst } := by
    rw [List.getD_eq_getElem?_getD, hMsT, Option.getD_some]
  -- the run's context is the root walk's
  obtain ⟨hctxR, hholesR, hparR, hroR⟩ := genRun_rootCtx R
  obtain ⟨restR, hopR0⟩ := hroR
  have hlenP : (rootFvs p).length = p.nP := by
    simp only [rootOpen] at hopR0; exact ConLeche.Verify.openPisAtFvars_length _ hopR0
  -- the root walk's facts
  obtain ⟨hro, hho, hallP, hRR⟩ := checkBlockPositivity_derivS hwf hrun.run hrun.formerFvar
    hrun.ctorFvar hrun.ctorLps
  obtain ⟨-, hcr, -⟩ := hallP tc htck j hjM
  have hhi := rootCtx_hiAt p env₁
  obtain ⟨hcrW, hcrB, -⟩ := rootCrest_frame hrun.formerFvar hrun.formerBVar hro hho htck
    (hrun.ctorFvar tc htck j hjM) (hrun.ctorBVar tc htck j hjM) hcr
  have hcrR := rootCrest_res R.hk hTres (hCres tc htck j hjM) hro hho hcr
  obtain ⟨hcurB, hndl, hksl, hallF⟩ := posD_teleOut hwb hws hwr htele (Nat.le_refl _) hcrB
    (by simpa using hcrW) hcrR
  have hi : r.1 < (blkCtor p tc j).2 := by rw [← hnF]; exact hiF
  obtain ⟨k, nd, hk, hnd, hFO⟩ := hallF r.1 hi
  have hndsB : ∀ y ∈ nds, y.looseBVarsBounded 0 = true := by
    intro y hy
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hy
    obtain ⟨_k, nd', -, hnd', hF'⟩ := hallF q (by rw [← hndl]; exact hq)
    rw [List.getElem?_eq_getElem hq] at hnd'
    obtain rfl := Option.some.inj hnd'
    exact hF'.1
  obtain ⟨hndB, hndW, hndR, hord, hnest, hrec, hprog⟩ := hFO
  simp only [Nat.add_zero] at hndW hnest hrec
  -- the root entry, in the run's table
  have hroot : ConLeche.NestRootOk (rootCtx p env₁) :=
    ConLeche.nestRootOk_of_open (ctx := rootCtx p env₁) (T := (blkMem p 0).cvT.type) hopR0
  have hent := hRR tc _ (memberCtors_blk htck) (blkCtor p tc j)
    (List.mem_of_getElem? (blkCtor_getElem? hjM)) _ _ nds cur ts
    (by rw [ConLeche.rootCrest_eq _ _ (hrun.ctorLps tc htck j hjM)]; exact hcr) htele
  unfold ConLeche.nestCtorNf at hent
  rw [ConLeche.params_readback hroot []] at hent
  have he := genRun_pos_sub hwf hrun.run R hrun.formerFvar
    (fun c' cs hc' j' ctor hj' => by
      obtain ⟨hck, rfl⟩ := memberCtors_getElem? hc'
      have hjl := (List.getElem?_eq_some_iff.mp hj').1
      rw [blkCtor_getElem? hjl] at hj'
      obtain rfl := Option.some.inj hj'
      exact hrun.ctorFvar c' hck j' hjl)
    (fun c' cs hc' ctor hct => by
      obtain ⟨hck, rfl⟩ := memberCtors_getElem? hc'
      obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hct
      have := hrun.ctorLps c' hck j' hj'
      simpa [blkCtor, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj'] using this)
    _ hent
  -- the class matches the root entry
  have hdsE : M₀.ds = rootFvs p := by
    rw [hdsM, hparR, List.take_of_length_le (Nat.le_of_eq hlenP)]
  have hpfE : M₀.pfvs = rootFvs p := by rw [hpfM, hparR]
  have hCM : ConLeche.targetClassMatch (pureOps .verified) envC p (p.formers.map (·.type))
      M₀.pfvs M₀.lvls M₀.ds ((rootCtx p env₁).lps.map .param) (rootCtx p env₁).params
      = .ok true := by
    have e1 : (rootCtx p env₁).lps = p.lps := rfl
    have e2 : (rootCtx p env₁).params = rootFvs p := rfl
    rw [e1, e2, ← hlvM, ← hdsE]
    refine ConLeche.targetClassMatch_self (fun a ha => ?_) (erasedEqs_refl' _)
    rw [hdsE] at ha
    obtain ⟨q, hq⟩ := List.getElem?_of_mem ha
    obtain ⟨ty', rfl⟩ := ConLeche.openPisAtFvars_index _ _ _ hopR0 q _ hq
    have hql : q < (rootFvs p).length := (List.getElem?_eq_some_iff.mp hq).1
    refine ⟨by rw [ConLeche.Expr.bvarB_eq]; rfl, ?_⟩
    rw [ConLeche.Expr.fvarB_eq, hpfE]
    simp only [ConLeche.Expr.fvarRange]
    omega
  -- K.53′ at the root entry
  have hK53 := genK53_entry R hg hTbl Rc hMs hnfs hctor hxj hkx hop he rfl hCM
  obtain ⟨ws', teleR, leafR, I, us, us', Pw, fR, hws'', hst, hlf, hI, hfR, hKer, -, hCMt, -⟩ :=
    hK53
  rw [hws'] at hws''; obtain rfl := Option.some.inj hws''
  rw [hMsT'] at hI hKer hCMt
  -- the root entry's field is the walked field moved
  have hfvsF : ∀ y ∈ fvs, ∃ q ty, y = .fvar q ty := by
    intro y hy
    obtain ⟨q, hq⟩ := List.getElem?_of_mem hy
    obtain ⟨ty, rfl⟩ := ConLeche.openPisAtFvars_index _ _ _ hop q y hq
    exact ⟨_, ty, rfl⟩
  have hfl : fvs.length = x.nF := ConLeche.Verify.openPisAtFvars_length _ hop
  have himg : ∀ v y, ConLeche.nestHoleImg (rootCtx p env₁) [] v = some y →
      y.looseBVarsBounded 0 = true := by
    intro v y hy
    simp only [ConLeche.nestHoleImg] at hy
    split at hy
    · obtain rfl := Option.some.inj hy
      refine bounded_mkAppN_of _ _ rfl fun a ha => ?_
      obtain ⟨q, ty, rfl, -⟩ := hroot.2 a ha
      rfl
    · exact nomatch hy
  obtain ⟨doms, hdoms, hfR'⟩ : ∃ doms, targetPiDomsWith fvs
      ((closeTelescope nds ((rootCtx p env₁).hiAt 0) cur).replaceFVars
        (ConLeche.nestHoleImg (rootCtx p env₁) [])) = some doms ∧ doms[r.1]? = some fR := by
    cases hd : targetPiDomsWith fvs ((closeTelescope nds ((rootCtx p env₁).hiAt 0) cur).replaceFVars
        (ConLeche.nestHoleImg (rootCtx p env₁) [])) with
    | none => simp only [hd, Option.getD_none] at hfR; exact nomatch hfR
    | some doms => simp only [hd, Option.getD_some] at hfR; exact ⟨doms, rfl, hfR⟩
  obtain ⟨nd', hnd', hfRe⟩ := ConLeche.targetPiDomsWith_close nds _ cur _ fvs doms
    (fun v hv => ConLeche.nestHoleImg_ge (prog := []) hv) himg
    (fun y hy => by obtain ⟨q, ty, rfl⟩ := hfvsF y hy; rfl) hndsB hcurB
    (by omega) hdoms r.1 fR hfR'
  rw [hnd] at hnd'; obtain rfl := Option.some.inj hnd'
  have hndF : nd.fvarsBelow ((rootCtx p env₁).hiAt 0 + r.1) := hndW.fvarsBelow
  have hEq := dom_erasedEq_callSubst (ctx := rootCtx p env₁) (prog := [])
    (B := R.g.pre.length + x.nF) (fvsF := fvs) (show r.1 ≤ fvs.length by omega) hndF
  rw [← hfRe] at hEq
  simp only [List.length_nil] at hEq
  -- the substitution
  generalize hsdef : ConLeche.Model.callSubst (rootCtx p env₁) [] fvs = s at hEq
  have hpl : R.g.pre.length = p.nP + R.rd.slots.length :=
    (ConLeche.ClassGen.prefixBinders_scoped hg hg.pre).1
  have hfvI : ∀ q, q < fvs.length → ∃ ty, fvs[q]? = some (.fvar (R.g.pre.length + q) ty) := by
    intro q hq
    obtain ⟨ty, hty⟩ := ConLeche.openPisAtFvars_index _ _ _ hop q _
      (List.getElem?_eq_getElem hq)
    exact ⟨ty, by rw [List.getElem?_eq_getElem hq, hty]⟩
  have hsv : ∀ v, v < (rootCtx p env₁).hiAt 0 + r.1 →
      (v < p.nP ∧ s v = .fvar v (.sort .zero)) ∨
      (p.nP ≤ v ∧ v < (rootCtx p env₁).hiAt 0 ∧ s v = Expr.mkAppN
        (.const (p.memberNames.getD (v - p.nP) .anonymous) (p.lps.map .param)) (rootFvs p)) ∨
      ((rootCtx p env₁).hiAt 0 ≤ v ∧ ∃ ty,
        s v = .fvar (R.g.pre.length + (v - (rootCtx p env₁).hiAt 0)) ty) := by
    intro v hv
    rw [← hsdef]
    unfold ConLeche.Model.callSubst
    by_cases h1 : v < (rootCtx p env₁).nP
    · exact Or.inl ⟨h1, by rw [ite_eq_left h1]⟩
    · rw [ite_eq_right h1]
      by_cases h2 : v < (rootCtx p env₁).hiAt ([] : List ConLeche.NestHole).length
      · refine Or.inr (Or.inl ⟨by simp only [rootCtx_nP] at h1; omega, by simpa using h2, ?_⟩)
        rw [ite_eq_left h2]
        simp only [ConLeche.nestHoleImg]
        rw [ite_eq_left ⟨by omega, by simpa using h2⟩, Option.getD_some]
        rfl
      · refine Or.inr (Or.inr ⟨by simpa using h2, ?_⟩)
        rw [ite_eq_right h2]
        simp only [List.length_nil] at h2 ⊢
        obtain ⟨ty, hty⟩ := hfvI (v - (rootCtx p env₁).hiAt 0) (by omega)
        exact ⟨ty, by rw [hty, Option.getD_some]⟩
  have hparF : ∀ a ∈ rootFvs p, ∃ q ty, a = .fvar q ty ∧ q < p.nP := fun a ha => hroot.2 a ha
  have hsF : ∀ v, v < (rootCtx p env₁).hiAt 0 + r.1 →
      (s v).fvarsBelow (R.g.pre.length + x.nF) ∧ (s v).looseBVarsBounded 0 = true := by
    intro v hv
    rcases hsv v hv with ⟨h1, h2⟩ | ⟨-, -, h2⟩ | ⟨h1, ty, h2⟩ <;> rw [h2]
    · exact ⟨show v < _ by omega, rfl⟩
    · refine ⟨fvarsBelow_mkAppN_of _ _ trivial fun a ha => ?_,
        bounded_mkAppN_of _ _ rfl fun a ha => ?_⟩
      · obtain ⟨q, ty, rfl, hq⟩ := hparF a ha
        show q < _; omega
      · obtain ⟨q, ty, rfl, -⟩ := hparF a ha; rfl
    · exact ⟨show _ < _ by omega, rfl⟩
  have hhole : ∀ t, t < p.k → s (p.nP + t) = Expr.mkAppN
      (.const (p.memberNames.getD t .anonymous) (p.lps.map .param)) (rootFvs p) := by
    intro t ht
    rcases hsv (p.nP + t) (by rw [hhi]; omega) with ⟨h1, -⟩ | ⟨-, -, h2⟩ | ⟨h1, -⟩
    · omega
    · rw [h2, Nat.add_sub_cancel_left]
    · rw [hhi] at h1; omega
  -- the member names
  have hIm : p.memberNames.contains I = true := by
    rw [hI]
    obtain ⟨hlt, hget, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hfiT
    simp only [beq_iff_eq] at hget
    rw [← hget]
    exact List.contains_iff_mem.mpr (List.getElem_mem hlt)
  have hopW : ∃ xsO leaf', ConLeche.openPisAtFvars r.2.2 (ws.getD r.1 default)
      (R.g.pre.length + x.nF) = some (xsO, leaf') := by
    unfold ConLeche.ClassGen.ihParts at hpart
    obtain ⟨⟨xsO, leaf'⟩, h1, -⟩ := Option.bind_eq_some_iff.mp hpart
    exact ⟨xsO, leaf', h1⟩
  obtain ⟨xsO, leaf', hopW⟩ := hopW
  have hsF' : ∀ v, v < (rootCtx p env₁).hiAt 0 + r.1 → (s v).fvarsBelow (R.g.pre.length + x.nF) :=
    fun v hv => (hsF v hv).1
  have hsB' : ∀ v, v < (rootCtx p env₁).hiAt 0 + r.1 → (s v).looseBVarsBounded 0 = true :=
    fun v hv => (hsF v hv).2
  -- the kind
  cases k with
  | ordinary =>
    exfalso
    have hord' := hord rfl
    simp only [rootCtx_names, rootCtx_nP] at hord'
    have h0 := nestOcc_substFvars_zero (lo := p.nP) (hi := (rootCtx p env₁).hiAt 0)
      (D := R.g.pre.length + x.nF) (s := s) (names := p.memberNames) (fun v hv hnh => by
        rcases hsv v hv with ⟨-, h2⟩ | ⟨h1, h1', -⟩ | ⟨-, ty, h2⟩
        · rw [h2]; simp [Expr.nestOcc]
        · exact absurd ⟨h1, h1'⟩ hnh
        · rw [h2]; simp [Expr.nestOcc]) nd hndF hord'
    have h1 := erasedEq_nestOcc (names := p.memberNames) (lo := 0) (hi := 0) _ _ hEq
    have h2 := erasedEq_nestOcc (names := p.memberNames) (lo := 0) (hi := 0) _ _
      (Expr.eraseFVarTys_eq_iff.mp hKer)
    rw [h0, h2, nestOcc_mkPisOf_of _ _ (nestOcc_mkAppN_of _ _ (by simpa [Expr.nestOcc] using hIm))]
      at h1
    exact Bool.noConfusion h1
  | inProgress => exact absurd rfl (hprog rfl)
  | nested b =>
    exfalso
    obtain ⟨bs, w, n, us₀, rfl, hfn, hnm, hbsB, hwB⟩ := hnest b rfl
    have hσw : Expr.substFvars ((rootCtx p env₁).hiAt 0 + r.1) (R.g.pre.length + x.nF) s w =
        Expr.mkAppN (.const n us₀) (w.getAppArgs.map
          (Expr.substFvars ((rootCtx p env₁).hiAt 0 + r.1) (R.g.pre.length + x.nF) s)) := by
      conv => lhs; rw [← Expr.mkAppN_getApp w]
      rw [substFvars_mkAppN', hfn]; rfl
    have hIn := k53_head hsF' hsB' hbsB hwB hσw hEq hst hKer hopW
    rw [hIn] at hIm
    exact Bool.noConfusion (hIm.symm.trans hnm)
  | recursive t | reflexive t =>
    obtain ⟨bs, w, ty, rfl, hfn, hlt, hbsB, hwB⟩ := hrec t (by simp)
    have htk : t < p.k := by rw [hhi] at hlt; simp only [rootCtx_nP] at hlt; omega
    have hσw : Expr.substFvars ((rootCtx p env₁).hiAt 0 + r.1) (R.g.pre.length + x.nF) s w =
        Expr.mkAppN (.const (p.memberNames.getD t .anonymous) (p.lps.map .param))
          (rootFvs p ++ w.getAppArgs.map
            (Expr.substFvars ((rootCtx p env₁).hiAt 0 + r.1) (R.g.pre.length + x.nF) s)) := by
      conv => lhs; rw [← Expr.mkAppN_getApp w]
      rw [substFvars_mkAppN', hfn,
        Expr.substFvars_fvar_lt (by simp only [rootCtx_nP] at hlt ⊢; omega),
        rootCtx_nP, hhole t htk, mkAppN_mkAppN']
    have hIN := k53_head hsF' hsB' hbsB hwB hσw hEq hst hKer hopW
    -- the callee class's member is the hole's
    have htt : t' = t := by
      obtain ⟨hlt', hget, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hfiT
      simp only [beq_iff_eq] at hget
      have htl : t < p.memberNames.length := by
        simp only [BlockShape.memberNames, List.length_map]; exact htk
      rw [hI, ← hget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htl,
        Option.getD_some] at hIN
      exact hndN.getElem_inj.mp hIN
    subst htt
    have hgd : nds.getD r.1 default = closeTelescope bs ((rootCtx p env₁).hiAt 0 + r.1) w := by
      rw [List.getD_eq_getElem?_getD, hnd, Option.getD_some]
    have hgW : genW R.g (genCtorAt R.g R.rd c j) r.1 = ws.getD r.1 default := by
      simp only [genW, genFvs, hgx, hop, hws', Option.map_some, Option.getD_some]
    rw [hhi] at hsF hsv hEq
    refine ⟨t', s, p.memberNames.getD t' .anonymous, p.lps.map .param, rootFvs p, fR, leafR,
      teleR, I, us, us', Pw, xsO, leaf', htck, hi, by rw [hndl]; exact hi, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hk]; simp
    · rw [hciT]; exact ht'
    · rw [hgd]; exact RNF.of_constsResolve hndR
    · intro v hv; rw [hgx]; exact hsF v hv
    · intro v hv
      rcases hsv v (by omega) with ⟨-, h2⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
      · exact ⟨_, h2⟩
      · omega
      · omega
    · intro i' hi'
      rcases hsv (p.nP + p.k + i') (by omega) with ⟨h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, ty, h2⟩
      · omega
      · omega
      · exact ⟨ty, by rw [h2, Nat.add_sub_cancel_left]⟩
    · exact hhole t' htk
    · show (rootFvs p).length = (R.Ms.getD r.2.1 default).nPc
      rw [hMsT', hlenP]; exact hnPcT.symm
    · rw [hgd, hgx, hhi]; exact hEq
    · rw [hgW]; exact hst
    · exact hlf
    · have hcT : R.g.cls.getD r.2.1 default = { M₀t with nfs := nfst } := hMsT'
      rw [hcT]; exact hKer
    · show Pw.length = (R.Ms.getD r.2.1 default).nPc
      rw [hMsT', ← targetClassMatch_length hCMt]
      show M₀t.ds.length = M₀t.nPc
      rw [hdsT, hnPcT, hparR, List.length_take, hlenP, Nat.min_self]
    · rw [hgW, hgx]; exact hopW
/-- **The field reading at the block install's situation** (`genWalkSynS_of` at the premises of
`GenOpen`): the formers' dummy model's stored facts, the stages' runs, the scoping of the
generator and of the table. -/
theorem genWalkSynS_run {V : Type w} [SetTheory V] {env env₁ : Env} {p p₁ : BlockShape}
    {isRec : Bool} {sortsss : List (List (List Level))} {kinds : List (List (List NestFieldKind))}
    {nfs : List (List Expr)} {pos : NestState} {nb : Bool} {block : List ConstantInfo}
    {out : List (ConstantVal × TargetMajor × List Expr)}
    (m : EnvModel V env) (hoff : OffBase env m.M) (hcov : LfpCover m []) (hN : NatFacts env)
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    (hClps : ∀ c ∈ p.allCtors, c.1.levelParams = p.lps)
    (hresM : ∀ ms ∈ p.members, ConLeche.reservedBasisNames.contains ms.cvT.name = false)
    (hnd : p.memberNames.Nodup)
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss)
    (hPos : ConLeche.PositivityRun (pureOps .verified) env₁ env₁.find? p₁ kinds nfs pos)
    (mC : EnvModel V (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁))
    (R : GenRecRun .verified (mkFEnv env₁) env₁
      (mkFEnv (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) p₁ nb pos block out) :
    GenWalkSyn R env₁ p₁ kinds := by
  obtain ⟨hm, -, -, hnm₁, -, he⟩ := blockInds_keeps hInd
  have hnd₁ : p₁.memberNames.Nodup := by rw [hnm₁]; exact hnd
  obtain ⟨m₁, -, -, -, -, -⟩ := blockFormers_dummy m hoff hcov hInd hAt hresM hnd
  have hSF := m₁.storedFacts (natFacts_formers hN hInd hAt hresM)
  have hrun := rootRunS_of m₁.wf hInd hAt hlps hClps hCtors hPos
  have hmem : ∀ ms ∈ p₁.members, ∃ c, c < p₁.k ∧ blkMem p₁ c = ms := by
    intro ms hms
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hms
    exact ⟨c, hc, Option.some.inj ((blkMem_getElem? hc).symm.trans (List.getElem?_eq_getElem hc))⟩
  -- the pre-block names stay stored at the formers' environment
  have henv₁ : ∀ n, (env.find? n).isSome = true → (env₁.find? n).isSome = true := by
    intro n hn
    rw [he, ConLeche.Semantics.consBlockInds_find?_of_ne fun cv hcv hcn => ?_]
    · exact hn
    obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hcv
    have hfr := ConLeche.Semantics.checkBlockInds_fresh hInd ms.cvT (List.mem_map_of_mem hms)
    rw [(hAt ms hms).name, hcn] at hfr
    rw [hfr] at hn; exact nomatch hn
  have hTres : ∀ ms ∈ p₁.members, ms.cvT.type.constsResolve env₁ = true := by
    intro ms hms
    obtain ⟨c, hc, rfl⟩ := hmem ms hms
    exact Expr.constsResolve_of_find henv₁ (blockFormer_facts hInd hAt hlps hc).1
  have hCres : ∀ c, c < p₁.k → ∀ j, j < (blkMem p₁ c).ctors.length →
      (blkCtor p₁ c j).1.type.constsResolve env₁ = true := fun c hc j hj =>
    (ConLeche.checkConstantVal_typeWF (ctorRun_at hCtors hc hj).1).2.2.1
  have hMc : ∀ ms ∈ p₁.members, ms.cvT.type.hasFvar = false := fun ms hms => by
    obtain ⟨c, hc, rfl⟩ := hmem ms hms
    exact (blockFormer_facts hInd hAt hlps hc).2.1
  have hT : ∀ cv ∈ p₁.formers, ConLeche.ScB 0 cv.type := fun cv hcv => by
    obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hcv
    obtain ⟨c, hc, rfl⟩ := hmem ms hms
    exact ConLeche.ScB.of_closed (blockFormer_facts hInd hAt hlps hc).2.1
      (blockFormer_facts hInd hAt hlps hc).2.2.1 0
  have hct : ∀ ctorList ∈ p₁.memberCtors, ∀ c ∈ ctorList, ConLeche.ScB 0 c.1.type :=
    fun ctorList hL ct hct => by
      obtain ⟨c, j, hc, hj, rfl⟩ := memberCtors_blkCtor hL hct
      have h := ConLeche.checkConstantVal_typeWF (ctorRun_at hCtors hc hj).1
      exact ConLeche.ScB.of_closed h.1 h.2.2.2 0
  have hTbl := ConLeche.genRun_tbl_scoped R m₁.wf mC.wf hMc hT hct
    (ConLeche.checkBlockPositivity_nfScoped m₁.wf hMc hT hct hPos)
  exact genWalkSynS_of hSF hrun hTres hCres hnd₁ R
    (blockGenScoped m₁.wf mC.wf hInd hAt hlps hCtors hPos R) hTbl

/-- **THE CLASS INDUCTION AT A PLAIN BLOCK, FROM THE RUN**, its field reading discharged
(`genRun_ind_plain` at `genWalkSynS_run`). -/
theorem genRun_ind_plain_run {V : Type w} [SetTheory V] {env env₁ : Env} {p p₁ : BlockShape}
    {isRec : Bool} {sortsss : List (List (List Level))} {kinds : List (List (List NestFieldKind))}
    {nfs : List (List Expr)} {pos : NestState} {isorts : List (List Level)}
    {nb : Bool} {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
    (m : EnvModel V env) (hoff : OffBase env m.M) (hcov : LfpCover m []) (hN : NatFacts env)
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    (hClps : ∀ c ∈ p.allCtors, c.1.levelParams = p.lps)
    (hresM : ∀ ms ∈ p.members, ConLeche.reservedBasisNames.contains ms.cvT.name = false)
    (hnd : p.memberNames.Nodup)
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss)
    (hPos : ConLeche.PositivityRun (pureOps .verified) env₁ env₁.find? p₁ kinds nfs pos)
    (mC : EnvModel V (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁))
    (hagC : AgreeOn env m.M mC.M)
    (R : GenRecRun .verified (mkFEnv env₁) env₁
      (mkFEnv (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) p₁ nb pos block out)
    {Dc : Nat → LfpDatum V} {mc : Nat → Nat} {cvc : Nat → ConstantVal}
    (hC : ∀ ψ, (genCls mC.M ψ R.g R.rd (BlockData.ofRun m.M p₁ isorts).toLfp Dc mc
      cvc).Ok mC.M out.length)
    {hCdef : ∀ ψ, (genCls mC.M ψ R.g R.rd (BlockData.ofRun m.M p₁ isorts).toLfp Dc mc
      cvc).Def R.g.pre.length out.length}
    (hg : ConLeche.ClassGenScoped R.g)
    (L : GenBlockLink mC R.g R.rd out.length (BlockData.ofRun m.M p₁ isorts).toLfp)
    (O : GenOutLink mC R.g R.rd out.length (BlockData.ofRun m.M p₁ isorts).toLfp Dc mc cvc)
    (hM : GenMemCtors (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) R.g R.rd out.length
      (BlockData.ofRun m.M p₁ isorts).toLfp)
    (hmaj : GenMajNames R.g)
    (hall : ∀ c, c < out.length → (R.g.cls.getD (genClsOf R.rd c) default).member.isSome = true) :
    GenClassInd mC.M R.g R.rd out.length (genRunTys out) (BlockData.ofRun m.M p₁ isorts).toLfp
      Dc mc cvc hC hCdef :=
  genRun_ind_plain m hoff hcov hInd hAt hlps hClps hresM hnd hCtors hPos mC hagC R hC hg L O hM
    hmaj hall (genWalkSynS_run m hoff hcov hN hInd hAt hlps hClps hresM hnd hCtors hPos mC R)

end Syn

end ConLeche.Model
