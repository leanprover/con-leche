module

public import ConLeche.Model.Inductives.GenWalkDomRun
import ConLeche.Model.Inductives.BlockCtorsStage
import ConLeche.Model.Inductives.BlockOff
import ConLeche.Model.Inductives.GenRuleSyn
import ConLeche.Model.Inductives.GenRuleDec
import ConLeche.Verify.Inductives.PosDerivInv
import ConLeche.Verify.InferLeaves
import ConLeche.Verify.Cached.Erase
public import ConLeche.Model.Cover
public import ConLeche.Model.Inductives.GenSplit
public import ConLeche.Verify.Inductives.BlockInv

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
  (`ctorReads_of_run`), the walk's derivation (`rootWalk_outTele`), one field by `walkField_dom`.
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

@[expose] def MemberField {envI envC : Env} {pp : BlockShape} {nb : Bool} {pos : NestState}
    {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (env₁ : Env) (p : BlockShape) (kinds : List (List (List NestFieldKind)))
    (c tc j : Nat) (r : Nat × Nat × Nat) (nds : List Expr) : Prop :=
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
    MemberField R env₁ p kinds c tc j r nds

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
      piTele q.tele fun bs => appList ((DB.holes ψ (xs.take g.nP) Y).getD
        ((genCls mC.M ψ g rd DB Dc mc cvc).m q.t) empty) (q.is bs)

theorem eval_genFrame {M : Name → List Nat → V} {ψ : Name → Nat} {xs fs : List V}
    {nP k n d i : Nat} {s : Nat → Expr} (hxl : xs.length = d) (hps : (xs.take n).length = nP)
    (hi : i < fs.length) (hsP : ∀ v, v < nP → ∃ ty, s v = .fvar v ty)
    (hsI : ∀ j, j < i → ∃ ty, s (nP + k + j) = .fvar (d + j) ty)
    (hs : List V) (v : Nat) (hv : v < nP + k + i) (hnh : ¬ (nP ≤ v ∧ v < nP + k)) :
    eval M ψ (setFs σ₀ 0 (xs ++ fs)) ρ₀ (s v) = blockFrame nP k (xs.take n) hs (fs.take i) v := by
  simp only [List.length_take] at hps
  have hsetAt (j : Nat) (hj : j < (xs ++ fs).length) :
      setFs σ₀ 0 (xs ++ fs) j = (xs ++ fs).getD j empty := by
    simpa using setFs_at (xs ++ fs) (σ := (σ₀ : Nat → V)) (i := 0) (k := j) hj
  by_cases hvP : v < nP
  · have ⟨ty, hty⟩ := hsP v hvP
    rw [hty, eval_fvar, hsetAt v (by simp; omega), blockFrame, ite_eq_left hvP,
      List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left
      (by omega), List.getElem?_take_of_lt (by omega)]
  · obtain ⟨j, rfl⟩ : ∃ j, v = nP + k + j := ⟨v - (nP + k), by omega⟩
    have ⟨ty, hty⟩ := hsI j (by omega)
    rw [hty, eval_fvar, hsetAt _ (by simp; omega), blockFrame, ite_eq_right (by omega),
      ite_eq_right (by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      List.getElem?_take_of_lt (by omega), show d + j - xs.length = j by omega]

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
  have hRR := (ctorReads_of_run m hoff m₁ hag₁ hoff₁ isorts hInd hAt hCtors hrun hnd₁ hout
    ψ _ hps tc htck j hj).1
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
  obtain ⟨-, htk, hdom, hfit⟩ := walkField_dom (M := mC.M) hRR (redSoundS_of m₁ hoff₁ ψ)
    (by rw [rootCtx_hiAt]; rfl) rfl hM htele (by rw [rootCtx_hiAt]; exact hfr)
    (by rw [stripPis_isSome_erasedEq _ hE]; exact hstA) hY hf.2.1 hi hin hk
    (fun h => rootCtx_nIdx p₁ env₁ h) hres
    (s := s) (σR := setFs σ₀ 0 (xs ++ fs)) (fun v hv => (hsFB v hv).1) (fun v hv => (hsFB v hv).2)
    (eval_genFrame hxl hpsl (by rw [hfl]; exact hi) hsP hsI _) hsh hpl hfR hstW hlf hK hPw hop
  obtain ⟨tq, htq⟩ := (⟨t, hmt⟩ : ∃ t', (genCi R.g R.rd (genRecIdx R.rd r.2.1)).member = some t')
  have hmq : (genCls mC.M ψ R.g R.rd (BlockData.ofRun m.M p₁ isorts).toLfp Dc mc cvc).m
      (genRecIdx R.rd r.2.1) = t := by
    rw [(genClsS_member (M := mC.M) (ψ := ψ) (DB := (BlockData.ofRun m.M p₁ isorts).toLfp)
      (Dc := Dc) (mc := mc) (cvc := cvc) (c := genRecIdx R.rd r.2.1)
      (by simp only [genCi] at hmt; rw [hmt]; rfl)).2.2.1]
    simp only [genCi] at hmt; rw [hmt]; rfl
  dsimp only [genRecField]
  rw [hop']
  dsimp only [GenRecField.read, Option.getD_some]
  rw [hmq]
  exact ⟨fun bs hbs => hfit bs hbs, hdom⟩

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

end Syn

end ConLeche.Model
