module

public import ConLeche.Model.Inductives.GenWalkBlkRun
import ConLeche.Model.Inductives.GenWalkSynRun
import ConLeche.Model.Inductives.TargetCallTie
import ConLeche.Model.Inductives.GenRecPreRun
import ConLeche.Model.Inductives.GenNodeCalls
import ConLeche.Model.Inductives.GenRuleSyn
import ConLeche.Model.Inductives.GenRuleDecS
import ConLeche.Verify.Denote.IndFrame
import ConLeche.Verify.Inductives.PosDerivInv
import ConLeche.Verify.Inductives.ClassMatchRun
import ConLeche.Verify.EnvExt
import ConLeche.Verify.InferLeaves
import ConLeche.Verify.Cached.Erase
import ConLeche.Model.Inductives.BlockRecsS
import ConLeche.Verify.Inductives.GenRecScoped
import ConLeche.Verify.Inductives.NestNfScope
import ConLeche.Verify.Inductives.HoleImg
import ConLeche.Semantics.Inductives.BlockConsFind

public section

/-!
# The root walk's container fields at an outside callee, model-free (task NOTERM, Gen bulk X3)

`GenWalkSynS`'s (`GenWalkBlkRun.lean`) counterpart at a generated `ih` whose callee class is an
OUTSIDE class (a container field of a member constructor):

* `GenWalkSynOutS` — at every root telescope derivation of the member constructor's crest, the
  walk's kind of the field is `nested`; and at every reading of its walked normal form as a
  closed telescope `closeTelescope bs (nP + k + i) w` over a leaf headed by a constant `n.{us}`
  whose first `nPc` arguments (the callee class's parameter count) are scoped below the member
  holes, the moved substitution `s` (the parameters kept, the earlier fields renamed to the
  declared ones) moves the walked domains and indices to the generator's `ih` binders and index
  arguments, the leaf's constant is the callee class's inductive, and the callee class matches
  the leaf's levels and parameters read back (`ClassMatches`, the `NodeMajor` match at the
  field's node).
* `genWalkSynOutS_of` — from the run, as `genWalkSynS_of`: K.53′ at the root entry, the
  entry's field the walked one moved by `callSubst`; the ordinary kind excluded by K.53′'s
  member mention (`hment`), the member-hole kinds by the callee's inductive naming no member,
  the frame-hole kind by the empty frame stack; K.53′'s parameters are the moved key parameters
  (`walkField_synC`), which are the read-back ones up to annotations.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal NestFieldKind PosD PosTree pureOps
  ρ₀ BlockShape TargetMajor ClassGen ClassCtor ClassRead GenRecRun NestState mkFEnv
  closeTelescope openPisAtFvars targetPiDomsWith ErasedEqs)

universe w

/-- Below `b₀ ≤ b`, the substitution does not see its bound. -/
theorem substFvars_congr_below' {D : Nat} {s : Nat → Expr} {b₀ b : Nat} (hb : b₀ ≤ b) :
    ∀ (X : Expr), X.fvarsBelow b₀ → Expr.substFvars b D s X = Expr.substFvars b₀ D s X := by
  intro X
  induction X with
  | bvar i => intro _; rfl
  | fvar i ty _ =>
    intro h
    simp only [Expr.fvarsBelow] at h
    simp only [Expr.substFvars, ite_eq_left h, ite_eq_left (Nat.lt_of_lt_of_le h hb)]
  | sort u => intro _; rfl
  | const n us => intro _; rfl
  | lit l => intro _; rfl
  | app f a ihf iha => intro h; simp only [Expr.substFvars, ihf h.1, iha h.2]
  | lam t body iht ihb => intro h; simp only [Expr.substFvars, iht h.1, ihb h.2]
  | forallE t body iht ihb => intro h; simp only [Expr.substFvars, iht h.1, ihb h.2]
  | letE t v body iht ihv ihb =>
    intro h; simp only [Expr.substFvars, iht h.1, ihv h.2.1, ihb h.2.2]
  | proj n i e ih => intro h; simp only [Expr.substFvars, ih h]

theorem erasedEqs_trans : ∀ {as bs cs : List Expr}, ErasedEqs as bs → ErasedEqs bs cs →
    ErasedEqs as cs
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, ⟨h1, h2⟩, ⟨h3, h4⟩ => ⟨h1.trans h3, erasedEqs_trans h2 h4⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => h.elim
  | [], [], _ :: _, _, h | _ :: _, _ :: _, [], _, h => h.elim

theorem erasedEqs_mapF {f g : Expr → Expr} :
    ∀ (as : List Expr), (∀ x ∈ as, Expr.ErasedEq (f x) (g x)) → ErasedEqs (as.map f) (as.map g)
  | [], _ => trivial
  | a :: as, h => ⟨h a List.mem_cons_self, erasedEqs_mapF as fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

/-- **The model-free reading of the container fields at an outside callee** (see the module
docstring). -/
@[expose] def GenWalkSynOutS {envI envC : Env} {pp : BlockShape} {nb : Bool} {pos : NestState}
    {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (env₁ : Env) (p : BlockShape) (kinds : List (List (List NestFieldKind))) : Prop :=
  ∀ c, c < out.length → ∀ tc, (genCi R.g R.rd c).member = some tc →
  ∀ j (l : Nat) (r : Nat × Nat × Nat), (genCtorAt R.g R.rd c j).recs[l]? = some r →
  (genCi R.g R.rd (genRecIdx R.rd r.2.1)).member = none →
  ∀ (ts : List PosTree) (nds : List Expr) (cur : Expr),
    PosD (pureOps .verified) env₁ (rootCtx p env₁)
      (.tele [] ((rootCtx p env₁).hiAt 0) (blkCtor p tc j).2 0 (rootCrest p env₁ tc j)
        ((kinds.getD tc []).getD j []) nds cur) ts →
    tc < p.k ∧ r.1 < (blkCtor p tc j).2 ∧ r.1 < nds.length ∧ RNF env₁ (nds.getD r.1 default) ∧
    genRecIdx R.rd r.2.1 < out.length ∧ genClsOf R.rd (genRecIdx R.rd r.2.1) = r.2.1 ∧
    (genCtorAt R.g R.rd c j).nF = (blkCtor p tc j).2 ∧
    (∃ fvs res, openPisAtFvars (genCtorAt R.g R.rd c j).nF (genCtorAt R.g R.rd c j).tyD
      R.g.pre.length = some (fvs, res)) ∧
    (∃ b, ((kinds.getD tc []).getD j [])[r.1]? = some (.nested b)) ∧
    (genCi R.g R.rd (genRecIdx R.rd r.2.1)).ds.length =
      (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc ∧
    ∀ (bs : List Expr) (w : Expr) (n : Name) (us : List Level),
      nds[r.1]? = some (closeTelescope bs (p.nP + p.k + r.1) w) → w.getAppFn = .const n us →
      (∀ x ∈ bs, x.looseBVarsBounded 0 = true) → w.looseBVarsBounded 0 = true →
      n = (genCi R.g R.rd (genRecIdx R.rd r.2.1)).ind ∧ (
      (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc ≤ w.getAppArgs.length →
      (∀ x ∈ w.getAppArgs.take (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc,
        Expr.WScoped (p.nP + p.k) x) →
      ∃ (s : Nat → Expr) (xsO : List Expr) (leaf' : Expr),
        (∀ v, v < p.nP + p.k + r.1 →
          (s v).fvarsBelow (R.g.pre.length + (genCtorAt R.g R.rd c j).nF) ∧
            (s v).looseBVarsBounded 0 = true) ∧
        (∀ v, v < p.nP → ∃ ty, s v = .fvar v ty) ∧
        (∀ i', i' < r.1 → ∃ ty, s (p.nP + p.k + i') = .fvar (R.g.pre.length + i') ty) ∧
        openPisAtFvars r.2.2 (genW R.g (genCtorAt R.g R.rd c j) r.1)
          (R.g.pre.length + (genCtorAt R.g R.rd c j).nF) = some (xsO, leaf') ∧
        bs.length = r.2.2 ∧
        ErasedEqs (xsO.map Expr.fvarTypeD) (bs.map (Expr.substFvars (p.nP + p.k + r.1)
          (R.g.pre.length + (genCtorAt R.g R.rd c j).nF) s)) ∧
        ErasedEqs (leaf'.getAppArgs.drop (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc)
          ((w.getAppArgs.drop (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc).map
            (Expr.substFvars (p.nP + p.k + r.1) (R.g.pre.length + (genCtorAt R.g R.rd c j).nF) s)) ∧
        ClassMatches envC p (p.formers.map (·.type)) (genCi R.g R.rd (genRecIdx R.rd r.2.1)) us
          ((w.getAppArgs.take (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc).map
            (nodeRb (rootCtx p env₁) [])))

section Syn

open ConLeche (NestCtx NestCtorNf ClassMajorRun ClassCtorRun ClassCtor)

/-- **The model-free reading of the container fields at an outside callee** (`GenWalkSynOutS`),
from the run, at the premises of `genWalkSynS_of`. -/
theorem genWalkSynOutS_of {env₁ envC : Env} {p : BlockShape} {nb : Bool} {pos : NestState}
    {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
    {kinds : List (List (List NestFieldKind))} {nfs : List (List Expr)}
    (hSF : ConLeche.Verify.StoredFacts env₁) (hrun : RootRunS env₁ p kinds nfs pos)
    (hTres : ∀ ms ∈ p.members, ms.cvT.type.constsResolve env₁ = true)
    (hCres : ∀ c, c < p.k → ∀ j, j < (blkMem p c).ctors.length →
      (blkCtor p c j).1.type.constsResolve env₁ = true)
    (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p nb pos block out)
    (hg : ConLeche.ClassGenScoped R.g)
    (hTbl : ∀ e ∈ R.st.ctorNfs.toList, ConLeche.ScB p.nP e.ty) :
    GenWalkSynOutS R env₁ p kinds := by
  intro c hc tc htc j l r hr hout ts nds cur htele
  have hwf := hrun.wf
  -- the walk's whnf keeps bvar-closedness, scoping and resolution
  have hx : ConLeche.Verify.EnvExt env₁ env₁ := ⟨fun _ _ h => h, fun _ _ => rfl, hSF⟩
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
  have hout' := hout
  rw [hciT] at hout'
  obtain ⟨-, hfiT, -, -, hdsLen, -, -, -⟩ := CMt.outside_of hout'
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
  obtain ⟨ws', teleR, leafR, I, us, us', Pw, fR, hws'', hst, hlf, hI, hfR, hKer, hment, hCMt,
    hPwB⟩ := hK53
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
  have hInm : p.memberNames.contains I = false := by
    rw [hI]
    show p.memberNames.contains M₀t.ind = false
    cases h : p.memberNames.contains M₀t.ind with
    | false => rfl
    | true =>
      exfalso
      have := List.findIdx?_eq_none_iff.mp hfiT _ (List.contains_iff_mem.mp h)
      simp at this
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
  have hgW : genW R.g (genCtorAt R.g R.rd c j) r.1 = ws.getD r.1 default := by
    simp only [genW, genFvs, hgx, hop, hws', Option.map_some, Option.getD_some]
  have hciN : (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc = M₀t.nPc := by rw [hciT]
  have hdsN : (genCi R.g R.rd (genRecIdx R.rd r.2.1)).ds.length =
      (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc := by rw [hciT]; exact hdsLen
  suffices H : (∃ b, ((kinds.getD tc []).getD j [])[r.1]? = some (.nested b)) ∧ _ from
    ⟨htck, hi, by rw [hndl]; exact hi,
      by rw [List.getD_eq_getElem?_getD, hnd, Option.getD_some]; exact RNF.of_constsResolve hndR,
      hltT, by simp only [genClsOf, List.getD_eq_getElem?_getD, hrcT, Option.getD_some],
      by rw [hgx]; exact hnF,
      ⟨fvs, res, by rw [hgx]; exact hop⟩, H.1, hdsN, H.2⟩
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
    rw [h0, h2, nestOcc_mkPisOf_of _ _ (by rw [← mkAppN_mkAppN']; exact nestOcc_mkAppN_of _ _ hment)]
      at h1
    exact Bool.noConfusion h1
  | inProgress => exact absurd rfl (hprog rfl)
  | recursive t | reflexive t =>
    exfalso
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
    have htl : t < p.memberNames.length := by
      simp only [BlockShape.memberNames, List.length_map]; exact htk
    rw [hIN, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htl, Option.getD_some] at hInm
    exact Bool.noConfusion ((List.contains_iff_mem.mpr (List.getElem_mem htl)).symm.trans hInm)
  | nested b =>
    refine ⟨⟨b, hk⟩, fun bs w n us₀ hnd' hfn hbsB hwB => ?_⟩
    rw [hnd] at hnd'
    obtain rfl := Option.some.inj hnd'
    rw [hhi] at hsF hsv hEq hsF' hsB'
    have hσw0 : Expr.substFvars (p.nP + p.k + r.1) (R.g.pre.length + x.nF) s w =
        Expr.mkAppN (.const n us₀) (w.getAppArgs.map
          (Expr.substFvars (p.nP + p.k + r.1) (R.g.pre.length + x.nF) s)) := by
      conv => lhs; rw [← Expr.mkAppN_getApp w]
      rw [substFvars_mkAppN', hfn]; rfl
    have hIn0 := k53_head hsF' hsB' hbsB hwB hσw0 hEq hst hKer hopW
    refine ⟨by rw [← hIn0, hI, hciT], fun hle hds => ?_⟩
    rw [hciN] at hle hds ⊢
    -- the moved leaf, split at the class's parameters
    have hσw : Expr.substFvars (p.nP + p.k + r.1) (R.g.pre.length + x.nF) s w =
        Expr.mkAppN (.const n us₀)
          ((w.getAppArgs.take M₀t.nPc).map
              (Expr.substFvars (p.nP + p.k + r.1) (R.g.pre.length + x.nF) s) ++
            (w.getAppArgs.drop M₀t.nPc).map
              (Expr.substFvars (p.nP + p.k + r.1) (R.g.pre.length + x.nF) s)) := by
      conv => lhs; rw [← Expr.mkAppN_getApp w]
      rw [substFvars_mkAppN', hfn, ← List.map_append, List.take_append_drop]; rfl
    have hcT : R.g.cls.getD r.2.1 default = { M₀t with nfs := nfst } := hMsT'
    have hPwL : Pw.length = M₀t.nPc := by
      rw [← targetClassMatch_length hCMt]
      exact hdsLen
    have hKer' : fR.eraseFVarTys = (Expr.mkPisOf teleR (Expr.mkAppN (.const I us')
        (Pw ++ leafR.getAppArgs.drop M₀t.nPc))).eraseFVarTys := hKer
    obtain ⟨hlenB, hIn, hus, hxE, hidx, hPwE⟩ := walkField_synC hsF' hsB' hbsB hwB hσw
      (by rw [List.length_map, List.length_take, Nat.min_eq_left hle]) hEq hst hlf hKer' hPwL hopW
    -- K.53′'s parameters are the read-back key parameters
    have hrb : ErasedEqs ((w.getAppArgs.take M₀t.nPc).map
        (Expr.substFvars (p.nP + p.k + r.1) (R.g.pre.length + x.nF) s))
        ((w.getAppArgs.take M₀t.nPc).map (nodeRb (rootCtx p env₁) [])) := by
      refine erasedEqs_mapF _ fun y hy => ?_
      have hyb : y.fvarsBelow (p.nP + p.k) := (hds y hy).fvarsBelow
      rw [substFvars_congr_below' (by omega) y hyb]
      refine Expr.ErasedEq.symm (Expr.replaceFVars_erasedEq_substFvars (fun v hv ty => ?_) y hyb)
      rcases hsv v (by omega) with ⟨h1, h2⟩ | ⟨h1, h1', h2⟩ | ⟨h1, -⟩
      · rw [h2, ConLeche.nestHoleImg_lt_nP (by rw [rootCtx_nP]; exact h1)]
        simp [Expr.ErasedEq]
      · obtain ⟨e, he⟩ := ConLeche.nestHoleImg_hole (ctx := rootCtx p env₁) (prog := [])
          (by rw [rootCtx_nP]; exact h1) (by simp only [List.length_nil]; rw [hhi]; exact h1')
        have h3 : s v = (ConLeche.nestHoleImg (rootCtx p env₁) [] v).getD default := by
          rw [← hsdef]; unfold ConLeche.Model.callSubst
          rw [ite_eq_right (by rw [rootCtx_nP]; omega),
            ite_eq_left (by simp only [List.length_nil]; rw [hhi]; exact h1')]
        rw [h3, he]
        exact Expr.ErasedEq.rfl _
      · omega
    refine ⟨s, xsO, leaf', fun v hv => by rw [hgx]; exact hsF v hv, ?_, ?_, by rw [hgW, hgx]; exact hopW,
      hlenB, ?_, ?_, ?_⟩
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
    · rw [hgx]; exact hxE
    · rw [hgx]; exact hidx
    · unfold ClassMatches
      rw [hciT]
      have h := hCMt
      rw [hus, targetClassMatch_congr (erasedEqs_trans (hPwE hPwB) hrb)] at h
      exact h

end Syn

end ConLeche.Model
