module

public import ConLeche.Model.Inductives.GenWalkBlkRun
public import ConLeche.Model.Inductives.TargetNodeRb
public import ConLeche.Verify.EnvExt.Reads
import ConLeche.Model.Inductives.GenWalkSynRun
import ConLeche.Model.Inductives.TargetCallTie
import ConLeche.Model.Inductives.GenRecPreRun
import ConLeche.Model.Inductives.GenNodeCalls
import ConLeche.Verify.IndFrame
import ConLeche.Verify.Inductives.PosDerivInv
import ConLeche.Verify.Inductives.ClassMatchRun
import ConLeche.Verify.EnvExt
import ConLeche.Verify.InferLeaves
import ConLeche.Verify.Inductives.NestNfScope
import ConLeche.Verify.Inductives.HoleImg
import ConLeche.Model.Inductives.BlockCtorsStage
import ConLeche.Model.Inductives.GenRuleSyn
import ConLeche.Model.Inductives.GenRuleDec
import ConLeche.Model.Inductives.BlockRecs
import ConLeche.Verify.Inductives.GenRecScoped
import ConLeche.Semantics.Inductives.BlockConsFind

public section

/-!
# The root walk's container fields at an outside callee, model-free (task NOTERM, Gen bulk X3)

`GenWalkSyn`'s (`GenWalkBlkRun.lean`) counterpart at a generated `ih` whose callee class is an
OUTSIDE class (a container field of a member constructor):

* `GenWalkSynOut` — at every root telescope derivation of the member constructor's crest, the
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

@[expose] def ContainerField {envI envC : Env} {pp : BlockShape} {nb : Bool} {pos : NestState}
    {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (env₁ : Env) (p : BlockShape) (kinds : List (List (List NestFieldKind)))
    (c tc j : Nat) (r : Nat × Nat × Nat) (nds : List Expr) : Prop :=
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

/-- **The model-free reading of the container fields at an outside callee** (see the module
docstring). -/
@[expose] def GenWalkSynOut {envI envC : Env} {pp : BlockShape} {nb : Bool} {pos : NestState}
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
    ContainerField R env₁ p kinds c tc j r nds

section Syn

open ConLeche (NestCtx NestCtorNf ClassMajorRun ClassCtorRun ClassCtor)

theorem genCtor_bound {env₁ envC : Env} {p : BlockShape} {nb : Bool} {pos : NestState}
    {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
    (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p nb pos block out)
    {c j : Nat} {r : Nat × Nat × Nat} (hc : c < out.length)
    (hrm : r ∈ (genCtorAt R.g R.rd c j).recs) :
    j < ((out.getD c default).2.1).ctors.length := by
  obtain ⟨-, cls₀, cvG₀, rhss₀, M₀', nfs₀, -, hcl₀, -, -, hMs₀, ho₀, -, -, -⟩ := genOut_cls R hc
  obtain ⟨hlenC, hallC⟩ := ConLeche.classesCtors_run R.hctors
  obtain ⟨xs₀, hxs₀, hco₀⟩ := hallC cls₀ _ hMs₀
  obtain ⟨hxl₀, -⟩ := ConLeche.classCtorsOf_run hco₀
  have hgc₀ : genCtorAt R.g R.rd c j = xs₀.getD j default := by
    simp only [genCtorAt, genClsOf, GenRecRun.g, ConLeche.genRecGen, List.getD_eq_getElem?_getD,
      hcl₀, Option.getD_some, hxs₀]
  have hMeq : (out.getD c default).2.1 = { M₀' with nfs := nfs₀ } := by
    simp [List.getD_eq_getElem?_getD, ho₀]
  rw [hMeq]
  refine Nat.lt_of_not_le fun hge => ?_
  rw [hgc₀, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hxl₀]; exact hge)] at hrm
  exact nomatch hrm

theorem genCallee_of {env₁ envC : Env} {p : BlockShape} {nb : Bool} {pos : NestState}
    {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
    (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p nb pos block out)
    {t : Nat} {n : Name} (hrname : ConLeche.classRecOf R.rd.recCls R.cvGs t = some n) :
    ∃ M₀ nfs, R.rd.recCls[genRecIdx R.rd t]? = some t ∧ genRecIdx R.rd t < out.length ∧
      genCi R.g R.rd (genRecIdx R.rd t) = { M₀ with nfs := nfs } ∧
      R.Ms.getD t default = { M₀ with nfs := nfs } ∧
      Nonempty (ClassMajorRun .verified (mkFEnv envC) p R.ctx.params (R.keys.getD t default) M₀) := by
  have hlG : R.cvGs.length ≤ R.rd.recCls.length :=
    Nat.le_of_eq (by rw [genRun_recCls_length R, (genRun_lengths R).2])
  have hlo : R.cvGs.length = out.length := by
    rw [(genRun_lengths R).2, (genRun_lengths R).1]
  obtain ⟨hrcT, hltT⟩ := genRecIdx_spec hrname hlG
  rw [hlo] at hltT
  obtain ⟨-, clsT, -, -, M₀t, nfst, -, hclT, -, -, hMsT, -, -, ⟨CMt⟩, -⟩ := genOut_cls R hltT
  rw [hrcT] at hclT; obtain rfl := Option.some.inj hclT
  refine ⟨M₀t, nfst, hrcT, hltT, ?_, ?_, ⟨CMt⟩⟩
  · simp only [genCi, genClsOf, GenRecRun.g, ConLeche.genRecGen, List.getD_eq_getElem?_getD,
      hrcT, Option.getD_some, hMsT]
  · rw [List.getD_eq_getElem?_getD, hMsT, Option.getD_some]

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
    (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p nb pos block out)
    (hg : ConLeche.ClassGenScoped R.g)
    (hTbl : ∀ e ∈ R.st.ctorNfs.toList, ConLeche.ScB p.nP e.ty) :
    (p.memberNames.Nodup → GenWalkSyn R env₁ p kinds) ∧ GenWalkSynOut R env₁ p kinds := by
  suffices fields : ∀ c, c < out.length → ∀ tc, (genCi R.g R.rd c).member = some tc →
      ∀ j (l : Nat) (r : Nat × Nat × Nat), (genCtorAt R.g R.rd c j).recs[l]? = some r →
      ∀ ts nds cur, PosD (pureOps .verified) env₁ (rootCtx p env₁)
        (.tele [] ((rootCtx p env₁).hiAt 0) (blkCtor p tc j).2 0 (rootCrest p env₁ tc j)
          ((kinds.getD tc []).getD j []) nds cur) ts →
      genRecIdx R.rd r.2.1 < out.length ∧
      (p.memberNames.Nodup → (genCi R.g R.rd (genRecIdx R.rd r.2.1)).member.isSome = true →
        MemberField R env₁ p kinds c tc j r nds) ∧
      ((genCi R.g R.rd (genRecIdx R.rd r.2.1)).member = none →
        ContainerField R env₁ p kinds c tc j r nds) by
    constructor
    · intro hnd c hc tc htc j l r hr hm ts nds cur ht
      have h := fields c hc tc htc j l r hr ts nds cur ht
      exact h.2.1 hnd (hm h.1)
    · intro c hc tc htc j l r hr ho ts nds cur ht
      exact (fields c hc tc htc j l r hr ts nds cur ht).2.2 ho
  intro c hc tc htc j l r hr ts nds cur htele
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
  have hrm : r ∈ (genCtorAt R.g R.rd c j).recs := List.mem_of_getElem? hr
  have hj := genCtor_bound R hc hrm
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
  have ⟨M₀t, nfst, hrcT, hltT, hciT, hMsT', ⟨CMt⟩⟩ := genCallee_of R hrname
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
  have ⟨hcurB, hndl, hksl, hallF⟩ := posD_teleSynD hwb hws htele (Nat.le_refl _) hcrB
    (by simpa using hcrW)
  have hi : r.1 < (blkCtor p tc j).2 := by rw [← hnF]; exact hiF
  have ⟨k, nd, tsF, hk, hnd, _, hndW, hord, hde, hfield, _⟩ := hallF r.1 hi
  have hndsB : ∀ y ∈ nds, y.looseBVarsBounded 0 = true := by
    intro y hy
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hy
    have ⟨_, nd', _, _, hnd', hb, _⟩ := hallF q (by rw [← hndl]; exact hq)
    rw [List.getElem?_eq_getElem hq] at hnd'
    obtain rfl := Option.some.inj hnd'
    exact hb
  have hndR := (posD_res hwr htele hcrR).2 nd (List.mem_of_getElem? hnd)
  simp only [Nat.add_zero] at hndW hfield hde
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
  refine ⟨hltT, ?_⟩
  have hsv' := hsv
  rw [hhi] at hsv
  have hsP : ∀ v, v < p.nP → ∃ ty, s v = .fvar v ty := by
    intro v hv
    rcases hsv v (by omega) with ⟨-, h2⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    · exact ⟨_, h2⟩
    · omega
    · omega
  have hsI : ∀ i', i' < r.1 → ∃ ty, s (p.nP + p.k + i') = .fvar (R.g.pre.length + i') ty := by
    intro i' hi'
    rcases hsv (p.nP + p.k + i') (by omega) with ⟨h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, ty, h2⟩
    · omega
    · omega
    · exact ⟨ty, by rw [h2, Nat.add_sub_cancel_left]⟩
  cases k with
  | ordinary =>
    exfalso
    have hsv := hsv'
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
  | inProgress =>
    have ⟨_, _, _, _, hl, _⟩ := posD_fieldPath hfield rfl (by simp)
    cases hl with
    | member hm => simp at hm
    | progress _ _ _ hh => simp at hh
  | recursive t | reflexive t =>
    obtain ⟨bs, w, rfl, hp, hl, hfree⟩ := posD_fieldPath hfield rfl (by simp)
    have ⟨hbs, hwB⟩ := hp.holeFree (ctx := rootCtx p env₁) (prog := []) hwb hde hfree
    have hbsB := fun y hy => (hbs y hy).1
    cases hl
    rename_i i ty hfn hlo hlt _ _ hm
    have he : i = (rootCtx p env₁).nP + t := by simp at hm; omega
    rw [he] at hfn hlt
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
    constructor
    · intro hndN hmemT
      rw [hciT] at hmemT
      obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.mp hmemT
      obtain ⟨hfiT, -, -, hdsT, hnPcT, -, -⟩ := CMt.member_of (m := t') ht'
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
      rw [hhi] at hsF hEq
      refine ⟨t', s, p.memberNames.getD t' .anonymous, p.lps.map .param, rootFvs p, fR, leafR,
        teleR, I, us, us', Pw, xsO, leaf', htck, hi, by rw [hndl]; exact hi, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hk]; simp
      · rw [hciT]; exact ht'
      · rw [hgd]; exact RNF.of_constsResolve hndR
      · intro v hv; rw [hgx]; exact hsF v hv
      · exact hsP
      · exact hsI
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
    · intro hout
      exfalso
      rw [hciT] at hout
      have ⟨_, hfiT, _⟩ := CMt.outside_of hout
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
      have htl : t < p.memberNames.length := by
        simp only [BlockShape.memberNames, List.length_map]; exact htk
      rw [hIN, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htl, Option.getD_some] at hInm
      exact Bool.noConfusion ((List.contains_iff_mem.mpr (List.getElem_mem htl)).symm.trans hInm)
  | nested b =>
    constructor
    · intro _ hmemT
      rw [hciT] at hmemT
      have ⟨t', ht'⟩ := Option.isSome_iff_exists.mp hmemT
      have ⟨hfiT, _⟩ := CMt.member_of (m := t') ht'
      -- the member names
      have hIm : p.memberNames.contains I = true := by
        rw [hI]
        obtain ⟨hlt, hget, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hfiT
        simp only [beq_iff_eq] at hget
        rw [← hget]
        exact List.contains_iff_mem.mpr (List.getElem_mem hlt)
      exfalso
      obtain ⟨bs, w, rfl, hp, hl, hfree⟩ := posD_fieldPath hfield rfl (by simp)
      have ⟨hbs, hwB⟩ := hp.holeFree (ctx := rootCtx p env₁) (prog := []) hwb hde hfree
      have hbsB := fun y hy => (hbs y hy).1
      cases hl
      case member hm => simp at hm
      rename_i n us₀ _ _ _ _ _ _ _ hfn hnm _ _ _ _ _ _ _
      have hσw : Expr.substFvars ((rootCtx p env₁).hiAt 0 + r.1) (R.g.pre.length + x.nF) s w =
          Expr.mkAppN (.const n us₀) (w.getAppArgs.map
            (Expr.substFvars ((rootCtx p env₁).hiAt 0 + r.1) (R.g.pre.length + x.nF) s)) := by
        conv => lhs; rw [← Expr.mkAppN_getApp w]
        rw [substFvars_mkAppN', hfn]; rfl
      have hIn := k53_head hsF' hsB' hbsB hwB hσw hEq hst hKer hopW
      rw [hIn] at hIm
      exact Bool.noConfusion (hIm.symm.trans hnm)
    · intro hout
      have hout' := hout
      rw [hciT] at hout'
      obtain ⟨-, hfiT, -, -, hdsLen, -, -, -⟩ := CMt.outside_of hout'
      have hciN : (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc = M₀t.nPc := by rw [hciT]
      have hdsN : (genCi R.g R.rd (genRecIdx R.rd r.2.1)).ds.length =
          (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc := by rw [hciT]; exact hdsLen
      suffices H : (∃ b, ((kinds.getD tc []).getD j [])[r.1]? = some (.nested b)) ∧ _ from
        ⟨htck, hi, by rw [hndl]; exact hi,
          by rw [List.getD_eq_getElem?_getD, hnd, Option.getD_some]; exact RNF.of_constsResolve hndR,
          hltT, by simp only [genClsOf, List.getD_eq_getElem?_getD, hrcT, Option.getD_some],
          by rw [hgx]; exact hnF,
          ⟨fvs, res, by rw [hgx]; exact hop⟩, H.1, hdsN, H.2⟩
      refine ⟨⟨b, hk⟩, fun bs w n us₀ hnd' hfn hbsB hwB => ?_⟩
      rw [hnd] at hnd'
      obtain rfl := Option.some.inj hnd'
      rw [hhi] at hsF hEq hsF' hsB'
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
      · exact hsP
      · exact hsI
      · rw [hgx]; exact hxE
      · rw [hgx]; exact hidx
      · unfold ClassMatches
        rw [hciT]
        have h := hCMt
        rw [hus, targetClassMatch_congr (erasedEqs_trans (hPwE hPwB) hrb)] at h
        exact h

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
    GenWalkSyn R env₁ p₁ kinds ∧ GenWalkSynOut R env₁ p₁ kinds := by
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
  have h := genWalkSynS_of hSF hrun hTres hCres R
    (blockGenScoped m₁.wf mC.wf hInd hAt hlps hCtors hPos R) hTbl
  exact ⟨h.1 hnd₁, h.2⟩

end Syn

end ConLeche.Model
