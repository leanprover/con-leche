module

public import ConLeche.Model.Inductives.GenWalkBlkRun
public import ConLeche.Model.Inductives.TargetNodeRb
public import ConLeche.Verify.EnvExt.Reads
import ConLeche.Model.Inductives.GenWalkSynRun
public import ConLeche.Model.Inductives.TargetCallTie
import ConLeche.Model.Inductives.GenRecPreRun
import ConLeche.Model.Inductives.GenNodeCalls
import ConLeche.Verify.IndFrame
import ConLeche.Verify.Inductives.PosDerivInv
import ConLeche.Verify.Inductives.ClassMatchRun
import ConLeche.Verify.EnvExt
import ConLeche.Verify.InferLeaves
import ConLeche.Verify.Inductives.NestNfScope
import ConLeche.Verify.Inductives.HoleImg
import ConLeche.Model.Inductives.GenCallData
import ConLeche.Model.Inductives.GenNodeList
import ConLeche.Model.Inductives.GenCallKit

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

/-- **The one substitution below the holes is the read-back**, up to the
variables' annotations. -/
theorem readback_erasedEq_substFvars {ctx : NestCtx} {prog : List NestHole} {fvsF : List Expr}
    {b D : Nat} (hb : ctx.hiAt prog.length ≤ b) {x : Expr}
    (hx : x.fvarsBelow (ctx.hiAt prog.length)) :
    Expr.ErasedEq (nodeRb ctx prog x) (Expr.substFvars b D (callSubst ctx prog fvsF) x) := by
  rw [nodeRb, substFvars_congr_below' hb x hx]
  refine Expr.replaceFVars_erasedEq_substFvars (fun v hv ty => ?_) x hx
  by_cases h1 : v < ctx.nP
  · rw [nestHoleImg_none_of_lt h1]
    simp only [callSubst, ite_eq_left h1, Option.getD_none]
    simp [Expr.ErasedEq]
  · obtain ⟨e, he⟩ := ConLeche.nestHoleImg_isSome (Nat.le_of_not_lt h1) prog hv
    simp only [callSubst, ite_eq_right h1, ite_eq_left hv, he, Option.getD_some]
    exact Expr.ErasedEq.rfl _

theorem walkField_subst {ctx : NestCtx} {prog : List ConLeche.NestHole}
    {fvs nds : List Expr} {cur nd fR ty res : Expr} {i n d pre : Nat}
    (hd : ctx.hiAt prog.length = d) (hnp : ctx.nP ≤ pre)
    (himg : ∀ v y, ConLeche.nestHoleImg ctx prog v = some y →
      y.fvarsBelow ctx.nP ∧ y.looseBVarsBounded 0 = true)
    (hop : openPisAtFvars n ty pre = some (fvs, res)) (hn : nds.length = n)
    (hnds : ∀ x ∈ nds, x.looseBVarsBounded 0 = true) (hc : cur.looseBVarsBounded 0 = true)
    (hnd : nds[i]? = some nd) (hw : nd.fvarsBelow (d + i))
    (hf : ((targetPiDomsWith fvs ((closeTelescope nds d cur).replaceFVars
      (ConLeche.nestHoleImg ctx prog))).getD [])[i]? = some fR) :
    let s := callSubst ctx prog fvs
    Expr.ErasedEq fR (Expr.substFvars (d + i) (pre + n) s nd) ∧
    (∀ v, v < d + i → (s v).fvarsBelow (pre + n) ∧ (s v).looseBVarsBounded 0 = true) ∧
    (∀ v, v < ctx.nP → ∃ ty, s v = .fvar v ty) ∧
    (∀ l, l < i → ∃ ty, s (d + l) = .fvar (pre + l) ty) ∧
    (∀ v, ctx.nP ≤ v → v < d → ConLeche.nestHoleImg ctx prog v = some (s v)) ∧
    (nd.nestOcc ctx.names ctx.nP d = false → fR.nestOcc ctx.names 0 0 = false) := by
  subst d
  intro s
  have hfl := ConLeche.Verify.openPisAtFvars_length _ hop
  have hi := (List.getElem?_eq_some_iff.mp hnd).1
  have hfv : ∀ l, l < fvs.length → ∃ t, fvs[l]? = some (.fvar (pre + l) t) := by
    intro l hl
    have ⟨t, ht⟩ := ConLeche.openPisAtFvars_index _ _ _ hop l _ (List.getElem?_eq_getElem hl)
    exact ⟨t, by rw [List.getElem?_eq_getElem hl, ht]⟩
  have hEq := dom_erasedEq_callSubst (ctx := ctx) (prog := prog) (B := pre + n)
    (fvsF := fvs) (show i ≤ fvs.length by omega) hw
  cases hdom : targetPiDomsWith fvs ((closeTelescope nds (ctx.hiAt prog.length) cur).replaceFVars
      (ConLeche.nestHoleImg ctx prog)) with
  | none => rw [hdom, Option.getD_none] at hf; exact nomatch hf
  | some doms =>
  rw [hdom, Option.getD_some] at hf
  have ⟨nd', hn', he⟩ := ConLeche.targetPiDomsWith_close nds _ cur _ fvs doms
    (fun _ hv => ConLeche.nestHoleImg_ge hv) (fun v y hy => (himg v y hy).2)
    (fun y hy => by
      have ⟨l, hl⟩ := List.getElem?_of_mem hy
      obtain ⟨_, rfl⟩ := ConLeche.openPisAtFvars_index _ _ _ hop l y hl
      rfl) hnds hc (by omega) hdom i fR hf
  rw [hnd] at hn'
  obtain rfl := Option.some.inj hn'
  rw [← he] at hEq
  have hP : ∀ v, v < ctx.nP → ∃ ty, s v = .fvar v ty :=
    fun v hv => ⟨_, by rw [show s = callSubst ctx prog fvs from rfl, callSubst, ite_eq_left hv]⟩
  have hI : ∀ l, l < i → ∃ ty, s (ctx.hiAt prog.length + l) = .fvar (pre + l) ty := by
    intro l hl
    have ⟨t, ht⟩ := hfv l (by omega)
    have hb : ctx.nP ≤ ctx.hiAt prog.length := by unfold NestCtx.hiAt; omega
    exact ⟨t, by simp only [s, callSubst, ite_eq_right (by omega : ¬ctx.hiAt prog.length + l < ctx.nP),
      ite_eq_right (by omega : ¬ctx.hiAt prog.length + l < ctx.hiAt prog.length),
      Nat.add_sub_cancel_left, ht, Option.getD_some]⟩
  have hH : ∀ v, ctx.nP ≤ v → v < ctx.hiAt prog.length →
      ConLeche.nestHoleImg ctx prog v = some (s v) := by
    intro v hl hu
    have ⟨x, hx⟩ := ConLeche.nestHoleImg_hole (prog := prog) hl hu
    simp only [s, callSubst, ite_eq_right (Nat.not_lt.mpr hl), ite_eq_left hu, hx, Option.getD_some]
  have hoff : ∀ v, v < ctx.hiAt prog.length + i → ¬ (ctx.nP ≤ v ∧ v < ctx.hiAt prog.length) →
      ∃ j t, s v = .fvar j t ∧ j < pre + n := by
    intro v hv hout
    by_cases hp : v < ctx.nP
    · have ⟨t, ht⟩ := hP v hp
      exact ⟨v, t, ht, by omega⟩
    have ⟨t, ht⟩ := hI (v - ctx.hiAt prog.length) (by omega)
    rw [Nat.add_sub_of_le (by omega)] at ht
    exact ⟨_, t, ht, by omega⟩
  refine ⟨hEq, ?_, hP, hI, hH, fun hfree => ?_⟩
  · intro v hv
    by_cases hh : ctx.nP ≤ v ∧ v < ctx.hiAt prog.length
    · have ⟨hb, hl⟩ := himg v _ (hH v hh.1 hh.2)
      exact ⟨Expr.fvarsBelow_mono (by omega) hb, hl⟩
    obtain ⟨j, t, he, hj⟩ := hoff v hv hh
    rw [he]; exact ⟨hj, rfl⟩
  · rw [erasedEq_nestOcc (names := ctx.names) (lo := 0) (hi := 0) _ _ hEq]
    refine nestOcc_substFvars_zero (fun v hv hh => ?_) nd hw hfree
    obtain ⟨j, t, he, _⟩ := hoff v hv hh
    change (s v).nestOcc ctx.names 0 0 = false
    rw [he]; simp [Expr.nestOcc]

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
  have ht := posD_walk.{0} htele
  have hndl := ht.length
  have hsc : ConLeche.ScB ((rootCtx p env₁).hiAt 0) (rootCrest p env₁ tc j) := ⟨hcrW, hcrB⟩
  have ⟨hcurB, hndsB⟩ := ht.scope hwf (Nat.le_refl _) hsc
  have hi : r.1 < (blkCtor p tc j).2 := by rw [← hnF]; exact hiF
  have ⟨k, nd, tsF, hk, hnd, _, hfield, hs, _⟩ := ht.get r.1 hi
  have hde := hs hsc
  have ⟨⟨hndW, _⟩, hord⟩ := hfield.scope hwf (Nat.le_add_right _ _) hde
  have hndR := (ht.resolve hwr hcrR).2 nd (List.mem_of_getElem? hnd)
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
  have himg : ∀ v y, ConLeche.nestHoleImg (rootCtx p env₁) [] v = some y →
      y.fvarsBelow (rootCtx p env₁).nP ∧ y.looseBVarsBounded 0 = true := by
    intro v y hy
    simp only [ConLeche.nestHoleImg] at hy
    split at hy
    · obtain rfl := Option.some.inj hy
      refine ⟨fvarsBelow_mkAppN_of _ _ trivial fun a ha => ?_,
        bounded_mkAppN_of _ _ rfl fun a ha => ?_⟩
      · obtain ⟨q, ty, rfl, hq⟩ := hroot.2 a ha
        exact hq
      · obtain ⟨q, ty, rfl, _⟩ := hroot.2 a ha
        rfl
    · exact nomatch hy
  -- the substitution
  have hpl : R.g.pre.length = p.nP + R.rd.slots.length :=
    (ConLeche.ClassGen.prefixBinders_scoped hg hg.pre).1
  have ⟨hEq, hsF, hsP, hsI, hsImg, hocc⟩ := walkField_subst
    (d := (rootCtx p env₁).hiAt 0) rfl (by rw [rootCtx_nP, hpl]; omega) himg hop
    (hndl.trans hnF.symm) hndsB hcurB hnd hndW.fvarsBelow hfR
  generalize hsdef : callSubst (rootCtx p env₁) [] fvs = s at hEq hsF hsP hsI hsImg
  rw [hhi] at hsI
  have hhole : ∀ t, t < p.k → s (p.nP + t) = Expr.mkAppN
      (.const (p.memberNames.getD t .anonymous) (p.lps.map .param)) (rootFvs p) := by
    intro t ht
    have h := hsImg (p.nP + t) (by rw [rootCtx_nP]; omega) (by rw [hhi]; omega)
    simp only [ConLeche.nestHoleImg] at h
    rw [ite_eq_left ⟨by rw [rootCtx_nP]; omega, by rw [hhi]; omega⟩, rootCtx_nP,
      Nat.add_sub_cancel_left] at h
    exact (Option.some.inj h).symm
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
  cases k with
  | ordinary =>
    have h0 := hocc (hord rfl)
    rw [rootCtx_names] at h0
    have h2 := erasedEq_nestOcc (names := p.memberNames) (lo := 0) (hi := 0) _ _
      (Expr.eraseFVarTys_eq_iff.mp hKer)
    rw [h2, nestOcc_mkPisOf_of _ _ (by rw [← mkAppN_mkAppN']; exact nestOcc_mkAppN_of _ _ hment)]
      at h0
    exact Bool.noConfusion h0
  | inProgress =>
    have ⟨_, _, _, _, hl, _⟩ := hfield.shape (by simp)
    cases hl with
    | member hm => simp at hm
    | progress _ _ _ hh => simp at hh
  | recursive t | reflexive t =>
    obtain ⟨bs, w, rfl, hp, hl, hfree⟩ := hfield.shape (by simp)
    have ⟨hbs, hwB⟩ := hp.holeFree (ctx := rootCtx p env₁) (prog := []) hwf hde.2 hfree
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
      obtain ⟨bs, w, rfl, hp, hl, hfree⟩ := hfield.shape (by simp)
      have ⟨hbs, hwB⟩ := hp.holeFree (ctx := rootCtx p env₁) (prog := []) hwf hde.2 hfree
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
        rw [← hsdef]
        exact (readback_erasedEq_substFvars (by simp only [List.length_nil, hhi]; omega)
          (by simp only [List.length_nil, hhi]; exact (hds y hy).fvarsBelow)).symm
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

end Syn

end ConLeche.Model
