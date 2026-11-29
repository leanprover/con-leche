module

public import ConLeche.Model.Inductives.NodeMonoTyRun
public import ConLeche.Model.Inductives.GenRuleDecS
public import ConLeche.Verify.Inductives.PosKeyLeaves
import ConLeche.Model.Inductives.GenNodeFamFit
import ConLeche.Model.Inductives.GenOutLive
import ConLeche.Model.Inductives.ContKeyS
import ConLeche.Model.Inductives.GenWalkSynRun
import ConLeche.Model.Env.CanonCrestS
import ConLeche.Verify.Inductives.PosDerivInv
import ConLeche.Verify.Inductives.NestScope
import ConLeche.Verify.EnvExt

public section

/-!
# The derived nodes' resolution invariant (task NOTERM, Gen bulk X7)

What the derived nodes' walked-field reading (`GenWalkDerS`, `GenNodeLandDer.lean`) needs of
resolution, the analogue at a derived node of the root's (`rootCrest_res`, `posD_teleOut`,
`GenWalkSynRun.lean`): at the walk's environment `env₁`,

* `frameKey_res`, `posNode_res` — a walk node's key parameters and its group's types resolve
  (`Res`, hence `RNF`). Per node, from the node's own frame derivation: the frame rule typed the
  key at a group member's family telescope (`familyKeyCheck`), so each parameter is inferred
  (`Infer.rnf`: it resolves with its annotations forgotten), and its leaves are its stack's
  (`NodeLeafOk`), whose annotations resolve (`stackLeaf_good`); a group type is the member's
  family telescope (`familyTelescope_res`) instantiated at the key (`nestInstType`). No
  induction over the forest: seeds and walked nodes alike;
* `frameCrest_res` — a frame constructor's crest at the key and the frame's holes resolves (the
  stored constructor type's canonical crest, `nestCanonCrest_constsResolve`, the key's
  parameters and the group holes put in);
* `posD_res` — the walk keeps resolution: every walked normal form of a telescope whose subject
  resolves resolves (the `Res` part of `posD_teleOut`, without its scoping premises);
* `nodeFrameField_res` — the two at a node's frame: every walked field of every frame
  constructor resolves; `walkedPieces_rnf` reads a walked field's domains and indices off it
  (what `walkPieces_readL` takes);
* `genRun_nodeRes` — all of it at the run, for every node list of walk nodes
  (`genNodeList_forest`'s `PosNodeOk` and `NodeLeafOk`).
-/

namespace ConLeche.Model
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal BlockShape TargetMajor GenRecRun
  NestCtx NestHole NestFieldKind PosD PosJ PosTree PosNodeOk CheckM CheckerOps pureOps mkFEnv
  closeTelescope)
open ConLeche.Verify (Res EnvExt StoredFacts res_inst res_forall res_fvar res_open
  res_abstract1)

universe w

/-! ## Syntax -/

section Syntax

variable {env₁ : Env} {ctx : NestCtx}

/-- **A frame's key and group types resolve** (see the module docstring), the frame's stack
checked and the key's leaves the stack's. -/
theorem frameKey_res (hS : StoredFacts env₁) (hfind : ∀ n, ctx.find? n = env₁.find? n)
    (hbase : ∀ hs, ConLeche.nestHoles ctx = some hs → ∀ a ∈ ctx.params ++ hs,
      ∀ l ∈ a.fvarLeaves, Res env₁ l.2 ∧ l.2.looseBVarsBounded 0 = true)
    {prog : List NestHole} {us : List Level} {ds : List Expr} {grp : List (Name × Expr)}
    {ts : List PosTree} (hfr : PosD (pureOps .verified) env₁ ctx (.frame prog us ds grp) ts)
    (hst : ConLeche.StackOk (pureOps .verified) env₁ ctx prog)
    (hleaf : ∀ x ∈ ds, ∀ l ∈ x.fvarLeaves, ConLeche.StackLeaf (pureOps .verified) env₁ ctx prog l) :
    (∀ x ∈ ds, Res env₁ x) ∧ ∀ q ∈ grp, Res env₁ q.2 := by
  have hx : EnvExt env₁ env₁ := ⟨fun _ _ h => h, fun _ _ => rfl, hS⟩
  have hne : grp ≠ [] := by cases hfr with | frame hne => exact hne
  have hinst := posD_frame_inst hfr
  obtain ⟨⟨nI, hnI⟩, hkty⟩ := hinst _ (ConLeche.headD_mem_of_ne_nil hne)
  obtain ⟨cvC, caps, tyC, hf, -, -⟩ := ConLeche.nestInstType_inv hnI
  obtain ⟨_, -, hsp⟩ := familyKeyCheck_invS hf hkty
  have hdsR : ∀ a ∈ ds, Res env₁ a := fun a ha => by
    obtain ⟨ta, hta⟩ := CertsF.infer (checkSpineAt_certsS hsp) a ha
    exact res_of_rnf (Infer.rnf hta rfl) fun l hl =>
      (stackLeaf_good hS (funext hfind) hbase hst l (hleaf a ha l hl)).1
  refine ⟨hdsR, fun q hq => ?_⟩
  obtain ⟨⟨nI', hnI'⟩, -⟩ := hinst q hq
  obtain ⟨cvC', caps', tyC', hf', hfam', hF'⟩ := ConLeche.nestInstType_inv hnI'
  have hfE : env₁.find? q.1 = some (.indInfo cvC' caps') := by rw [← hfind]; exact hf'
  have hwfc := hS.wf.consts _ (ConLeche.Env.find?_mem hfE)
  exact res_instPisWith hdsR (res_inst _ _ (familyTelescope_res hx hwfc.2.2.1 hfam')) hF'.inst

/-- **A walk node's key and group types resolve** (`frameKey_res` at the node's frame). -/
theorem posNode_res (hS : StoredFacts env₁) (hfind : ∀ n, ctx.find? n = env₁.find? n)
    (hbase : ∀ hs, ConLeche.nestHoles ctx = some hs → ∀ a ∈ ctx.params ++ hs,
      ∀ l ∈ a.fvarLeaves, Res env₁ l.2 ∧ l.2.looseBVarsBounded 0 = true)
    {t : PosTree} (hok : PosNodeOk (pureOps .verified) env₁ ctx t)
    (hleaf : ConLeche.NodeLeafOk (pureOps .verified) env₁ ctx t) :
    (∀ x ∈ t.key.ds, Res env₁ x ∧ RNF env₁ x) ∧ ∀ q ∈ t.grp, Res env₁ q.2 := by
  obtain ⟨hds, hgrp⟩ := frameKey_res hS hfind hbase hok.1 hleaf.1 hleaf.2
  exact ⟨fun x hx => ⟨hds x hx, RNF.of_constsResolve (hds x hx)⟩, hgrp⟩

/-- **A frame constructor's crest resolves** at resolving key parameters and group types. -/
theorem frameCrest_res (hS : StoredFacts env₁) (hfind : ∀ n, ctx.find? n = env₁.find? n)
    {us : List Level} {ds : List Expr} {grp : List (Name × Expr)} {hi : Nat}
    (hds : ∀ x ∈ ds, Res env₁ x) (hgrp : ∀ q ∈ grp, Res env₁ q.2)
    {ctors : List (ConstantVal × Nat)}
    (hc : ConLeche.groupCtors ctx ds.length (grp.map (·.1)) = some ctors)
    {x : ConstantVal × Nat} (hx : x ∈ ctors) {crest : Expr}
    (hcr : ConLeche.nestCrest (grp.map (·.1)) us ds (ConLeche.grpHoles hi grp)
      (x.1.type.instantiateLevelParams x.1.levelParams us) = some crest) :
    Res env₁ crest := by
  obtain ⟨c, -, nP', L, hC, hxL⟩ := ConLeche.groupCtors_mem hc x hx
  obtain ⟨n, nPc, T, hfx⟩ := ConLeche.nestContainer_mem hC x hxL
  have hfE : env₁.find? n = some (.ctorInfo x.1 nPc x.2 T) := by rw [← hfind]; exact hfx
  have hty : Res env₁ x.1.type := (hS.wf.consts _ (ConLeche.Env.find?_mem hfE)).2.2.1
  unfold ConLeche.nestCrest at hcr
  obtain ⟨A, hA, rfl⟩ := Option.map_eq_some_iff.mp hcr
  refine constsResolve_replaceFVars (fun i y hy => ?_) A
    (nestCanonCrest_constsResolve (res_inst _ _ hty) hA)
  unfold ConLeche.nestKeyMap at hy
  split at hy
  · exact hds y (List.mem_of_getElem? hy)
  · simp only [ConLeche.grpHoles, List.getElem?_mapIdx, Option.map_eq_some_iff] at hy
    obtain ⟨q, hq, rfl⟩ := hy
    exact res_fvar.mpr (hgrp q (List.mem_of_getElem? hq))

/-- **The walk keeps resolution** (see the module docstring), the walk's whnf keeping it. -/
theorem posD_res {ops : CheckerOps CheckM} {env : Env}
    (hwr : ∀ d e w, ops.whnf env d e = .ok w → Res env e → Res env w) :
    ∀ {J : PosJ} {ts : List PosTree}, PosD ops env ctx J ts → match J with
      | .field _ _ _ e _ nd => Res env e → Res env nd
      | .tele _ _ _ _ cur _ nds res => Res env cur → Res env res ∧ ∀ nd ∈ nds, Res env nd
      | _ => True := by
  intro J ts h
  induction h with
  | @const prog dep kb e w hw hocc =>
    intro he
    split
    · exact hwr _ _ _ hw he
    · exact he
  | @pi prog dep kb e a b k nb ts hw hocc ha hb ihb =>
    intro he
    obtain ⟨haR, hbR⟩ := res_forall.mp (hwr _ _ _ hw he)
    exact res_forall.mpr ⟨haR, res_abstract1 dep nb 0 (ihb (res_open haR hbR))⟩
  | @hole prog dep kb e w i ty hw => exact hwr _ _ _ hw
  | @frameHole prog dep kb e w i ty h hw => exact hwr _ _ _ hw
  | @contNew prog dep kb e w n us L nPc nI cty grp ts hw => exact hwr _ _ _ hw
  | @contHit prog dep kb e w n us L nPc nI cty grp ts hw => exact hwr _ _ _ hw
  | teleNil => exact fun h => ⟨h, fun _ hx => nomatch hx⟩
  | @teleCons prog base nF j a b k nd ks nds res ts ts' ha hb' iha ihb =>
    intro hc
    obtain ⟨haR, hbR⟩ := res_forall.mp hc
    obtain ⟨hres, hnds⟩ := ihb (res_open haR hbR)
    refine ⟨hres, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact iha haR
    · exact hnds x hx
  | _ => trivial

/-- **A walked field's domains and indices** (the pieces `walkPieces_readL` reads): a resolving
normal form closing a telescope over a leaf has its domains and the leaf's arguments resolving
with their annotations forgotten. -/
theorem walkedPieces_rnf {env : Env} {bs : List Expr} {d : Nat} {w : Expr}
    (h : RNF env (closeTelescope bs d w)) :
    (∀ x ∈ bs, RNF env x) ∧ ∀ x ∈ w.getAppArgs, RNF env x := by
  obtain ⟨hbs, hw⟩ := RNF.closeTelescope bs d w h
  exact ⟨hbs, ((RNF.mkAppN _ _).mp (by rw [Expr.mkAppN_getApp]; exact hw)).2⟩

/-- **Every walked field at a walk node's frame resolves** (see the module docstring): at every
constructor of the node's group and every derivation of its telescope at the node's frame, the
crest, the result and every walked normal form resolve. -/
theorem nodeFrameField_res (hS : StoredFacts env₁) (hfind : ∀ n, ctx.find? n = env₁.find? n)
    (hbase : ∀ hs, ConLeche.nestHoles ctx = some hs → ∀ a ∈ ctx.params ++ hs,
      ∀ l ∈ a.fvarLeaves, Res env₁ l.2 ∧ l.2.looseBVarsBounded 0 = true)
    {t : PosTree} (hok : PosNodeOk (pureOps .verified) env₁ ctx t)
    (hleaf : ConLeche.NodeLeafOk (pureOps .verified) env₁ ctx t)
    {ctors : List (ConstantVal × Nat)}
    (hc : ConLeche.groupCtors ctx t.key.ds.length (t.grp.map (·.1)) = some ctors)
    {x : ConstantVal × Nat} (hx : x ∈ ctors) {crest : Expr} {ks : List NestFieldKind}
    {nds : List Expr} {cur : Expr} {ts' : List PosTree}
    (hcr : ConLeche.nestCrest (t.grp.map (·.1)) t.key.lvls t.key.ds
      (ConLeche.grpHoles (ctx.hiAt t.anc.length) t.grp)
      (x.1.type.instantiateLevelParams x.1.levelParams t.key.lvls) = some crest)
    (htele : PosD (pureOps .verified) env₁ ctx
      (.tele ((ConLeche.grpNews t.key.lvls t.key.ds (ctx.hiAt t.anc.length) t.grp).reverse ++
        t.anc) (ctx.hiAt t.anc.length + t.grp.length) x.2 0 crest ks nds cur) ts') :
    Res env₁ crest ∧ Res env₁ cur ∧ ∀ nd ∈ nds, Res env₁ nd ∧ RNF env₁ nd := by
  have hx₁ : EnvExt env₁ env₁ := ⟨fun _ _ h => h, fun _ _ => rfl, hS⟩
  have hwr : ∀ d e w, (pureOps .verified).whnf env₁ d e = .ok w → Res env₁ e → Res env₁ w :=
    fun d e w hw he => ((ConLeche.Verify.knot_ext .verified hx₁ false).whnf d he).2 w hw
  obtain ⟨hds, hgrp⟩ := frameKey_res hS hfind hbase hok.1 hleaf.1 hleaf.2
  have hcrR := frameCrest_res hS hfind hds hgrp hc hx hcr
  obtain ⟨hcur, hnds⟩ := posD_res hwr htele hcrR
  exact ⟨hcrR, hcur, fun nd hnd => ⟨hnds nd hnd, RNF.of_constsResolve (hnds nd hnd)⟩⟩

end Syntax

/-! ## At the run -/

section Run

variable {V : Type w} [SetTheory V]
variable {env env₁ : Env} {block : List ConstantInfo} {p p₁ : BlockShape} {isRec : Bool}
  {sortsss : List (List (List Level))} {kinds : List (List (List NestFieldKind))}
  {nfs : List (List Expr)} {pos : ConLeche.NestState} {nb : Bool}
  {out : List (ConstantVal × TargetMajor × List Expr)}

/-- **THE RESOLUTION INVARIANT AT THE RUN** (see the module docstring): at every node list of
walk nodes of the run's context whose key leaves are their stacks' (`genNodeList_forest`'s
`PosNodeOk` and `NodeLeafOk`), every node's key parameters and group types resolve at the
formers' environment, and so do the crest, the result and every walked normal form of every
constructor telescope derived at the node's frame. -/
theorem genRun_nodeRes (hN : NatFacts env)
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    (hresM : ∀ ms ∈ p.members, ConLeche.reservedBasisNames.contains ms.cvT.name = false)
    (hnd : p.memberNames.Nodup)
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss)
    (hPos : ConLeche.PositivityRun (pureOps .verified) env₁ env₁.find? p₁ kinds nfs pos)
    (mC : EnvModelS V (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁))
    (m₁ : EnvModelS V env₁)
    (R : GenRecRun .verified (mkFEnv env₁) env₁
      (mkFEnv (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) p₁ nb pos block out)
    {ns : List PosTree} (hok : ∀ t ∈ ns, PosNodeOk (pureOps .verified) env₁ R.ctx t)
    (hleaf : ∀ t ∈ ns, ConLeche.NodeLeafOk (pureOps .verified) env₁ R.ctx t) :
    ∀ t ∈ ns, ((∀ x ∈ t.key.ds, Res env₁ x ∧ RNF env₁ x) ∧ ∀ q ∈ t.grp, Res env₁ q.2) ∧
      ∀ (ctors : List (ConstantVal × Nat)),
        ConLeche.groupCtors R.ctx t.key.ds.length (t.grp.map (·.1)) = some ctors →
      ∀ x ∈ ctors, ∀ (crest : Expr) (ks : List NestFieldKind) (nds : List Expr) (cur : Expr)
        (ts' : List PosTree),
        ConLeche.nestCrest (t.grp.map (·.1)) t.key.lvls t.key.ds
          (ConLeche.grpHoles (R.ctx.hiAt t.anc.length) t.grp)
          (x.1.type.instantiateLevelParams x.1.levelParams t.key.lvls) = some crest →
        PosD (pureOps .verified) env₁ R.ctx
          (.tele ((ConLeche.grpNews t.key.lvls t.key.ds (R.ctx.hiAt t.anc.length) t.grp).reverse ++
            t.anc) (R.ctx.hiAt t.anc.length + t.grp.length) x.2 0 crest ks nds cur) ts' →
        Res env₁ crest ∧ Res env₁ cur ∧ ∀ nd ∈ nds, Res env₁ nd ∧ RNF env₁ nd := by
  obtain ⟨-, hS₁, hfind, -, -, hbase⟩ :=
    genRun_walkFacts hN hInd hAt hlps hresM hnd hCtors hPos mC m₁ R
  intro t ht
  exact ⟨posNode_res hS₁ hfind hbase (hok t ht) (hleaf t ht),
    fun ctors hc x hx crest ks nds cur ts' hcr htele =>
      nodeFrameField_res hS₁ hfind hbase (hok t ht) (hleaf t ht) hc hx hcr htele⟩

end Run

end ConLeche.Model
