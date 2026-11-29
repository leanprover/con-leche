module

public import ConLeche.Model.Inductives.GenNodeTieRun
public import ConLeche.Verify.Inductives.PosKeyLeaves
import ConLeche.Model.Inductives.GenOutLive
import ConLeche.Model.Inductives.ContKeyS
import ConLeche.Model.Inductives.RunEnv
import ConLeche.Model.Inductives.BlockRecsS
import ConLeche.Model.Inductives.BlockOffS
import ConLeche.Model.Inductives.BlockFormersS
import ConLeche.Model.Inductives.BlockTablesS
import ConLeche.Model.Inductives.TargetClass
import ConLeche.Model.Capstone
import ConLeche.Model.RulesS.Sound
import ConLeche.Model.RulesS.IotaSound
import ConLeche.Verify.Inductives.NestScope
import ConLeche.Verify.Inductives.NestContInv
import ConLeche.Verify.Inductives.GenRecScoped
import ConLeche.Verify.InferLeaves
import ConLeche.Verify.InstLevels
import ConLeche.Verify.EnvExt
import ConLeche.Semantics.Inductives.BlockConsFind

public section

/-!
# The nodes' family fits at the run (task NOTERM, Gen bulk W12, sub-lane X2)

K.52 on values at every listed node (`NodeFamFitS`, `GenNodeTieRun.lean`): the frame rule typed
the key at every group member's family telescope (`familyKeyCheck`, the frame rule's `hkty`) at
the walk's environment; the certificates move to the constructors' environment
(`checkSpineAt_ext`, the key's parameters resolving there) and are sound at the constructors'
model at every valuation placing the key's leaves (`RulesS.certsF_sound`, `fitsS_of_peelFit`),
in particular at the node's TRUE valuation (`NodeKeyPlacedS`, the true valuation's placement).

* `stackLeaf_good` — every leaf a checked frame stack provides (`StackLeaf`, `StackOk`) has a
  resolving, bvar-closed annotation (by induction along the stack: a frame hole's type is its
  container's family telescope instantiated at its key, whose parameters' leaves are earlier
  leaves, resolving by their `familyKeyCheck` certificates, `Infer.rnf`);
* `genRun_baseLeaves` — the base case at the run: the canonical parameters' and the member
  holes' leaves;
* `genRun_nodeFamFit` — `NodeFamFitS` at the run, from the nodes' stack leaves (`NodeLeafOk`)
  and the true valuation's placement of their keys;
* `genRun_nodeFrameTie_placed` — the frame tie at the run (`genRun_nodeFrameTie` after
  `genRun_nodeKeyFit`) from the same two.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal BlockShape TargetMajor ClassGen
  GenRecRun NestCtx NestHole PosTree PosNodeOk PosD mkFEnv σ₀ ρ₀ pureOps)
open ConLeche.Verify (Res EnvExt StoredFacts res_inst res_instantiate1 res_forall)

universe w

/-! ## The stack's leaves resolve -/

section Syntax

/-- `instPisWith` keeps resolution. -/
theorem res_instPisWith {env : Env} :
    ∀ {as : List Expr} {e r : Expr}, (∀ a ∈ as, Res env a) → Res env e →
      ConLeche.instPisWith as e = some r → Res env r
  | [], e, r, _, he, h => by
    simp only [ConLeche.instPisWith, Option.some.injEq] at h
    subst h; exact he
  | a :: as, e, r, ha, he, h => by
    match e, he, h with
    | .forallE t b, he, h =>
      have h' : ConLeche.instPisWith as (b.instantiate1 a) = some r := h
      exact res_instPisWith (fun x hx => ha x (List.mem_cons_of_mem _ hx))
        (res_instantiate1 (ha a List.mem_cons_self) b 0 (res_forall.mp he).2) h'

/-- A bvar-closed expression by its bound. -/
theorem looseBVarsBounded_of_bvarB {e : Expr} (h : e.bvarB = 0) : e.looseBVarsBounded 0 = true :=
  Expr.looseBVarsBounded_iff.mpr (by rw [← Expr.bvarB_eq]; omega)

/-- A family key check counts its levels. -/
theorem familyKeyCheck_lvls {env : Env} {find? : Name → Option ConstantInfo} {d : Nat} {c : Name}
    {cv : ConstantVal} {caps : ConLeche.IndCaps} (hf : find? c = some (.indInfo cv caps))
    {us : List Level} {ds : List Expr}
    (h : ConLeche.familyKeyCheck (pureOps .verified) env find? d c us ds = .ok ()) :
    us.length = cv.levelParams.length := by
  unfold ConLeche.familyKeyCheck at h
  rw [hf] at h
  by_cases hne : us.length = cv.levelParams.length
  · exact hne
  simp [hne, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h

/-- **The frame rule's group typings**: every group member's instance type and family key
check. -/
theorem posD_frame_inst {ops : ConLeche.CheckerOps ConLeche.CheckM} {env : Env} {ctx : NestCtx}
    {prog : List NestHole} {us : List Level} {ds : List Expr} {grp : List (Name × Expr)}
    {ts : List PosTree} (h : PosD ops env ctx (.frame prog us ds grp) ts) :
    ∀ p ∈ grp, (∃ nI, ConLeche.nestInstType (m := ConLeche.CheckM) ctx ops env
        (ctx.hiAt prog.length) ⟨p.1, us, ds⟩ = .ok (nI, p.2)) ∧
      ConLeche.familyKeyCheck ops env ctx.find? (ctx.hiAt prog.length) p.1 us ds = .ok () := by
  cases h with
  | frame hne hhd hhdC hnd hinst hblk hgrp hctors hkty hwalk =>
    exact fun p hp => ⟨hinst p hp, hkty p hp⟩

/-- **Every leaf a checked frame stack provides has a resolving, bvar-closed annotation** (see
the module docstring), from the base case at the canonical parameters and member holes. -/
theorem stackLeaf_good {env : Env} (hS : StoredFacts env) {ctx : NestCtx}
    (hfind : ctx.find? = env.find?)
    (hbase : ∀ hs, ConLeche.nestHoles ctx = some hs → ∀ a ∈ ctx.params ++ hs,
      ∀ l ∈ a.fvarLeaves, Res env l.2 ∧ l.2.looseBVarsBounded 0 = true)
    {prog : List NestHole} (hok : ConLeche.StackOk (pureOps .verified) env ctx prog) :
    ∀ l, ConLeche.StackLeaf (pureOps .verified) env ctx prog l →
      Res env l.2 ∧ l.2.looseBVarsBounded 0 = true := by
  suffices H : ∀ n l, l.1 < ctx.hiAt 0 + n →
      ConLeche.StackLeaf (pureOps .verified) env ctx prog l →
      Res env l.2 ∧ l.2.looseBVarsBounded 0 = true from
    fun l hl => H (l.1 + 1) l (by omega) hl
  have hx : EnvExt env env := ⟨fun _ _ h => h, fun _ _ => rfl, hS⟩
  intro n
  induction n with
  | zero =>
    intro l hlt hl
    rcases hl with ⟨hs, hhs, a, ha, hla⟩ | ⟨j, hk, -, h1, -⟩
    · exact hbase hs hhs a ha l hla
    · omega
  | succ n ih =>
    intro l hlt hl
    rcases hl with ⟨hs, hhs, a, ha, hla⟩ | ⟨j, hk, hj, h1, nI, hnI⟩
    · exact hbase hs hhs a ha l hla
    obtain ⟨hb, -, hkey, hds⟩ := hok j hk hj
    have hdsL : ∀ x ∈ hk.key.ds, ∀ l' ∈ x.fvarLeaves,
        Res env l'.2 ∧ l'.2.looseBVarsBounded 0 = true := fun x hx' l' hl' =>
      ih l' (by have := (Expr.WScoped_leaves x (hds x hx').1 l' hl').1; omega)
        ((hds x hx').2.2 l' hl')
    obtain ⟨cvC, caps, tyC, hf, hfam, hF⟩ := ConLeche.nestInstType_inv hnI
    have hfE : env.find? hk.key.cname = some (.indInfo cvC caps) := by rw [← hfind]; exact hf
    have hwfc := hS.wf.consts _ (ConLeche.Env.find?_mem hfE)
    obtain ⟨tyC', hfam', hsp⟩ := familyKeyCheck_invS hf hkey
    rw [hfam] at hfam'
    obtain rfl : tyC = tyC' := Except.ok.inj hfam'
    have certs := checkSpineAt_certsS hsp
    have hdsR : ∀ a ∈ hk.key.ds, Res env a := fun a ha => by
      obtain ⟨ta, hta⟩ := CertsF.infer certs a ha
      exact res_of_rnf (Infer.rnf hta rfl) fun l hl => (hdsL a ha l hl).1
    have hRT : Res env (tyC.instantiateLevelParams cvC.levelParams hk.key.lvls) :=
      res_inst _ _ (familyTelescope_res hx hwfc.2.2.1 hfam)
    have hbT : tyC.looseBVarsBounded 0 = true :=
      ConLeche.familyTelescope_bounded
        (fun _ _ _ hw he => ConLeche.whnf_looseBVars hS.wf hw he) hfam hwfc.2.2.2.1
    exact ⟨res_instPisWith hdsR hRT hF.inst,
      ConLeche.looseBVarsBounded_instPisWith
        (fun x hx' => looseBVarsBounded_of_bvarB (hds x hx').2.1)
        (by rw [Expr.looseBVarsBounded_instantiateLevelParams]; exact hbT) hF.inst⟩

end Syntax

variable {V : Type w} [SetTheory V]

section Run

variable {env env₁ : Env} {block : List ConstantInfo} {p p₁ : BlockShape} {isRec : Bool}
  {sortsss : List (List (List Level))} {kinds : List (List (List ConLeche.NestFieldKind))}
  {nfs : List (List Expr)} {pos : ConLeche.NestState} {nb : Bool}
  {out : List (ConstantVal × TargetMajor × List Expr)}

omit [SetTheory V] in
/-- **The formers' types are closed.** -/
theorem blockFormers_scB
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps) :
    ∀ cv ∈ p₁.formers, ConLeche.ScB 0 cv.type := fun cv hcv => by
  obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hcv
  obtain ⟨c', hc', rfl⟩ := List.getElem_of_mem hms
  have hb : blkMem p₁ c' = p₁.members[c'] :=
    Option.some.inj ((blkMem_getElem? hc').symm.trans (List.getElem?_eq_getElem hc'))
  rw [← hb]
  exact ConLeche.ScB.of_closed (blockFormer_facts hInd hAt hlps hc').2.1
    (blockFormer_facts hInd hAt hlps hc').2.2.1 0

omit [SetTheory V] in
/-- **The formers' types resolve at the formers' environment.** -/
theorem blockFormers_res
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps) (hnd : p.memberNames.Nodup) :
    ∀ cv ∈ p₁.formers, Res env₁ cv.type := by
  intro cv hcv
  obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hcv
  obtain ⟨c', hc', rfl⟩ := List.getElem_of_mem hms
  have hb : blkMem p₁ c' = p₁.members[c'] :=
    Option.some.inj ((blkMem_getElem? hc').symm.trans (List.getElem?_eq_getElem hc'))
  rw [← hb]
  refine Expr.constsResolve_of_find (fun n hn => ?_) (blockFormer_facts hInd hAt hlps hc').1
  cases hc : p₁.memberNames.contains n with
  | true =>
    obtain ⟨c'', -, hf, -⟩ := blockInds_find_member hInd hAt
      (by obtain ⟨-, -, -, hnm, -, -⟩ := blockInds_keeps hInd; rw [hnm]; exact hnd) hc
    rw [hf]; rfl
  | false => rw [blockInds_find_off hInd hAt hc]; exact hn

omit [SetTheory V] in
/-- **The base leaves at the run**: the canonical parameters' and the member holes' leaves
resolve and are bvar-closed. -/
theorem genRun_baseLeaves {envC : Env}
    (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p₁ nb pos block out)
    (hg : ConLeche.ClassGenScoped R.g) (hT : ∀ cv ∈ p₁.formers, ConLeche.ScB 0 cv.type)
    (hR : ∀ cv ∈ p₁.formers, Res env₁ cv.type) :
    ∀ hs, ConLeche.nestHoles R.ctx = some hs → ∀ a ∈ R.ctx.params ++ hs,
      ∀ l ∈ a.fvarLeaves, Res env₁ l.2 ∧ l.2.looseBVarsBounded 0 = true := by
  obtain ⟨cv0, rest, h0, hop, hctx, -⟩ := ConLeche.genRun_ctx R
  have hparR : ∀ x ∈ R.ctx.params, Res env₁ x :=
    res_openPisAtFvars_fvs _ 0 (hR _ (List.mem_of_mem_head? h0)) hop
  have hpar : ∀ x ∈ R.ctx.params, ∀ l ∈ x.fvarLeaves,
      Res env₁ l.2 ∧ l.2.looseBVarsBounded 0 = true := by
    intro x hx l hl
    have hm := genRun_params_leaves R hT x hx l hl
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hm
    obtain ⟨ty, he, hty⟩ := hg.params i _ hi
    obtain ⟨-, rfl⟩ : l.1 = i ∧ l.2 = ty := by injection he with e1 e2; exact ⟨e1, e2⟩
    refine ⟨?_, hty.2⟩
    have := hparR _ hm
    simpa [Res, Expr.constsResolve] using this
  intro hs hhs a ha l hl
  rcases List.mem_append.mp ha with ha | ha
  · exact hpar a ha l hl
  obtain ⟨i, cv, ty, hcv, hinst, rfl⟩ := ConLeche.nestHoles_mem hhs a ha
  have hcvm : cv ∈ p₁.formers := by
    have : R.ctx.formers = p₁.formers := by rw [hctx]; rfl
    rw [this] at hcv; exact List.mem_of_getElem? hcv
  have hcl := ConLeche.ScB.closed (hT cv hcvm)
  simp only [Expr.fvarLeaves, List.mem_cons] at hl
  rcases hl with rfl | hl
  · refine ⟨res_instPisWith hparR (hR cv hcvm) hinst, ?_⟩
    refine ConLeche.looseBVarsBounded_instPisWith (fun x hx => ?_) hcl.2 hinst
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hx
    obtain ⟨ty', rfl, -⟩ := hg.params j _ hj
    rfl
  · rcases fvarLeaves_instPisWith hinst l hl with h | ⟨x, hx, h⟩
    · rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar hcl.1] at h; exact absurd h List.not_mem_nil
    · exact hpar x hx l h

/-- **THE NODES' FAMILY FITS AT THE RUN** (`NodeFamFitS`, K.52 on values, see the module
docstring), at every node list of walk nodes whose stack leaves are their stacks'
(`NodeLeafOk`) and whose keys' leaves the true valuation places (`NodeKeyPlacedS`). -/
theorem genRun_nodeFamFit (m : EnvModelS V env) (hoff : OffBase env m.M)
    (hcov : LfpCover m []) (hN : NatFacts env)
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    (hresM : ∀ ms ∈ p.members, ConLeche.reservedBasisNames.contains ms.cvT.name = false)
    (hnd : p.memberNames.Nodup)
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss)
    (hPos : ConLeche.PositivityRun (pureOps .verified) env₁ env₁.find? p₁ kinds nfs pos)
    (mC : EnvModelS V (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁))
    (hoffC : OffBase (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) mC.M)
    (hcovC : LfpCover mC [])
    (R : GenRecRun .verified (mkFEnv env₁) env₁
      (mkFEnv (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) p₁ nb pos block out)
    (ψ : Name → Nat) (xs : List V) {ns : List PosTree}
    (hok : ∀ t ∈ ns, PosNodeOk (pureOps .verified) env₁ R.ctx t)
    (hleaf : ∀ t ∈ ns, ConLeche.NodeLeafOk (pureOps .verified) env₁ R.ctx t)
    (hplace : ∀ t ∈ ns, NodeKeyPlacedS mC.M ψ t (nodeValS mC.M ψ R.ctx t.occ xs)) :
    NodeFamFitS (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) mC R.ctx ns ψ xs := by
  -- the formers' environment, its extension, the walk's context
  obtain ⟨m₁, -, -, -, -, -⟩ := blockFormers_dummy m hoff hcov hInd hAt hresM hnd
  have hg := blockGenScoped m₁.wf mC.wf hInd hAt hlps hCtors hPos R
  have hS₁ : StoredFacts env₁ := EnvModelS.storedFacts m₁ (natFacts_formers hN hInd hAt hresM)
  have hx : EnvExt env₁ (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) :=
    envExt_blockCtors hS₁ hCtors
  have hx₁ : EnvExt env₁ env₁ := ⟨fun _ _ h => h, fun _ _ => rfl, hS₁⟩
  obtain ⟨-, -, -, -, hctx, -⟩ := ConLeche.genRun_ctx R
  have hfindR : R.ctx.find? = env₁.find? := by rw [hctx]; rfl
  have hT := blockFormers_scB hInd hAt hlps
  have hbase := genRun_baseLeaves R hg hT (blockFormers_res hInd hAt hlps hnd)
  have hheads := genRun_heads hCtors
  have hfind : ∀ n cv caps, R.ctx.find? n = some (.indInfo cv caps) →
      (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁).find? n = some (.indInfo cv caps) := by
    intro n cv caps hf
    rw [hfindR] at hf
    rw [ConLeche.Semantics.consBlockCtors_find?_of_ne]
    · exact hf
    · intro g hg' hn
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hn
      rw [(hheads g hg' c hc).1] at hf
      exact nomatch hf
  intro t ht n hn cv caps tyC hfC hfamC
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hn
  have hfI₁ : env₁.find? q.1 = some (.indInfo cv caps) :=
    ConLeche.Semantics.consBlockCtors_find?_indInfo hfC
  have hfR : R.ctx.find? q.1 = some (.indInfo cv caps) := by rw [hfindR]; exact hfI₁
  obtain ⟨hfr, -, -, -, hdsS, hanc⟩ := hok t ht
  obtain ⟨⟨nI, hnI⟩, hkty⟩ := posD_frame_inst hfr q hq
  generalize hd : R.ctx.hiAt t.anc.length = d at hnI hkty
  -- the key at the formers' environment
  have hlv := familyKeyCheck_lvls hfR hkty
  obtain ⟨tyC₁, hfam₁, hsp₁⟩ := familyKeyCheck_invS hfR hkty
  have hr : Res env₁ cv.type := (hS₁.wf.consts _ (ConLeche.Env.find?_mem hfI₁)).2.2.1
  have hfamC' := (familyTelescope_ext hx caps hr).trans hfam₁
  rw [hfamC] at hfamC'
  obtain rfl : tyC = tyC₁ := Except.ok.inj hfamC'
  obtain ⟨cvI, capsI, tyI, hfI, hfamI, hFI⟩ := ConLeche.nestInstType_inv hnI
  rw [hfR] at hfI
  obtain ⟨rfl, rfl⟩ : cv = cvI ∧ caps = capsI := by simpa using hfI
  rw [hfam₁] at hfamI
  obtain rfl : tyC = tyI := Except.ok.inj hfamI
  -- the key's parameters: scoped, resolving
  have hdsW : ∀ a ∈ t.key.ds, Expr.WScoped d a ∧ a.looseBVarsBounded 0 = true := by
    intro a ha
    refine ⟨?_, looseBVarsBounded_of_bvarB (hdsS a ha).2⟩
    rw [← hd]
    rcases hanc with ⟨he, -⟩ | ⟨he, hw⟩
    · rw [he]; exact (hdsS a ha).1
    · rw [he]; exact (hw a ha).2
  have hgood : ∀ a ∈ t.key.ds, ∀ l ∈ a.fvarLeaves,
      Res env₁ l.2 ∧ l.2.looseBVarsBounded 0 = true := fun a ha l hl =>
    stackLeaf_good hS₁ hfindR hbase (hleaf t ht).1 l ((hleaf t ht).2 a ha l hl)
  have certs₁ := checkSpineAt_certsS hsp₁
  have hdsR : ∀ a ∈ t.key.ds, Res env₁ a := fun a ha => by
    obtain ⟨ta, hta⟩ := CertsF.infer certs₁ a ha
    exact res_of_rnf (Infer.rnf hta rfl) fun l hl => (hgood a ha l hl).1
  have hRT : Res env₁ (tyC.instantiateLevelParams cv.levelParams t.key.lvls) :=
    res_inst _ _ (familyTelescope_res hx₁ hr hfam₁)
  -- the key at the constructors' environment
  have hspC : ConLeche.checkSpineAt (pureOps .verified)
      (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) d
      (tyC.instantiateLevelParams cv.levelParams t.key.lvls) t.key.ds = .ok () :=
    (checkSpineAt_ext hx _ _ hRT hdsR).trans hsp₁
  have certsC := checkSpineAt_certsS hspC
  -- the member's recorded block
  obtain ⟨D, hD, hDn⟩ := posNodeOk_blk hcovC hfind (hok t ht)
  obtain ⟨mm, hmm, hmem⟩ := lfp_mem_names hcovC hD (hDn _ hn)
  have hfCm : (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁).find? (D.member mm) =
      some (.indInfo cv caps) := by rw [hmem]; exact hfC
  obtain ⟨-, -, hRd, -, -⟩ := mC.lfp_ok _ hD
  obtain ⟨cv', caps', hf', hlpsD, -⟩ := hRd _ hmm
  rw [hfCm] at hf'
  obtain ⟨rfl, -⟩ : cv = cv' ∧ caps = caps' := by simpa using hf'
  have hul : t.key.lvls.length = D.lps.length := by rw [hlv, hlpsD]
  obtain ⟨-, hcl, hbcl, -, hsem⟩ := familyInstS mC hoffC hD hmm hfCm hfamC hul ψ
  have hnl : (tyC.instantiateLevelParams cv.levelParams t.key.lvls).fvarLeaves = [] :=
    Expr.fvarLeaves_eq_nil_of_not_hasFvar hcl
  have hfrT : Frame d (tyC.instantiateLevelParams cv.levelParams t.key.lvls) :=
    ⟨ConLeche.Expr.WScoped.of_not_hasFvar hcl, hbcl, fun l hl => by
      rw [hnl] at hl; exact absurd hl List.not_mem_nil⟩
  -- the certificates on values, at the true valuation
  obtain ⟨-, hpeel⟩ := RulesS.certsF_sound mC (rulesInputsS_of mC hoffC ψ) certsC hfrT
    (fun a ha => ⟨(hdsW a ha).1, (hdsW a ha).2, fun l hl => (hgood a ha l hl).2⟩)
    (nodeValS mC.M ψ R.ctx t.occ xs) (fun l hl => by rw [hnl] at hl; exact absurd hl List.not_mem_nil)
    (hplace t ht) (hsem (nodeValS mC.M ψ R.ctx t.occ xs) ρ₀).1.1
  have hstrip : ((tyC.instantiateLevelParams cv.levelParams t.key.lvls).stripPis
      t.key.ds.length).isSome = true :=
    ConLeche.Expr.stripPis_instantiateLevelParams_isSome _ _ _ hFI.strip
  have hfitT := RulesS.fitsS_of_peelFit t.key.ds (fun a ha => (hdsW a ha).2) hstrip hpeel
  rw [RulesS.evalTele_fvar_irrel (nodeValS mC.M ψ R.ctx t.occ xs) σ₀ _ ρ₀ hcl] at hfitT
  exact hfitT

/-- **THE FRAME TIE AT THE RUN, from the true valuation's placement** (`genRun_nodeFrameTie`
after `genRun_nodeKeyFit` and `genRun_nodeFamFit`): at the run's classes, every fit of the
generator's prefix telescope, at every node list of walk nodes with their stacks' leaves
(`NodeLeafOk`), the list's facts (`NodeListFactsS`) and the keys placed at their true
valuations (`NodeKeyPlacedS`). -/
theorem genRun_nodeFrameTie_placed (m : EnvModelS V env) (hoff : OffBase env m.M)
    (hcov : LfpCover m []) (hN : NatFacts env)
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    (hresM : ∀ ms ∈ p.members, ConLeche.reservedBasisNames.contains ms.cvT.name = false)
    (hnd : p.memberNames.Nodup)
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss)
    (hPos : ConLeche.PositivityRun (pureOps .verified) env₁ env₁.find? p₁ kinds nfs pos)
    (mC : EnvModelS V (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁))
    (hagC : AgreeOn env m.M mC.M)
    (hoffC : OffBase (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) mC.M)
    (hcovC : LfpCover mC []) (DB : LfpDatumS V) {Dc : Nat → LfpDatumS V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal}
    (R : GenRecRun .verified (mkFEnv env₁) env₁
      (mkFEnv (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) p₁ nb pos block out)
    (h0 : 0 < out.length) (ψ : Name → Nat) {xs : List V}
    (hfit : FitsS (openTele mC.M ψ ρ₀ σ₀ 0 R.g.pre) xs) {ns : List PosTree}
    (hF : NodeListFactsS mC R.ctx ns)
    (hok : ∀ t ∈ ns, PosNodeOk (pureOps .verified) env₁ R.ctx t)
    (hleaf : ∀ t ∈ ns, ConLeche.NodeLeafOk (pureOps .verified) env₁ R.ctx t)
    (hplace : ∀ t ∈ ns, NodeKeyPlacedS mC.M ψ t (nodeValS mC.M ψ R.ctx t.occ xs)) :
    NodeFrameTieS (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) mC R.ctx p₁
      (p₁.formers.map ConstantVal.type)
      (genClsS mC.M ψ R.g R.rd DB Dc mc cvc) (fun c => R.g.cls.getD (genClsOf R.rd c) default)
      ns ψ xs out.length := by
  obtain ⟨m₁, -, -, -, -, -⟩ := blockFormers_dummy m hoff hcov hInd hAt hresM hnd
  have hg := blockGenScoped m₁.wf mC.wf hInd hAt hlps hCtors hPos R
  exact genRun_nodeFrameTie m hoff hInd hAt hlps hnd mC (blockCtors_ext hCtors) hagC hoffC R hg
    (blockFormers_scB hInd hAt hlps) h0 ψ hfit
    (genRun_nodeKeyFit m hoff hcov hN hInd hAt hlps hresM hnd hCtors hPos mC hoffC hcovC DB R ψ
      hfit hF (genRun_nodeFamFit m hoff hcov hN hInd hAt hlps hresM hnd hCtors hPos mC hoffC
        hcovC R ψ xs hok hleaf hplace))

end Run

end ConLeche.Model
