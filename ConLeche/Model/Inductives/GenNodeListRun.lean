module

public import ConLeche.Model.Inductives.GenNodeList
public import ConLeche.Model.Inductives.BlockCtorsStageS
import ConLeche.Model.Inductives.BlockAccS
public import ConLeche.Model.Inductives.TargetDefeqTie
import ConLeche.Model.Capstone
import ConLeche.Model.Inductives.BlockRecsS
import ConLeche.Verify.Inductives.GenNodeFacts
import ConLeche.Verify.Extend.Inversions
import ConLeche.Semantics.Inductives.BlockConsFind

public section

/-!
# The generated stage's node list at the block install, its static facts (task NOTERM, Gen bulk
W6)

At the block situation of `GenOpenS` (`BlockStepS.lean`), the positivity walk's node list that
`GenNodeListBlkS` (`GenIndRun.lean`) asks for, with the facts that do not depend on the level
assignment or the prefix:

* `genRun_heads` — the constructors' install conses fresh names whose heads are members (the
  `hheads` of `genOutsideClass_reachedNode`), from the constructors' run;
* `genRun_reachedNodes` — every outside class's node: reached in a derivation forest of the walk
  (so `PosNodeOk` with a scoped stack, `PosTree.forest_progScB_roots`), matching the class
  (`NodeMajor`);
* `posNodeOk_blk` — a node's group lies in one recorded block (the frame rule's group is the
  head's `IndCaps.all`, which is a recorded block's names, `LfpCover`); its names share their
  level parameters (`LfpReadsS`);
* `genNodeList_static` — THE NODE LIST: one reached node per outside class, its
  `NodeListFactsS` and the coverage in a form free of `ψ` and the prefix (`NodeListCoverS` at
  every class data and prefix, `genNodeListCover`);
* `nodeFrameTieS_keyFit` — the frame tie (`NodeFrameTieS`) from the read-back key's fit
  (`NodeKeyFitS`, open) and `nodeFrameTieS_of`'s syntactic premises, the claims by `checkSound`
  and the class's half of the shared telescope by its liveness.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal BlockShape TargetMajor ClassGen
  ClassRead GenRecRun NestCtx NestKey NestFieldKind PosTree PosNodeOk PosD pureOps mkFEnv ρ₀)

universe w

/-! ## Forests -/

theorem PosTree.nodes_kidS : ∀ (n : Nat) (r : PosTree), r.height ≤ n → ∀ {t k : PosTree},
    t ∈ r.nodes → k ∈ t.kids → k ∈ r.nodes
  | 0, r, hh, _, _, _, _ => by
    cases r with
    | node occ anc key grp kids => simp [PosTree.height] at hh
  | n + 1, r, hh, t, k, ht, hk => by
    rcases PosTree.mem_nodes.mp ht with rfl | ht
    · exact PosTree.mem_nodes.mpr (Or.inr (PosTree.mem_forest_of_mem hk))
    · obtain ⟨r', hr', htr'⟩ := PosTree.mem_forest_iff.mp ht
      have := PosTree.height_kid hr'
      have h' := PosTree.nodes_kidS n r' (by omega) htr' hk
      exact PosTree.mem_nodes.mpr (Or.inr (PosTree.mem_forest_iff.mpr ⟨r', hr', h'⟩))

/-- A reached node is a node of the forest. -/
theorem PosTree.mem_forest_of_reachedS {ts : List PosTree} {t : PosTree}
    (h : PosTree.Reached ts t) : t ∈ PosTree.forest ts := by
  induction h with
  | root hr => exact PosTree.mem_forest_of_mem hr
  | kid _ hk ih =>
    obtain ⟨r, hr, htr⟩ := PosTree.mem_forest_iff.mp ih
    exact PosTree.mem_forest_iff.mpr ⟨r, hr, PosTree.nodes_kidS r.height r (Nat.le_refl _) htr hk⟩

/-! ## The run's model-free facts -/

section Run

variable {env env₁ : Env} {block : List ConstantInfo} {p p₁ : BlockShape} {isRec : Bool}
  {sortsss : List (List (List Level))} {kinds : List (List (List NestFieldKind))}
  {nfs : List (List Expr)} {pos : ConLeche.NestState} {nb : Bool}
  {out : List (ConstantVal × TargetMajor × List Expr)}

/-- **The constructors' install conses fresh names headed by members.** -/
theorem genRun_heads
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss) :
    ∀ g ∈ p₁.ctorGroups, ∀ c ∈ g.2, env₁.find? c.1.name = none ∧
      ∀ C, (ctorEntry C (.ctorInfo c.1 p₁.nP c.2 g.1)).isSome = true → C ∈ p₁.memberNames := by
  intro g hg ctor hctor
  simp only [BlockShape.ctorGroups, List.mem_map] at hg
  obtain ⟨ms, hms, rfl⟩ := hg
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hms
  have hbm : blkMem p₁ i = p₁.members[i] := by
    simp [blkMem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hctor
  have hj' : j < (blkMem p₁ i).ctors.length := by rw [hbm]; exact hj
  have hbc : blkCtor p₁ i j = p₁.members[i].ctors[j] := by
    simp [blkCtor, hbm, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  have hik : i < p₁.k := hi
  obtain ⟨hcc, ⟨bs, es, hst⟩, -⟩ := ctorRun_at hCtors hik hj'
  rw [hbc] at hcc hst
  refine ⟨(ConLeche.checkConstantVal_inv hcc).1, fun C hC => ?_⟩
  simp only [ctorEntry, hst, ConLeche.Expr.getAppFn_mkAppN] at hC
  have hCn : p₁.memberNames.getD i .anonymous = C := by
    simpa [Expr.getAppFn, List.getD_eq_getElem?_getD] using hC
  rw [← hCn]
  have hil : i < p₁.memberNames.length := by simp [BlockShape.memberNames]; exact hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil, Option.getD_some]
  exact List.getElem_mem _

/-- **The run's recursor majors are the classes'.** -/
theorem genOut_major_eq {envC : Env}
    (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p₁ nb pos block out) {c : Nat}
    (hc : c < out.length) :
    (out.getD c default).2.1 = R.g.cls.getD (genClsOf R.rd c) default := by
  obtain ⟨-, cls, cvG, rhss, M₀, nfs', -, hcls, -, -, hMs, ho, -⟩ := genOut_cls R hc
  have hg : genClsOf R.rd c = cls := by simp [genClsOf, List.getD_eq_getElem?_getD, hcls]
  have hMs' : R.g.cls[cls]? = some { M₀ with nfs := nfs' } := hMs
  simp [List.getD_eq_getElem?_getD, ho, hg, hMs']

/-- **Every outside class's node**, at the block install: reached in a derivation forest of the
walk, so a node with a scoped stack, matching the class. -/
theorem genRun_reachedNodes (hwf₁ : ConLeche.EnvWF env₁)
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    (hClps : ∀ c ∈ p.allCtors, c.1.levelParams = p.lps)
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss)
    (hPos : ConLeche.PositivityRun (pureOps .verified) env₁ env₁.find? p₁ kinds nfs pos)
    (R : GenRecRun .verified (mkFEnv env₁) env₁
      (mkFEnv (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) p₁ nb pos block out) :
    R.ctx.find? = env₁.find? ∧
    ∀ c, c < out.length → (R.g.cls.getD (genClsOf R.rd c) default).member = none →
      ∃ t, PosNodeOk (pureOps .verified) env₁ R.ctx t ∧ ConLeche.ProgScB R.ctx t.occ ∧
        NodeMajor (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) p₁
          (p₁.formers.map (·.type)) R.ctx (R.g.cls.getD (genClsOf R.rd c) default) t := by
  have hrun := rootRunS_of hwf₁ hInd hAt hlps hClps hCtors hPos
  have hT : ∀ cv ∈ p₁.formers, cv.type.hasFvar = false := by
    intro cv hcv
    simp only [BlockShape.formers, List.mem_map] at hcv
    obtain ⟨ms, hms, rfl⟩ := hcv
    exact hrun.formerFvar ms hms
  have hcl : ∀ (c : Nat) (cs : List (ConstantVal × Nat)), p₁.memberCtors[c]? = some cs →
      ∀ (j : Nat) (ctor : ConstantVal × Nat), cs[j]? = some ctor → ctor.1.type.hasFvar = false := by
    intro c cs hc j ctor hj
    obtain ⟨hck, rfl⟩ := memberCtors_getElem? hc
    have hjl := (List.getElem?_eq_some_iff.mp hj).1
    rw [blkCtor_getElem? hjl] at hj
    obtain rfl := Option.some.inj hj
    exact hrun.ctorFvar c hck j hjl
  have hlpsC : ∀ (c : Nat) (cs : List (ConstantVal × Nat)), p₁.memberCtors[c]? = some cs →
      ∀ ctor ∈ cs, ctor.1.levelParams = p₁.lps := by
    intro c cs hc ctor hmem
    obtain ⟨hck, rfl⟩ := memberCtors_getElem? hc
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hmem
    have hjl := (List.getElem?_eq_some_iff.mp hj).1
    rw [blkCtor_getElem? hjl] at hj
    obtain rfl := Option.some.inj hj
    exact hrun.ctorLps c hck j hjl
  obtain ⟨cvTa0, fvsP, rest, holes, -, -, -, hctx, -, hall⟩ :=
    genOutsideClass_reachedNode hwf₁ hPos R rfl (genRun_heads hCtors) rfl hT hcl hlpsC
  refine ⟨by rw [hctx]; rfl, fun c hc hm => ?_⟩
  have hMeq := genOut_major_eq R hc
  rw [← hMeq] at hm ⊢
  obtain ⟨ts, hS, -, t, hR, hok, hNM⟩ := hall c hc hm
  have hroots : (∀ r ∈ ts, r.occ = []) ∧
      ∀ u ∈ PosTree.forest ts,
        PosNodeOk (pureOps .verified) env₁ (p₁.nestCtx fvsP env₁.find?) u := by
    rcases hS with ⟨m0, cs0, j0, ctor0, crest0, ks0, -, -, -, hd⟩ | ⟨key, hd⟩
    · exact ConLeche.memberCtorD_nodes hd
    · exact ConLeche.seedD_nodes hd
  have hsc := PosTree.forest_progScB_roots hroots.1 hroots.2 t (PosTree.mem_forest_of_reachedS hR)
  rw [hctx]
  exact ⟨t, hok, hsc, hNM⟩

end Run

/-! ## A node's group lies in one recorded block -/

variable {V : Type w} [SetTheory V]

/-- **The frame rule's group is its head's block.** -/
theorem posD_frame_grp {ops : ConLeche.CheckerOps ConLeche.CheckM} {env : Env} {ctx : NestCtx}
    {prog : List ConLeche.NestHole} {us : List Level} {ds : List Expr} {grp : List (Name × Expr)}
    {ts : List PosTree} (h : PosD ops env ctx (.frame prog us ds grp) ts) :
    ∃ cv caps, ctx.find? (grp.headD default).1 = some (.indInfo cv caps) ∧
      (grp.headD default).1 ∉ ctx.names ∧ (grp.headD default).1 ≠ ConLeche.quotName ∧
      ∀ n ∈ grp.map (·.1), n = (grp.headD default).1 ∨ n ∈ caps.all := by
  cases h with
  | frame hne hhd hhdC hnd hinst hblk hgrp hctors hkty hwalk =>
    obtain ⟨L, hL⟩ := hhdC
    unfold ConLeche.nestContainer at hL
    split at hL
    · rename_i cv caps hf
      refine ⟨cv, caps, hf, fun hm => by
        have h1 := List.contains_iff_mem.mpr hm; rw [hhd.1] at h1; exact Bool.false_ne_true h1,
        hhd.2,
        fun n hn => ?_⟩
      rw [hgrp] at hn
      rcases List.mem_cons.mp hn with h | h
      · exact Or.inl h
      · refine Or.inr ?_
        simp only [ConLeche.nestFrameMates, ConLeche.nestBlockOf, hf, List.mem_filter] at h
        exact List.mem_eraseDups.mp h.1
    · exact nomatch hL

/-- **A node's group lies in one recorded block** (`posD_frame_grp`: the group is its head's
`IndCaps.all`, which `LfpCover` records), the walk context's inductives being the model's. -/
theorem posNodeOk_blk {envC env : Env} {mC : EnvModelS V envC} (hcov : LfpCover mC [])
    {ops : ConLeche.CheckerOps ConLeche.CheckM} {ctx : NestCtx}
    (hfind : ∀ n cv caps, ctx.find? n = some (.indInfo cv caps) →
      envC.find? n = some (.indInfo cv caps))
    {t : PosTree} (hok : PosNodeOk ops env ctx t) :
    ∃ D ∈ mC.lfpBlocks, ∀ n ∈ t.grp.map (·.1), n ∈ D.names := by
  obtain ⟨cv, caps, hf, -, hq, hall⟩ := posD_frame_grp hok.1
  have hfC := hfind _ _ _ hf
  obtain ⟨D, hD, hmem⟩ := lfp_cover_mem hcov hfC List.not_mem_nil hq
  have hDn := lfp_names_all hcov hD hmem hfC
  refine ⟨D, hD, fun n hn => ?_⟩
  rcases hall n hn with rfl | h
  · exact hmem
  · rw [hDn]; exact h

/-- **One recorded block's names share their level parameters** (`LfpReadsS`). -/
theorem lpsOf_blk {envC : Env} {mC : EnvModelS V envC} {ex : List Name} (hcov : LfpCover mC ex)
    {D : LfpDatumS V} (hD : D ∈ mC.lfpBlocks) {n : Name} (hn : n ∈ D.names) :
    lpsOf envC n = D.lps := by
  obtain ⟨mm, hmm, rfl⟩ := lfp_mem_names hcov hD hn
  obtain ⟨cv, caps, hf, hl, -⟩ := (mC.lfp_ok D hD).2.2.1 mm hmm
  simp only [lpsOf, hf]
  exact hl

/-! ## The node list -/

section List

variable {env env₁ : Env} {block : List ConstantInfo} {p p₁ : BlockShape} {isRec : Bool}
  {sortsss : List (List (List Level))} {kinds : List (List (List NestFieldKind))}
  {nfs : List (List Expr)} {pos : ConLeche.NestState} {nb : Bool}
  {out : List (ConstantVal × TargetMajor × List Expr)}

/-- **THE NODE LIST at the block install** (see the module docstring): one reached node per
outside class, every node a node of the walk with its static facts, and every outside class
matching a listed node. -/
theorem genNodeList_static (hwf₁ : ConLeche.EnvWF env₁)
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    (hClps : ∀ c ∈ p.allCtors, c.1.levelParams = p.lps)
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss)
    (hPos : ConLeche.PositivityRun (pureOps .verified) env₁ env₁.find? p₁ kinds nfs pos)
    (mC : EnvModelS V (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁))
    (hcovC : LfpCover mC [])
    (R : GenRecRun .verified (mkFEnv env₁) env₁
      (mkFEnv (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) p₁ nb pos block out)
    (hg : ConLeche.ClassGenScoped R.g) :
    ∃ ns : List PosTree,
      (∀ t ∈ ns, PosNodeOk (pureOps .verified) env₁ R.ctx t) ∧
      NodeListFactsS mC R.ctx ns ∧
      ∀ c, c < out.length → (R.g.cls.getD (genClsOf R.rd c) default).member = none →
        ∃ t ∈ ns, NodeMajor (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) p₁
          (p₁.formers.map (·.type)) R.ctx (R.g.cls.getD (genClsOf R.rd c) default) t := by
  classical
  obtain ⟨hfindR, hall⟩ := genRun_reachedNodes hwf₁ hInd hAt hlps hClps hCtors hPos R
  -- the walk's inductives are the constructors' environment's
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
  -- one node per outside class
  have hex : ∀ c, ∃ t : PosTree, c < out.length →
      (R.g.cls.getD (genClsOf R.rd c) default).member = none →
      PosNodeOk (pureOps .verified) env₁ R.ctx t ∧ ConLeche.ProgScB R.ctx t.occ ∧
        NodeMajor (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) p₁
          (p₁.formers.map (·.type)) R.ctx (R.g.cls.getD (genClsOf R.rd c) default) t := by
    intro c
    by_cases h : c < out.length ∧ (R.g.cls.getD (genClsOf R.rd c) default).member = none
    · obtain ⟨t, ht⟩ := hall c h.1 h.2
      exact ⟨t, fun _ _ => ht⟩
    · exact ⟨default, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  obtain ⟨tOf, htOf⟩ := Classical.axiomOfChoice hex
  let ns := ((List.range out.length).filter
    fun c => (R.g.cls.getD (genClsOf R.rd c) default).member.isNone).map tOf
  have hmem : ∀ t ∈ ns, PosNodeOk (pureOps .verified) env₁ R.ctx t ∧
      ConLeche.ProgScB R.ctx t.occ := by
    intro t ht
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
    obtain ⟨hcl, hcn⟩ := List.mem_filter.mp hc
    obtain ⟨h1, h2, -⟩ := htOf c (List.mem_range.mp hcl) (Option.isNone_iff_eq_none.mp hcn)
    exact ⟨h1, h2⟩
  refine ⟨ns, fun t ht => (hmem t ht).1, ?_, fun c hc hm => ⟨tOf c, ?_, (htOf c hc hm).2.2⟩⟩
  · refine
      { blk := fun t ht n hn => ?_
        lps := fun t ht n hn => ?_
        par := R.ctx_params_scb hg
        sc := fun t ht => (hmem t ht).2 }
    · obtain ⟨D, hD, hDn⟩ := posNodeOk_blk hcovC hfind (hmem t ht).1
      exact ⟨D, hD, hDn _ (hmem t ht).1.2.1, hDn n hn⟩
    · obtain ⟨D, hD, hDn⟩ := posNodeOk_blk hcovC hfind (hmem t ht).1
      rw [lpsOf_blk hcovC hD (hDn _ (hmem t ht).1.2.1), lpsOf_blk hcovC hD (hDn n hn)]
  · exact List.mem_map_of_mem
      (List.mem_filter.mpr ⟨List.mem_range.mpr hc, Option.isNone_iff_eq_none.mpr hm⟩)

/-- **The coverage at every class data and prefix** (`NodeListCoverS` does not read them). -/
theorem genNodeListCover {envC : Env} {ctx : NestCtx} {p : BlockShape} {formerTys : List Expr}
    {C : TgtClsS V} {Mj : Nat → TargetMajor} {ns : List PosTree} {K : Nat}
    (h : ∀ c, c < K → (Mj c).member = none → ∃ t ∈ ns, NodeMajor envC p formerTys ctx (Mj c) t)
    (xs : List V) : NodeListCoverS envC ctx p formerTys C Mj ns xs K :=
  nodeListCoverS_of_reached h

end List

/-! ## The frame tie, up to the read-back key's fit -/

section Tie

variable {envC : Env} {mC : EnvModelS V envC} {ctx : NestCtx} {p : BlockShape}
  {formerTys : List Expr} {ψ : Name → Nat} {DB : LfpDatumS V} {nP : Nat} {memTgt : Nat → Nat}
  {Mj : Nat → TargetMajor} {Dc : Nat → LfpDatumS V} {mc : Nat → Nat} {cvc : Nat → ConstantVal}
  {G : Nat → List V → Prop} {ns : List PosTree} {xs : List V} {K : Nat}

/-- **The read-back key fits a telescope of types the class's parameters fit** (the frame
tie's open half, `nodeFrameTieS_of`'s `hfit`): at a live outside class matching a listed node,
some telescope of types — the class's family telescope at the class's levels — is fit by the
class's parameters and by the node's key read back (`nodeRb`, the holes the members applied),
both read at the prefix.  This is K.52 (the frame rule's `familyKeyCheck`, `keyCerts_fit`) moved
from the walk's frame valuation to the read-back at the constructors' model.  (Stated with a
telescope of the class's own choosing: the recorded block's parameter telescope carries no
`TeleTy` law, the family telescope does, `teleTy_of_WD`.) -/
@[expose] def NodeKeyFitS (envC : Env) (mC : EnvModelS V envC) (ctx : NestCtx) (p : BlockShape)
    (formerTys : List Expr) (C : TgtClsS V) (Mj : Nat → TargetMajor) (ns : List PosTree)
    (ψ : Name → Nat) (xs : List V) (K : Nat) : Prop :=
  ∀ c, c < K → ∀ t ∈ ns, NodeMajor envC p formerTys ctx (Mj c) t → C.Live xs c →
    ∃ (n : Nat) (T : ConLeche.SetTheory.Tower.TeleS V n), TeleTy T ∧
      FitsS T ((Mj c).ds.map (eval mC.M ψ (prefixVal xs) ρ₀)) ∧
      FitsS T ((t.key.ds.map (nodeRb ctx t.occ)).map (eval mC.M ψ (prefixVal xs) ρ₀))

/-- **The frame tie from the read-back key's fit** (`nodeFrameTieS_of`: the claims by
`checkSound`). -/
theorem nodeFrameTieS_keyFit (hoffC : OffBase envC mC.M)
    (hpre : ∀ c, c < K →
      (tgtClsOf mC.M ψ DB nP memTgt Mj Dc mc cvc G).Live xs c →
      (∀ (i : Nat) (x : Expr), (Mj c).pfvs[i]? = some x →
        ∃ ty, x = .fvar i ty ∧ ConLeche.ScB i ty) ∧
      (∀ x ∈ (Mj c).pfvs, Expr.LeavesBounded x) ∧
      ∀ x ∈ (Mj c).pfvs, FvarsOk mC.M ψ (prefixVal xs) x)
    (hholes : ∃ hv : List V,
      (∀ t, t < formerTys.length →
        (formerTys.getD t default).hasFvar = false ∧
        (formerTys.getD t default).looseBVarsBounded 0 = true ∧
        hv.getD t empty ∈ˢ eval mC.M ψ σ₀ ρ₀ (formerTys.getD t default) ∧
        WellDenotedTy mC.M ψ σ₀ ρ₀ (formerTys.getD t default)) ∧
      ∀ (n : Name) (t : Nat), p.memberNames.findIdx? (· == n) = some t →
        t < formerTys.length →
          hv.getD t empty = mC.M n ((p.lps.map Level.param).map (Level.eval ψ)))
    (hkey : NodeKeyFitS envC mC ctx p formerTys (tgtClsOf mC.M ψ DB nP memTgt Mj Dc mc cvc G) Mj
      ns ψ xs K) :
    NodeFrameTieS envC mC ctx p formerTys (tgtClsOf mC.M ψ DB nP memTgt Mj Dc mc cvc G) Mj ns ψ
      xs K :=
  nodeFrameTieS_of (checkSound mC hoffC ψ).2.2.2.1 (checkSound mC hoffC ψ).2.2.1 hpre hholes
    hkey

end Tie

end ConLeche.Model
