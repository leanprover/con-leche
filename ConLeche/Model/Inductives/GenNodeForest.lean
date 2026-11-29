module

public import ConLeche.Model.Inductives.GenNodeListRun
public import ConLeche.Model.Inductives.TargetNodeOwn
public import ConLeche.Verify.Inductives.PosKeyLeaves
import ConLeche.Verify.Inductives.PosAnn
import ConLeche.Verify.Inductives.NestScope
import ConLeche.Verify.Cached.NestPosC
import ConLeche.Verify.Inductives.PosDerivInv
import ConLeche.Verify.Inductives.NestNfScope
import ConLeche.Verify.Denote.IndFrame
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.Inductives.GenNodeFacts
import ConLeche.Semantics.Inductives.BlockConsFind

public section

/-!
# The generated stage's FOREST-WIDE node list with parent pointers (task NOTERM, Gen bulk W11)

The node list the admissible frames' designated owners need (`nodeAdmS`'s owner map,
`TargetNodeOwn.lean`): not one node per outside class (the earlier `genNodeList_static`) but
every node of the walk's derivation forests — every outside class's seed derivation and every
member constructor's derivation (the old `genRecCtx_nodes`, `GenNodeList.lean` before the
`Term` removal) — flattened in preorder with parent pointers (`PosTree.annF`), so that every
hole's owner is a listed, shallower entry and a container field of a member constructor has its
node listed.

* `GenMemberForestsS` — every member constructor's derivation, its forest listed (the old
  `MemberForests`, without the table entry);
* `genNodeList_forest` — THE NODE LIST at the block install: its entries walk nodes
  (`PosNodeOk`), its `NodeListFactsS`, parent pointers (`ParentPtrsS`), every entry deriving its
  frame at its occurrence stack or the empty one, the member forests, the outside classes'
  coverage, and every entry's frame recorded in the run's table (`FrameRec`, K.53′'s entries).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal BlockShape TargetMajor ClassGen
  ClassRead GenRecRun NestCtx NestKey NestFieldKind PosTree PosNodeOk PosD pureOps mkFEnv)

universe w

/-- **Every member constructor's walk, its forest listed** (the old `MemberForests`): at the
walk's context, every member constructor has a derivation (`MemberCtorD`) at its recorded normal
form and field kinds, whose forest is among the listed nodes. -/
@[expose] def GenMemberForestsS (env₁ : Env) (p : BlockShape)
    (kinds : List (List (List NestFieldKind))) (nfs : List (List Expr)) (ctx : NestCtx)
    (ns : List PosTree) : Prop :=
  ∃ holes, ConLeche.nestHoles ctx = some holes ∧
    ∀ (m : Nat) (cs : List (ConstantVal × Nat)), p.memberCtors[m]? = some cs →
      ∀ (j : Nat) (ctor : ConstantVal × Nat), cs[j]? = some ctor → ∃ crest ks ts,
        ConLeche.nestCrest ctx.names (p.lps.map .param) ctx.params holes ctor.1.type
          = some crest ∧
        ConLeche.MemberCtorD (pureOps .verified) env₁ ctx ctor.2 crest ks
          ((nfs.getD m []).getD j default) ts ∧
        (kinds.getD m []).getD j [] = ks ∧ ∀ u ∈ PosTree.forest ts, u ∈ ns

variable {V : Type w} [SetTheory V]

variable {env env₁ : Env} {block : List ConstantInfo} {p p₁ : BlockShape} {isRec : Bool}
  {sortsss : List (List (List Level))} {kinds : List (List (List NestFieldKind))}
  {nfs : List (List Expr)} {pos : ConLeche.NestState} {nb : Bool}
  {out : List (ConstantVal × TargetMajor × List Expr)}

/-- **THE FOREST-WIDE NODE LIST at the block install** (see the module docstring). -/
theorem genNodeList_forest (hwf₁ : ConLeche.EnvWF env₁)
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
    ∃ (ns : List PosTree) (par : Nat → Nat),
      (∀ t ∈ ns, PosNodeOk (pureOps .verified) env₁ R.ctx t) ∧
      (∀ t ∈ ns, ConLeche.NodeLeafOk (pureOps .verified) env₁ R.ctx t) ∧
      NodeListFactsS mC R.ctx ns ∧
      ParentPtrsS ns par ∧
      (∀ t ∈ ns, t.anc = t.occ ∨ t.anc = []) ∧
      GenMemberForestsS env₁ p₁ kinds nfs R.ctx ns ∧
      (∀ c, c < out.length → (R.g.cls.getD (genClsOf R.rd c) default).member = none →
        ∃ t ∈ ns, NodeMajor (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) p₁
          (p₁.formers.map (·.type)) R.ctx (R.g.cls.getD (genClsOf R.rd c) default) t) ∧
      ∀ t ∈ ns, ConLeche.FrameRec (pureOps .verified) env₁ R.ctx R.st.ctorNfs.toList t.anc
        t.key.lvls t.key.ds t.grp := by
  classical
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
  have hparR := R.ctx_params_scb hg
  obtain ⟨cvTa0, fvsP, rest, holes, h1, h2, h3, hctx, hpsub, hall⟩ :=
    genOutsideClass_reachedNode hwf₁ hPos R rfl (genRun_heads hCtors) rfl hT hcl hlpsC
  -- the member constructors' derivations
  have hwsc : ∀ dep e w, (pureOps .verified).whnf env₁ dep e = .ok w → Expr.WScoped dep e →
      Expr.WScoped dep w := fun dep e w hw hws => ConLeche.whnf_WScoped hwf₁ hw hws
  obtain ⟨cvTa0', fvsP', rest', holes', h1', h2', h3', hder⟩ :=
    ConLeche.checkBlockPositivity_deriv hwsc hPos
  rw [h1] at h1'
  obtain rfl := Option.some.inj h1'
  rw [h2] at h2'
  obtain ⟨rfl, rfl⟩ : fvsP = fvsP' ∧ rest = rest' := by simpa using h2'
  rw [h3] at h3'
  obtain rfl := Option.some.inj h3'
  have hnctx : ConLeche.NestCtxOk (p₁.nestCtx fvsP env₁.find?) :=
    (ConLeche.nestCtx_ok_of_envWF hwf₁ p₁ fvsP (fun ms hms => hT _ (by
      show _ ∈ p₁.members.map (·.cvT); exact List.mem_map_of_mem hms))).1
  have hparN : ∀ x ∈ fvsP, Expr.WScoped p₁.nP x := by
    intro x hx
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
    have hw := (ConLeche.openPisAtFvars_WScoped p₁.nP cvTa0.type 0 h2
      (Expr.WScoped.of_not_hasFvar (hT _ (List.mem_of_getElem?
        (List.head?_eq_getElem?.symm.trans h1))))).1 x hx
    obtain ⟨ty, rfl⟩ := ConLeche.openPisAtFvars_index _ _ _ h2 i _ hi
    have hilt : i < p₁.nP := by
      rw [← ConLeche.Verify.openPisAtFvars_length _ h2]; exact (List.getElem?_eq_some_iff.mp hi).1
    simp only [Expr.WScoped] at hw ⊢
    exact ⟨by omega, hw.2⟩
  have hpar : ∀ x ∈ fvsP, Expr.WScoped ((p₁.nestCtx fvsP env₁.find?).hiAt 0) x :=
    fun x hx => Expr.WScoped.mono (by simp only [ConLeche.NestCtx.hiAt, BlockShape.nestCtx]; omega)
      (hparN x hx)
  have hderM := (hder hnctx hpar hcl hlpsC).1
  rw [hctx] at hparR ⊢
  have hparams : (p₁.nestCtx fvsP env₁.find?).params = fvsP := rfl
  generalize p₁.nestCtx fvsP env₁.find? = ctx at *
  -- the walk's inductives are the constructors' environment's
  have hfindR : ctx.find? = env₁.find? := by rw [← hctx]; exact (genRun_reachedNodes hwf₁ hInd
    hAt hlps hClps hCtors hPos R).1
  have hheads := genRun_heads hCtors
  have hfind : ∀ n cv caps, ctx.find? n = some (.indInfo cv caps) →
      (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁).find? n = some (.indInfo cv caps) := by
    intro n cv caps hf
    rw [hfindR] at hf
    rw [ConLeche.Semantics.consBlockCtors_find?_of_ne]
    · exact hf
    · intro g hg' hn
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hn
      rw [(hheads g hg' c hc).1] at hf
      exact nomatch hf
  -- the root derivations' nodes have their stacks' key leaves (`posD_leafOk`)
  have hfindC : ∀ n cv caps, ctx.find? n = some (.indInfo cv caps) → cv.type.hasFvar = false :=
    fun n cv caps h => hnctx.1 _ _ h
  have hclC : ∀ C nP L, ConLeche.nestContainer ctx C = some (nP, L) → ∀ x ∈ L,
      x.1.type.hasFvar = false := fun C nP L h x hx => ConLeche.Cached.nestContainer_closed hnctx h x hx
  have hleafM : ∀ {m j : Nat} {cs : List (ConstantVal × Nat)} {ctor : ConstantVal × Nat}
      {crest tyN : Expr} {ks : List NestFieldKind} {ts : List PosTree},
      p₁.memberCtors[m]? = some cs → cs[j]? = some ctor →
      ConLeche.nestCrest ctx.names (p₁.lps.map .param) ctx.params holes ctor.1.type = some crest →
      ConLeche.MemberCtorD (pureOps .verified) env₁ ctx ctor.2 crest ks tyN ts →
      ∀ u ∈ PosTree.forest ts, ConLeche.NodeLeafOk (pureOps .verified) env₁ ctx u := by
    intro m j cs ctor crest tyN ks ts hm hj hcr hd
    obtain ⟨nds, cur, hd, -⟩ := hd
    exact ConLeche.posD_leafOk hwf₁ hfindC hclC hd ConLeche.StackOk.nil (Nat.le_refl _)
      (fun l hl _ => Or.inl ⟨holes, h3, ConLeche.fvarLeaves_nestCrest (hcl m cs hm j ctor hj)
        (by rw [ConLeche.nestHoles_length h3]; exact Nat.le_refl _) hcr l hl⟩)
  have hleafS : ∀ {key : NestKey} {ts : List PosTree},
      PosD (pureOps .verified) env₁ ctx (.seed key) ts →
      ∀ u ∈ PosTree.forest ts, ConLeche.NodeLeafOk (pureOps .verified) env₁ ctx u :=
    fun hd => ConLeche.posD_leafOk hwf₁ hfindC hclC hd ⟨holes, h3⟩
  -- one forest per outside class
  have hex : ∀ c, ∃ ts : List PosTree,
      ConLeche.TreeRec (pureOps .verified) env₁ ctx R.st.ctorNfs.toList ts ∧
      (∀ r ∈ ts, r.occ = []) ∧
      (∀ u ∈ PosTree.forest ts, PosNodeOk (pureOps .verified) env₁ ctx u) ∧
      (∀ u ∈ PosTree.forest ts, ConLeche.NodeLeafOk (pureOps .verified) env₁ ctx u) ∧
      (c < out.length → (R.g.cls.getD (genClsOf R.rd c) default).member = none →
        ∃ t ∈ PosTree.forest ts, NodeMajor (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) p₁
          (p₁.formers.map (·.type)) ctx (R.g.cls.getD (genClsOf R.rd c) default) t) := by
    intro c
    by_cases h : c < out.length ∧ (R.g.cls.getD (genClsOf R.rd c) default).member = none
    · have hMeq := genOut_major_eq R h.1
      obtain ⟨ts, hS, hTR, t, hR, -, hNM⟩ := hall c h.1 (by rw [hMeq]; exact h.2)
      have hroots : (∀ r ∈ ts, r.occ = []) ∧
          (∀ u ∈ PosTree.forest ts, PosNodeOk (pureOps .verified) env₁ ctx u) ∧
          ∀ u ∈ PosTree.forest ts, ConLeche.NodeLeafOk (pureOps .verified) env₁ ctx u := by
        rcases hS with ⟨m0, cs0, j0, ctor0, crest0, ks0, hm0, hj0, hcr0, hd⟩ | ⟨key, hd⟩
        · exact ⟨(ConLeche.memberCtorD_nodes hd).1, (ConLeche.memberCtorD_nodes hd).2,
            hleafM hm0 hj0 (hparams ▸ hcr0) hd⟩
        · exact ⟨(ConLeche.seedD_nodes hd).1, (ConLeche.seedD_nodes hd).2, hleafS hd⟩
      exact ⟨ts, hTR, hroots.1, hroots.2.1, hroots.2.2, fun _ _ =>
        ⟨t, PosTree.mem_forest_of_reachedS hR, by rw [← hMeq]; exact hNM⟩⟩
    · exact ⟨[], ConLeche.TreeRec.nil _, by simp,
        fun u hu => absurd (ConLeche.PosTree.mem_forest_iff.mp hu) (by simp),
        fun u hu => absurd (ConLeche.PosTree.mem_forest_iff.mp hu) (by simp),
        fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  obtain ⟨tsOf, htsOf⟩ := Classical.axiomOfChoice hex
  -- one forest per member constructor
  have hexM : ∀ q : Nat × Nat, ∃ ts : List PosTree,
      ConLeche.TreeRec (pureOps .verified) env₁ ctx R.st.ctorNfs.toList ts ∧
      (∀ r ∈ ts, r.occ = []) ∧
      (∀ u ∈ PosTree.forest ts, PosNodeOk (pureOps .verified) env₁ ctx u) ∧
      (∀ u ∈ PosTree.forest ts, ConLeche.NodeLeafOk (pureOps .verified) env₁ ctx u) ∧
      ∀ (cs : List (ConstantVal × Nat)) (ctor : ConstantVal × Nat),
        p₁.memberCtors[q.1]? = some cs → cs[q.2]? = some ctor → ∃ crest ks,
          ConLeche.nestCrest ctx.names (p₁.lps.map .param) ctx.params holes ctor.1.type
            = some crest ∧
          ConLeche.MemberCtorD (pureOps .verified) env₁ ctx ctor.2 crest ks
            ((nfs.getD q.1 []).getD q.2 default) ts ∧
          (kinds.getD q.1 []).getD q.2 [] = ks := by
    intro q
    by_cases h : ∃ cs ctor, p₁.memberCtors[q.1]? = some cs ∧ cs[q.2]? = some ctor
    · obtain ⟨cs, ctor, hcs, hj⟩ := h
      obtain ⟨crest, ks, ts, hcr, hd, hks, hTR⟩ := hderM q.1 cs hcs q.2 ctor hj
      obtain ⟨hocc, hok⟩ := ConLeche.memberCtorD_nodes hd
      refine ⟨ts, hTR.mono hpsub, hocc, hok, hleafM hcs hj (hparams ▸ hcr) hd, fun cs' ctor' hcs' hj' => ?_⟩
      rw [hcs] at hcs'
      obtain rfl := Option.some.inj hcs'
      rw [hj] at hj'
      obtain rfl := Option.some.inj hj'
      exact ⟨crest, ks, hparams ▸ hcr, hd, hks⟩
    · exact ⟨[], ConLeche.TreeRec.nil _, by simp,
        fun u hu => absurd (ConLeche.PosTree.mem_forest_iff.mp hu) (by simp),
        fun u hu => absurd (ConLeche.PosTree.mem_forest_iff.mp hu) (by simp),
        fun cs ctor hcs hj => absurd ⟨cs, ctor, hcs, hj⟩ h⟩
  obtain ⟨tsM, htsM⟩ := Classical.axiomOfChoice hexM
  let rtC : List PosTree := (List.range out.length).flatMap fun c => tsOf c
  let rtM : List PosTree := (List.range p₁.memberCtors.length).flatMap fun m =>
    (List.range (p₁.memberCtors.getD m []).length).flatMap fun j => tsM (m, j)
  let L := PosTree.annF 0 0 (rtC ++ rtM)
  let ns : List PosTree := L.map (·.1)
  have hns : ns = PosTree.forest (rtC ++ rtM) := (PosTree.annF_spec _).1
  -- every root is a chosen forest's root
  have hsrc : ∀ r ∈ rtC ++ rtM, ∃ ts : List PosTree, r ∈ ts ∧
      ConLeche.TreeRec (pureOps .verified) env₁ ctx R.st.ctorNfs.toList ts ∧
      (∀ r ∈ ts, r.occ = []) ∧
      (∀ u ∈ PosTree.forest ts, PosNodeOk (pureOps .verified) env₁ ctx u) ∧
      ∀ u ∈ PosTree.forest ts, ConLeche.NodeLeafOk (pureOps .verified) env₁ ctx u := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨c, -, hrc⟩ := List.mem_flatMap.mp hr
      exact ⟨tsOf c, hrc, (htsOf c).1, (htsOf c).2.1, (htsOf c).2.2.1, (htsOf c).2.2.2.1⟩
    · obtain ⟨m, -, htm⟩ := List.mem_flatMap.mp hr
      obtain ⟨j, -, hrj⟩ := List.mem_flatMap.mp htm
      exact ⟨tsM (m, j), hrj, (htsM (m, j)).1, (htsM (m, j)).2.1, (htsM (m, j)).2.2.1,
        (htsM (m, j)).2.2.2.1⟩
  have hroot0 : ∀ r ∈ rtC ++ rtM, r.occ = [] := fun r hr => by
    obtain ⟨ts, hrt, -, h0, -⟩ := hsrc r hr; exact h0 r hrt
  have hokAll : ∀ u ∈ PosTree.forest (rtC ++ rtM), PosNodeOk (pureOps .verified) env₁ ctx u := by
    intro u hu
    obtain ⟨r, hr, hur⟩ := ConLeche.PosTree.mem_forest_iff.mp hu
    obtain ⟨ts, hrt, -, -, hok, -⟩ := hsrc r hr
    exact hok u (ConLeche.PosTree.mem_forest_iff.mpr ⟨r, hrt, hur⟩)
  have hleafAll : ∀ u ∈ PosTree.forest (rtC ++ rtM),
      ConLeche.NodeLeafOk (pureOps .verified) env₁ ctx u := by
    intro u hu
    obtain ⟨r, hr, hur⟩ := ConLeche.PosTree.mem_forest_iff.mp hu
    obtain ⟨ts, hrt, -, -, -, hlf⟩ := hsrc r hr
    exact hlf u (ConLeche.PosTree.mem_forest_iff.mpr ⟨r, hrt, hur⟩)
  have hsub : ∀ ts : List PosTree, (∀ r ∈ ts, r ∈ rtC ++ rtM) →
      ∀ u ∈ PosTree.forest ts, u ∈ ns := by
    intro ts hts u hu
    rw [hns]
    obtain ⟨r, hr, hur⟩ := ConLeche.PosTree.mem_forest_iff.mp hu
    exact ConLeche.PosTree.mem_forest_iff.mpr ⟨r, hts r hr, hur⟩
  have hmemOk : ∀ t ∈ ns, PosNodeOk (pureOps .verified) env₁ ctx t := fun t ht =>
    hokAll t (hns ▸ ht)
  have hsc : ∀ t ∈ ns, ConLeche.ProgScB ctx t.occ := fun t ht =>
    PosTree.forest_progScB_roots hroot0 hokAll t (hns ▸ ht)
  -- the parent pointers
  have hPP : ParentPtrsS ns (fun b => (L.getD (b - 1) default).2) := by
    obtain ⟨-, hP, hK⟩ := PosTree.annF_spec (rtC ++ rtM)
    have hget : ∀ b, 0 < b → b ≤ ns.length → L[b - 1]? = some (ns.getD (b - 1) default,
        (L.getD (b - 1) default).2) := by
      intro b hb0 hbl
      have hl : b - 1 < L.length := by simp only [ns, List.length_map] at hbl; omega
      rw [List.getElem?_eq_getElem hl, List.getD_eq_getElem?_getD (l := L),
        List.getElem?_eq_getElem hl, Option.getD_some, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_eq_getElem hl, Option.map_some, Option.getD_some]
    refine ⟨fun b hb0 hbl hocc => ?_, fun b hb0 hbl k hk => ?_⟩
    · rcases hP (b - 1) _ _ (hget b hb0 hbl) with ⟨-, h2⟩ | ⟨h1, h2, e, he, h4⟩
      · exact absurd (hroot0 _ h2) hocc
      · dsimp only
        refine ⟨by omega, by omega, ?_⟩
        have hel := (List.getElem?_eq_some_iff.mp he).1
        have hge := hget ((L.getD (b - 1) default).2) (by omega)
          (by simp only [ns, List.length_map] at hbl ⊢; omega)
        rw [Nat.sub_zero] at he
        rw [he] at hge
        rw [← (Prod.mk.inj (Option.some.inj hge)).1]
        exact h4
    · obtain ⟨q', hq'⟩ := hK (b - 1) _ _ (hget b hb0 hbl) k hk
      have hq'l : q' < L.length := (List.getElem?_eq_some_iff.mp hq').1
      refine ⟨q' + 1, by omega, by simp only [ns, List.length_map]; omega, ?_, ?_⟩
      · rw [Nat.add_sub_cancel, List.getD_eq_getElem?_getD, List.getElem?_map, hq']; rfl
      · show (L.getD (q' + 1 - 1) default).2 = b
        rw [Nat.add_sub_cancel, List.getD_eq_getElem?_getD, hq', Option.getD_some]
        simp only; omega
  refine ⟨ns, fun b => (L.getD (b - 1) default).2, hmemOk,
    fun t ht => hleafAll t (hns ▸ ht), ?_, hPP, fun t ht => ?_,
    ⟨holes, ?_, fun m cs hcs j ctor hj => ?_⟩, fun c hc hm => ?_, fun t ht => ?_⟩
  · refine
      { blk := fun t ht n hn => ?_
        lps := fun t ht n hn => ?_
        par := hparR
        sc := hsc }
    · obtain ⟨D, hD, hDn⟩ := posNodeOk_blk hcovC hfind (hmemOk t ht)
      exact ⟨D, hD, hDn _ (hmemOk t ht).2.1, hDn n hn⟩
    · obtain ⟨D, hD, hDn⟩ := posNodeOk_blk hcovC hfind (hmemOk t ht)
      rw [lpsOf_blk hcovC hD (hDn _ (hmemOk t ht).2.1), lpsOf_blk hcovC hD (hDn n hn)]
  · rcases (hmemOk t ht).2.2.2.2.2 with ⟨he, -⟩ | ⟨he, -⟩
    · exact Or.inl he
    · exact Or.inr he
  · exact h3
  · have hm : m < p₁.memberCtors.length := (List.getElem?_eq_some_iff.mp hcs).1
    have hgd : p₁.memberCtors.getD m [] = cs := by rw [List.getD_eq_getElem?_getD, hcs]; rfl
    have hjl : j < cs.length := (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨crest, ks, hcr, hd, hks⟩ := (htsM (m, j)).2.2.2.2 cs ctor hcs hj
    refine ⟨crest, ks, tsM (m, j), hcr, hd, hks, hsub _ fun r hr => List.mem_append_right _
      (List.mem_flatMap.mpr ⟨m, List.mem_range.mpr hm, List.mem_flatMap.mpr ⟨j,
        List.mem_range.mpr (by rw [hgd]; exact hjl), hr⟩⟩)⟩
  · obtain ⟨t, ht, hNM⟩ := (htsOf c).2.2.2.2 hc hm
    exact ⟨t, hsub _ (fun r hr => List.mem_append_left _
      (List.mem_flatMap.mpr ⟨c, List.mem_range.mpr hc, hr⟩)) t ht, hNM⟩
  · obtain ⟨r, hr, hur⟩ := ConLeche.PosTree.mem_forest_iff.mp (hns ▸ ht)
    obtain ⟨ts, hrt, hTR, -⟩ := hsrc r hr
    exact hTR t (ConLeche.PosTree.mem_forest_iff.mpr ⟨r, hrt, hur⟩)

end ConLeche.Model
