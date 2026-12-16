module

public import ConLeche.Model.Inductives.GenNodeLandRoot
public import ConLeche.Model.Inductives.GenWalkNest
public import ConLeche.Model.Inductives.GenWalkOutRun
public import ConLeche.Model.Inductives.GenNodeForest
import ConLeche.Model.Inductives.ContFrameRead
import ConLeche.Model.Inductives.NodeMonoRun
import ConLeche.Model.Inductives.BlockOff
import ConLeche.Model.Inductives.ContCover
import ConLeche.Verify.Inductives.HoleImg

public section

/-!
# The walk's container fields at the root, on values (task NOTERM, Gen bulk X3)

`genWalkDomOutS_of` — `GenWalkDomOut` (`GenNodeLandRoot.lean`): at a member class's decoding at
the true carrier and an `ih` whose callee class is an outside class, the `ih`'s field is a
container field of the member constructor; its node (a root of the constructor's derivation,
listed by `GenMemberForests`) matches the callee class (`GenWalkSynOut`), and at every hole
tuple `Y` the decoding's fields fit at:

* the field's value lies in the field's domain, read at the crest's frame of `Y`
  (`rootFieldNest_read`): `piTele` of the walked domains of the walked container instance
  `C.{us} (ds ++ is)` — the generator's `ih` telescope and indices, moved (`walkPieces_readL`);
* the instance is graded there, so its parameters fit the container's block and it is the
  carrier's component at the index tuple (`contLeaf`); the parameters read below the member
  holes, where the crest's frame is the root valuation of `Y` (`rootVal`); at the true carrier
  this is the node's true frame (`htrue`), so the node is live;
* the index sets at the root valuation are the true frame's (N2, `FrameAt.n2_idx`), so the
  carrier is the pinned clause's (`lfpTuple_congr_Is`); the callee class's data are the node's
  (its record `TgtOutCls`, its selection `hsel`, the match's level equivalence).

The node-level bridges between the formers' dummy model `m₁` (where the walk reads) and the
constructors' model `mC` (where the node list lives) are a premise per listed node
(`NodeBridge`, the premises of `nodeMonoTyS_of_walk` gathered), as are the members' true
values (`htrue`, `NodeTrueVal`'s form) and the true valuation's key placement at the live
nodes (`htv`, `GenNodeListBlk`'s form).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche.SetTheory (InTupleSpace TupleLe)
open ConLeche.SetTheory.Tower (TeleS FitsS teleNth ptAt mkTower)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal NestFieldKind NestCtx PosD PosTree
  PosNodeOk pureOps ρ₀ σ₀ BlockShape TargetMajor ClassGen ClassCtor ClassRead GenRecRun NestState
  mkFEnv closeTelescope openPisAtFvars ErasedEqs)

universe w

variable {V : Type w} [SetTheory V]

/-- **The bridges at a listed node** between the walk's model `m₁` and the node list's model
`mC` (the premises of `nodeMonoTyS_of_walk`, gathered): the node's block is recorded in `m₁`,
holds its group's head, has the key's level and parameter counts, the key's parameters are
scoped at the node's frame stack, the block's level assignment at the key's levels is the
node's, the key's parameters read alike in the two models, and the key's placement is the same
in both. -/
structure NodeBridge {env₁ envC : Env} (m₁ : EnvModel V env₁) (mC : EnvModel V envC)
    (ctx : NestCtx) (DB : LfpDatum V) (ns : List PosTree) (ψ : Name → Nat) (b : Nat) : Prop where
  hD : nlDb mC DB ns b ∈ m₁.lfpBlocks
  head : ∃ mm, mm < (nlDb mC DB ns b).k ∧
    (nlDb mC DB ns b).member mm = ((ns.getD (b - 1) default).grp.headD default).1
  hul : (ns.getD (b - 1) default).key.lvls.length = (nlDb mC DB ns b).lps.length
  hlenP : (ns.getD (b - 1) default).key.ds.length = (nlDb mC DB ns b).nP
  key : KeyArgsOk (ns.getD (b - 1) default).key.ds (ctx.hiAt (ns.getD (b - 1) default).anc.length)
  hψ : keyLv (nlDb mC DB ns b) ψ (ns.getD (b - 1) default).key.lvls = nlψ envC ns ψ b
  hkp : ∀ σ, keyVals m₁.M ψ (ns.getD (b - 1) default).key.ds σ = nlKey mC ns ψ b σ
  hann : ∀ σ, NodeKeyPlaced mC.M ψ (ns.getD (b - 1) default) σ ↔
    NodeKeyPlaced m₁.M ψ (ns.getD (b - 1) default) σ

/-- The crest's frame at a hole tuple agrees with the root valuation below the member holes. -/
theorem blockFrame_rootVal {envC : Env} {mC : EnvModel V envC} {p : BlockShape} {env₁ : Env}
    {d : BlockData V} {ns : List PosTree} {ψ : Name → Nat} {xs : List V} {nP : Nat}
    (hnP : d.nP = p.nP) (hk : d.k = p.k) (hnPn : nP = p.nP) {b : Nat}
    (hocc : (ns.getD (b - 1) default).occ = []) (Y : Nat → V) (pre : List V) (D : Nat)
    (as : List V) (hD : p.nP + p.k ≤ D) :
    ∀ l, l < p.nP + p.k →
      setFs (blockFrame d.nP d.k (xs.take nP) (d.toLfp.holes ψ (xs.take nP) Y) pre) D as l =
        rootVal (rootCtx p env₁) d.toLfp ψ (xs.take nP) Y
          (nlVal mC (rootCtx p env₁) ns ψ xs b) l := by
  intro l hl
  rw [setFs_lt as (by omega)]
  unfold blockFrame rootVal
  by_cases h1 : l < p.nP
  · rw [ite_eq_left (by rw [hnP]; exact h1), ite_eq_right (by rw [rootCtx_nP]; omega)]
    unfold nlVal nodeVal replVal
    rw [hocc, ConLeche.nestHoleImg_lt_nP (by rw [rootCtx_nP]; exact h1)]
    simp only [prefixVal]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt
      (by omega)]
  · rw [ite_eq_right (by rw [hnP]; exact h1), ite_eq_left (by rw [hnP, hk]; exact hl),
      ite_eq_left ⟨by rw [rootCtx_nP]; omega, by rw [rootCtx_hiAt]; exact hl⟩, hnP, rootCtx_nP,
      LfpDatum.holes_getD (show l - p.nP < d.toLfp.k by
        show l - p.nP < d.k; rw [hk]; omega)]

/-- **THE WALK'S CONTAINER FIELDS AT THE ROOT** (`GenWalkDomOut`, see the module docstring), at
the situation of `GenOpen`, from the model-free container reading `GenWalkSynOut`, the outside
classes' records and selections, the listed member forests, the node bridges, the members' true
values and the live nodes' true key placement. -/
theorem genWalkDomOutS_of {env env₁ : Env} {p p₁ : BlockShape} {isRec : Bool}
    {sortsss : List (List (List Level))} {kinds : List (List (List NestFieldKind))}
    {nfs : List (List Expr)} {pos : NestState} {isorts : List (List Level)}
    {nb : Bool} {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
    (m : EnvModel V env) (hoff : OffBase env m.M)
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    (hClps : ∀ c ∈ p.allCtors, c.1.levelParams = p.lps)
    (hnd : p.memberNames.Nodup)
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss)
    (hPos : ConLeche.PositivityRun (pureOps .verified) env₁ env₁.find? p₁ kinds nfs pos)
    (m₁ : EnvModel V env₁) (hag₁ : AgreeOn env m.M m₁.M) (hoff₁ : OffBase env₁ m₁.M)
    (hcov₁ : LfpCover m₁ p₁.memberNames)
    (mC : EnvModel V (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁))
    (hagC : AgreeOn env m.M mC.M)
    (R : GenRecRun .verified (mkFEnv env₁) env₁
      (mkFEnv (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) p₁ nb pos block out)
    (hsynO : GenWalkSynOut R env₁ p₁ kinds)
    {Dc : Nat → LfpDatum V} {mc : Nat → Nat} {cvc : Nat → ConstantVal}
    (hcls : ∀ c, c < out.length → (genCi R.g R.rd c).member = none →
      TgtOutCls mC (genCi R.g R.rd c) (Dc c) (mc c) (cvc c))
    (hsel : ∀ c, c < out.length → (genCi R.g R.rd c).member = none →
      Dc c = lfpSel mC (BlockData.ofRun m.M p₁ isorts).toLfp (genCi R.g R.rd c).ind)
    {ns : List PosTree} (hforest : GenMemberForests env₁ p₁ kinds nfs (rootCtx p₁ env₁) ns)
    (hok : ∀ t ∈ ns, PosNodeOk (pureOps .verified) env₁ (rootCtx p₁ env₁) t)
    {ψ : Name → Nat} {xs : List V} (hxs : FitsS (openTele mC.M ψ ρ₀ σ₀ 0 R.g.pre) xs)
    (hbr : ∀ b, 0 < b → b ≤ ns.length →
      NodeBridge m₁ mC (rootCtx p₁ env₁) (BlockData.ofRun m.M p₁ isorts).toLfp ns ψ b)
    (htrue : ∀ m', m' < (rootCtx p₁ env₁).names.length →
      nodeVal mC.M ψ (rootCtx p₁ env₁) [] xs ((rootCtx p₁ env₁).nP + m')
        = (BlockData.ofRun m.M p₁ isorts).toLfp.holeVal ψ (xs.take R.g.nP)
          ((BlockData.ofRun m.M p₁ isorts).toLfp.carrier ψ (xs.take R.g.nP)) m')
    (htv : ∀ b, 0 < b → b < ns.length + 1 →
      nlLive mC (rootCtx p₁ env₁) (BlockData.ofRun m.M p₁ isorts).toLfp R.g.nP ns ψ xs b →
      NodeKeyPlaced mC.M ψ (ns.getD (b - 1) default)
        (nlVal mC (rootCtx p₁ env₁) ns ψ xs b)) :
    GenWalkDomOut mC R.g R.rd out.length (BlockData.ofRun m.M p₁ isorts).toLfp Dc mc cvc
      (rootCtx p₁ env₁) p₁ (p₁.formers.map (·.type)) ns ψ xs := by
  intro c hc hcm hl t₀ _ j fs hf q hq ⟨bs₀, hbs₀⟩ hlq hmq
  -- the class, a member's
  obtain ⟨hDc, hψc, hmc, hpc⟩ := genClsS_member (M := mC.M) (ψ := ψ)
    (DB := (BlockData.ofRun m.M p₁ isorts).toLfp) (Dc := Dc) (mc := mc) (cvc := cvc) hcm
  obtain ⟨tc, htc⟩ : ∃ tc, (genCi R.g R.rd c).member = some tc :=
    Option.isSome_iff_exists.mp hcm
  have hmc' : (genCls mC.M ψ R.g R.rd (BlockData.ofRun m.M p₁ isorts).toLfp Dc mc cvc).m c = tc := by
    rw [hmc]; simp only [genCi] at htc; rw [htc]; rfl
  have hps : FitsS ((BlockData.ofRun m.M p₁ isorts).params ψ) (xs.take R.g.nP) := by
    have := hl.2; rw [hDc, hψc, hpc] at this; exact this
  rw [hmc'] at hf
  -- the models
  obtain ⟨hm, -, -, hnm₁, -, -⟩ := blockInds_keeps hInd
  have hnd₁ : p₁.memberNames.Nodup := by rw [hnm₁]; exact hnd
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
  have hcovC : ContCover m₁ (rootCtx p₁ env₁) := rootCtx_contCover hcov₁
  -- the generator's `ih`
  obtain ⟨l, hql⟩ := List.mem_iff_getElem?.mp hq
  have hql0 := hql
  unfold genIhd at hql0
  rw [List.getElem?_map] at hql0
  cases hr : (genCtorAt R.g R.rd c j).recs[l]? with
  | none => rw [hr] at hql0; exact nomatch hql0
  | some r =>
  rw [hr, Option.map_some, Option.some.injEq] at hql0
  have hqt : q.t = genRecIdx R.rd r.2.1 := by rw [← hql0]
  rw [hqt] at hmq hlq ⊢
  -- the member constructor and its derivation, its forest listed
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
  obtain ⟨A, -, -, -, -, hstA, -, -, hE, hfr, -⟩ := rootCtor_facts hCtors hrun hnd₁ htck hj
  obtain ⟨-, hho, hallP, -⟩ := checkBlockPositivity_derivS hrun.wf hrun.run hrun.formerFvar
    hrun.ctorFvar hrun.ctorLps
  obtain ⟨-, hcr, -⟩ := hallP tc htck j hj
  obtain ⟨holes, hholes, hFo⟩ := hforest
  rw [hho] at hholes
  obtain rfl := Option.some.inj hholes
  obtain ⟨crest, ks, tsM, hcr', hMD, hks, hsubF⟩ :=
    hFo tc _ (memberCtors_blk htck) j _ (blkCtor_getElem? hj)
  obtain rfl : crest = rootCrest p₁ env₁ tc j := Option.some.inj (hcr'.symm.trans hcr)
  subst hks
  obtain ⟨nds, cur, htele, -⟩ := hMD
  -- the model-free reading
  obtain ⟨-, hi, hin, hres, hqK, hcls', hnFx, ⟨fvs, res, hopD⟩, ⟨b, hk⟩, hdsN, hrest⟩ :=
    hsynO c hc tc htc j l r hr hmq tsM nds cur htele
  have hd : (BlockData.ofRun m.M p₁ isorts).nP + (BlockData.ofRun m.M p₁ isorts).k =
      (rootCtx p₁ env₁).hiAt 0 := by rw [rootCtx_hiAt]; rfl
  obtain ⟨bsW, w, n, us, nPcW, nI, L, cty, grp, anc, kids, hndW, hfn, -, hC, hlenA, hnI, hidxF,
    hdsF, hgrp, hnode, hFs, hFw, -, hbsF, hsem⟩ :=
    rootFieldNest_read hRR (redSoundS_of m₁ hoff₁ ψ) hd htele (by rw [rootCtx_hiAt]; exact hfr)
      (by rw [stripPis_isSome_erasedEq _ hE]; exact hstA) hi hin hk
  have hgd : nds.getD r.1 default = closeTelescope bsW (p₁.nP + p₁.k + r.1) w := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hin, Option.getD_some]; exact hndW
  rw [hgd] at hres
  obtain ⟨hresB, hresW⟩ := RNF.closeTelescope bsW _ w hres
  have hwB : w.looseBVarsBounded 0 = true := hFw.2.1
  have hbsB : ∀ x ∈ bsW, x.looseBVarsBounded 0 = true := by
    intro x hx
    obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem hx
    exact (hFs i' hi').2.1
  obtain ⟨hnM, hrest⟩ := hrest bsW w n us (by rw [List.getElem?_eq_getElem hin]; exact congrArg _ hndW)
    hfn hbsB hwB
  -- the callee class, its record
  have hmqN : (genCi R.g R.rd (genRecIdx R.rd r.2.1)).member = none := hmq
  have hTO := hcls _ hqK hmqN
  obtain ⟨hDq, hψq, hmq', hpq⟩ := genClsS_out (M := mC.M) (ψ := ψ)
    (DB := (BlockData.ofRun m.M p₁ isorts).toLfp) (Dc := Dc) (mc := mc) (cvc := cvc) hmq
  -- the field's node, listed
  have hu : PosTree.node [] anc ⟨n, us, w.getAppArgs.take nPcW⟩ grp kids ∈ ns :=
    hsubF _ (PosTree.mem_forest_of_mem hnode)
  obtain ⟨i0, hi0⟩ := List.getElem?_of_mem hu
  have hi0l : i0 < ns.length := (List.getElem?_eq_some_iff.mp hi0).1
  have hb'u : ns.getD (i0 + 1 - 1) default =
      PosTree.node [] anc ⟨n, us, w.getAppArgs.take nPcW⟩ grp kids := by
    rw [Nat.add_sub_cancel, List.getD_eq_getElem?_getD, hi0, Option.getD_some]
  have hB := hbr (i0 + 1) (Nat.succ_pos _) (by omega)
  have hDb : nlDb mC (BlockData.ofRun m.M p₁ isorts).toLfp ns (i0 + 1) =
      Dc (genRecIdx R.rd r.2.1) := by
    unfold nlDb
    rw [ite_eq_right (Nat.succ_ne_zero _), hb'u, hsel _ hqK hmqN, ← hnM]
    rfl
  have hDm₁ : Dc (genRecIdx R.rd r.2.1) ∈ m₁.lfpBlocks := hDb ▸ hB.hD
  have hBlk := hcovC.block _ hDm₁
  have hmm := hTO.hmm
  have hmem : (Dc (genRecIdx R.rd r.2.1)).member (mc (genRecIdx R.rd r.2.1)) = n := by
    rw [hTO.hmem, hnM]
  have hnPW : nPcW = (Dc (genRecIdx R.rd r.2.1)).nP :=
    hBlk.nP _ hmm nPcW L (by rw [hmem]; exact hC)
  have hnIW : nI = (Dc (genRecIdx R.rd r.2.1)).nIdx (mc (genRecIdx R.rd r.2.1)) :=
    hBlk.nIdx _ hmm _ us (w.getAppArgs.take nPcW) nI cty
      (by rw [List.length_take, Nat.min_eq_left (by omega), hnPW]) (by rw [hmem]; exact hnI)
  have hMnP : (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc = (Dc (genRecIdx R.rd r.2.1)).nP := by
    have h := hlq.2
    rw [hDq, hψq, hpq] at h
    have := h.length_eq
    rw [List.length_map] at this
    rw [← hdsN]; exact this
  have hlnP : nPcW = (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc := by rw [hMnP, hnPW]
  obtain ⟨s, xsO, leaf', hsFB, hsP, hsI, hop, hlenB, hxE, hidx, hCM⟩ := hrest (by omega)
    (fun x hx => by
      rw [← hlnP] at hx
      have := (hdsF x hx).2
      rw [rootCtx_hiAt] at this
      exact this)
  rw [← hlnP] at hidx hCM
  -- the generator's `ih`, as the walked field moved
  have hip : R.g.ihParts r.2.1 r.2.2 (genW R.g (genCtorAt R.g R.rd c j) r.1)
      (R.g.pre.length + (genCtorAt R.g R.rd c j).nF) =
      some (xsO, leaf'.getAppArgs.drop (R.g.cls.getD r.2.1 default).nPc) := by
    unfold ConLeche.ClassGen.ihParts; rw [hop]; rfl
  simp only [genW, genFvs] at hip
  have hnPcC : (R.g.cls.getD r.2.1 default).nPc = nPcW := by
    rw [hlnP]; simp only [genCi]; rw [hcls']
  have hqtele : ∀ bs, FitsS q.tele bs → FitsS (openTele mC.M ψ ρ₀ (setFs σ₀ 0 (xs ++ fs))
      (R.g.pre.length + (genCtorAt R.g R.rd c j).nF) (xsO.map Expr.fvarTypeD)) bs := by
    intro bs hbs; subst hql0; dsimp only at hbs; rw [hip] at hbs; exact hbs
  have hqis : ∀ as, q.is as = (leaf'.getAppArgs.drop nPcW).map
      (eval mC.M ψ (setFs (setFs σ₀ 0 (xs ++ fs)) (R.g.pre.length + (genCtorAt R.g R.rd c j).nF) as)
        ρ₀) := by
    intro as; subst hql0; dsimp only; rw [hip]; simp only [Option.getD_some]; rw [hnPcC]
  have hxl : xs.length = R.g.pre.length := by simpa using hxs.length_eq
  have hfl : fs.length = (blkCtor p₁ tc j).2 := hf.2.1.length_eq
  have hxl' : xsO.length = bsW.length := by
    rw [ConLeche.Verify.openPisAtFvars_length _ hop, hlenB]
  -- the rule's frame is the crest's off the holes
  have hpsl : (xs.take R.g.nP).length = p₁.nP := hps.length_eq
  have hσ : ∀ (Y : Nat → V), ∀ v,
      v < (BlockData.ofRun m.M p₁ isorts).nP + (BlockData.ofRun m.M p₁ isorts).k + r.1 →
      ¬ ((BlockData.ofRun m.M p₁ isorts).nP ≤ v ∧
        v < (BlockData.ofRun m.M p₁ isorts).nP + (BlockData.ofRun m.M p₁ isorts).k) →
      eval mC.M ψ (setFs σ₀ 0 (xs ++ fs)) ρ₀ (s v) =
        blockFrame (BlockData.ofRun m.M p₁ isorts).nP (BlockData.ofRun m.M p₁ isorts).k
          (xs.take R.g.nP) ((BlockData.ofRun m.M p₁ isorts).toLfp.holes ψ (xs.take R.g.nP) Y)
          (fs.take r.1) v := by
    intro Y v hv hnh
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
  -- the walked pieces' facts
  have hargsF : ∀ x ∈ w.getAppArgs.drop nPcW,
      x.fvarsBelow (p₁.nP + p₁.k + r.1 + bsW.length) := fun x hx =>
    Expr.fvarsBelow_getAppArgs w hFw.1.fvarsBelow _ (List.mem_of_mem_drop hx)
  have hwR := (RNF.mkAppN _ _).mp (by rw [Expr.mkAppN_getApp]; exact hresW)
  have hbsN : ∀ x ∈ bsW, x.nestOcc (rootCtx p₁ env₁).names p₁.nP (p₁.nP + p₁.k) = false ∧
      RNF env₁ x := fun x hx => ⟨by
        have := hbsF x hx; rwa [rootCtx_nP, rootCtx_hiAt] at this, hresB x hx⟩
  have hargsN : ∀ x ∈ w.getAppArgs.drop nPcW,
      x.nestOcc (rootCtx p₁ env₁).names p₁.nP (p₁.nP + p₁.k) = false ∧ RNF env₁ x :=
    fun x hx => ⟨by have := hidxF x hx; rwa [rootCtx_nP, rootCtx_hiAt] at this,
      hwR.2 x (List.mem_of_mem_drop hx)⟩
  -- the node's bridges, at the node
  have hψB : keyLv (Dc (genRecIdx R.rd r.2.1)) ψ us =
      nlψ (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) ns ψ (i0 + 1) := by
    have := hB.hψ; rw [hb'u, hDb] at this; exact this
  have hkpB : ∀ σ, keyVals m₁.M ψ (w.getAppArgs.take nPcW) σ = nlKey mC ns ψ (i0 + 1) σ := by
    intro σ; have := hB.hkp σ; rw [hb'u] at this; exact this
  have hulq : us.length = (Dc (genRecIdx R.rd r.2.1)).lps.length := by
    have := hB.hul; rw [hb'u, hDb] at this; exact this
  have hlenPq : (w.getAppArgs.take nPcW).length = (Dc (genRecIdx R.rd r.2.1)).nP := by
    rw [List.length_take, Nat.min_eq_left (by omega), hnPW]
  have hlenIq : (w.getAppArgs.drop nPcW).length =
      (Dc (genRecIdx R.rd r.2.1)).nIdx (mc (genRecIdx R.rd r.2.1)) := by
    rw [List.length_drop, hlenA, ← hnIW]; omega
  have hocc : (ns.getD (i0 + 1 - 1) default).occ = [] := by rw [hb'u]; rfl
  have hagR : ∀ (Y : Nat → V) (as : List V), ∀ l, l < p₁.nP + p₁.k →
      setFs (blockFrame (BlockData.ofRun m.M p₁ isorts).nP (BlockData.ofRun m.M p₁ isorts).k
        (xs.take R.g.nP) ((BlockData.ofRun m.M p₁ isorts).toLfp.holes ψ (xs.take R.g.nP) Y)
        (fs.take r.1)) (p₁.nP + p₁.k + r.1) as l =
      rootVal (rootCtx p₁ env₁) (BlockData.ofRun m.M p₁ isorts).toLfp ψ (xs.take R.g.nP) Y
        (nlVal mC (rootCtx p₁ env₁) ns ψ xs (i0 + 1)) l := fun Y as =>
    blockFrame_rootVal rfl rfl rfl hocc Y _ _ as (by omega)
  have hdsB : ∀ x ∈ w.getAppArgs.take nPcW, x.fvarsBelow (p₁.nP + p₁.k) := fun x hx => by
    have := (hdsF x hx).2; rw [rootCtx_hiAt] at this; exact this.fvarsBelow
  -- at every hole tuple the decoding's fields fit at
  have hperY : ∀ bs, FitsS q.tele bs →
      ∀ Y, InTupleSpace ((BlockData.ofRun m.M p₁ isorts).toLfp.w ψ)
        (BlockData.ofRun m.M p₁ isorts).toLfp.N
        ((BlockData.ofRun m.M p₁ isorts).toLfp.idx ψ (xs.take R.g.nP)) Y →
        (BlockData.ofRun m.M p₁ isorts).toLfp.HFits ψ (xs.take R.g.nP) Y t₀ tc j fs →
        (∀ x ∈ w.getAppArgs.take nPcW, FvarsOk m₁.M ψ
          (rootVal (rootCtx p₁ env₁) (BlockData.ofRun m.M p₁ isorts).toLfp ψ (xs.take R.g.nP) Y
            (nlVal mC (rootCtx p₁ env₁) ns ψ xs (i0 + 1))) x) ∧
        FitsS ((Dc (genRecIdx R.rd r.2.1)).params (keyLv (Dc (genRecIdx R.rd r.2.1)) ψ us))
          (keyVals m₁.M ψ (w.getAppArgs.take nPcW)
            (rootVal (rootCtx p₁ env₁) (BlockData.ofRun m.M p₁ isorts).toLfp ψ (xs.take R.g.nP) Y
              (nlVal mC (rootCtx p₁ env₁) ns ψ xs (i0 + 1)))) ∧
        q.x bs ∈ˢ SetTheory.app ((Dc (genRecIdx R.rd r.2.1)).carrier
            (keyLv (Dc (genRecIdx R.rd r.2.1)) ψ us)
            (keyVals m₁.M ψ (w.getAppArgs.take nPcW)
              (rootVal (rootCtx p₁ env₁) (BlockData.ofRun m.M p₁ isorts).toLfp ψ (xs.take R.g.nP) Y
                (nlVal mC (rootCtx p₁ env₁) ns ψ xs (i0 + 1))))
            (mc (genRecIdx R.rd r.2.1)))
          (ptAt ((Dc (genRecIdx R.rd r.2.1)).u (mc (genRecIdx R.rd r.2.1))
            (keyLv (Dc (genRecIdx R.rd r.2.1)) ψ us)) (mkTower (q.is bs))) := by
    intro bs hbs Y hY hfY
    have hqx := genIhdS_x rfl hopD hxl (by rw [hfl, hnFx]) hr hql bs hbs.length_eq
    obtain ⟨hval, hwd⟩ := hsem Y hY fs hfY.2.1
    obtain ⟨hT, hI⟩ := walkPieces_readL hM (fun v hv => (hsFB v hv).1) (fun v hv => (hsFB v hv).2)
      (lo := p₁.nP) (hi := p₁.nP + p₁.k) (hσ Y) hFs hargsF hbsN hargsN hxl' hxE hidx
    have hfit' := (FitsS_of_heq (by simp [hxl']) hT bs).mp (hqtele bs hbs)
    have hfx := hfY.2.1.getD_mem hi empty
    change fs.getD r.1 empty ∈ˢ teleNth ((BlockData.ofRun m.M p₁ isorts).fields ψ tc j
      (List.take R.g.nP xs) ((BlockData.ofRun m.M p₁ isorts).toLfp.holes ψ (List.take R.g.nP xs) Y))
      r.1 (List.take r.1 fs) at hfx
    rw [hval] at hfx
    have hmx := appList_mem _ hfx hfit'
    rw [← hqx] at hmx
    obtain ⟨hFv, hWd⟩ := hwd bs hfit'
    have hw : w = Expr.mkAppN (.const ((Dc (genRecIdx R.rd r.2.1)).member
        (mc (genRecIdx R.rd r.2.1))) us) (w.getAppArgs.take nPcW ++ w.getAppArgs.drop nPcW) := by
      rw [hmem, ← hfn, List.take_append_drop, Expr.mkAppN_getApp]
    rw [hw] at hWd hmx hFv
    obtain ⟨hk1, -, hk3⟩ := contLeaf m₁ hDm₁ hmm (hBlk.lpsNodup _ hmm) hulq hlenPq hlenIq hWd
    rw [hk3] at hmx
    have hkv : keyVals m₁.M ψ (w.getAppArgs.take nPcW)
        (setFs (blockFrame (BlockData.ofRun m.M p₁ isorts).nP (BlockData.ofRun m.M p₁ isorts).k
          (xs.take R.g.nP) ((BlockData.ofRun m.M p₁ isorts).toLfp.holes ψ (xs.take R.g.nP) Y)
          (fs.take r.1)) (p₁.nP + p₁.k + r.1) bs) =
        keyVals m₁.M ψ (w.getAppArgs.take nPcW)
          (rootVal (rootCtx p₁ env₁) (BlockData.ofRun m.M p₁ isorts).toLfp ψ (xs.take R.g.nP) Y
            (nlVal mC (rootCtx p₁ env₁) ns ψ xs (i0 + 1))) :=
      List.map_congr_left fun x hx => eval_congr_σ (hagR Y bs) ρ₀ (hdsB x hx)
    have hiv : keyVals m₁.M ψ (w.getAppArgs.drop nPcW)
        (setFs (blockFrame (BlockData.ofRun m.M p₁ isorts).nP (BlockData.ofRun m.M p₁ isorts).k
          (xs.take R.g.nP) ((BlockData.ofRun m.M p₁ isorts).toLfp.holes ψ (xs.take R.g.nP) Y)
          (fs.take r.1)) (p₁.nP + p₁.k + r.1) bs) = q.is bs := by
      rw [hqis]; exact (hI bs (by rw [hfit'.length_eq, hlenB])).symm
    refine ⟨fun x hx => ?_, by rw [← hkv]; exact hk1, by rw [← hkv, ← hiv]; exact hmx⟩
    have hx' := hFv.of_subset (fun l hl => leaves_mkAppN_argS (List.mem_append_left _ hx) hl)
    exact FvarsOk.congr_σ (hagR Y bs) (by
      have := (hdsF x hx).2; rwa [rootCtx_hiAt] at this) hx'
  -- the node is live: its true frame, at the true carrier
  have hagT : ∀ l, l < p₁.nP + p₁.k →
      rootVal (rootCtx p₁ env₁) (BlockData.ofRun m.M p₁ isorts).toLfp ψ (xs.take R.g.nP)
        ((BlockData.ofRun m.M p₁ isorts).toLfp.carrier ψ (xs.take R.g.nP))
        (nlVal mC (rootCtx p₁ env₁) ns ψ xs (i0 + 1)) l =
      nlVal mC (rootCtx p₁ env₁) ns ψ xs (i0 + 1) l := by
    intro l hl
    unfold rootVal
    split
    · rename_i h
      have hm' : l - (rootCtx p₁ env₁).nP < (rootCtx p₁ env₁).names.length := by
        rw [rootCtx_names, rootCtx_nP]
        simp only [BlockShape.memberNames, List.length_map]
        have h1 := h.1; have := h.2; rw [rootCtx_hiAt] at this; rw [rootCtx_nP] at h1
        simp only [BlockShape.k] at this; omega
      have := htrue _ hm'
      rw [show (rootCtx p₁ env₁).nP + (l - (rootCtx p₁ env₁).nP) = l by
        rw [rootCtx_nP] at h ⊢; omega] at this
      unfold nlVal
      rw [hocc]
      exact this.symm
    · rfl
  have hkvT : keyVals m₁.M ψ (w.getAppArgs.take nPcW)
      (rootVal (rootCtx p₁ env₁) (BlockData.ofRun m.M p₁ isorts).toLfp ψ (xs.take R.g.nP)
        ((BlockData.ofRun m.M p₁ isorts).toLfp.carrier ψ (xs.take R.g.nP))
        (nlVal mC (rootCtx p₁ env₁) ns ψ xs (i0 + 1))) =
      keyVals m₁.M ψ (w.getAppArgs.take nPcW) (nlVal mC (rootCtx p₁ env₁) ns ψ xs (i0 + 1)) :=
    List.map_congr_left fun x hx => eval_congr_σ hagT ρ₀ (hdsB x hx)
  have hfitT : FitsS ((Dc (genRecIdx R.rd r.2.1)).params (keyLv (Dc (genRecIdx R.rd r.2.1)) ψ us))
      (keyVals m₁.M ψ (w.getAppArgs.take nPcW) (nlVal mC (rootCtx p₁ env₁) ns ψ xs (i0 + 1))) := by
    rw [← hkvT]; exact (hperY bs₀ hbs₀ _ (lfpTuple_mem _ _ _ _) hf).2.1
  have hlive : nlLive mC (rootCtx p₁ env₁) (BlockData.ofRun m.M p₁ isorts).toLfp R.g.nP ns ψ xs
      (i0 + 1) := by
    unfold nlLive
    rw [← nlKeyS_val mC (rootCtx p₁ env₁) R.g.nP ns ψ xs (Nat.succ_ne_zero i0), hDb, ← hψB,
      ← hkpB]
    exact hfitT
  -- the node's frame
  obtain ⟨hfrN, -, -, -, -, hancN⟩ := hok _ hu
  have hanc : anc = [] := by rcases hancN with ⟨h, -⟩ | ⟨h, -⟩ <;> exact h
  subst hanc
  cases hfrN with
  | frame hne' hhd hhdC hnd' hinst hblk hgrp' hctors hkty hwalk =>
  have F : FrameAt m₁ (rootCtx p₁ env₁) [] us (w.getAppArgs.take nPcW) grp
      (Dc (genRecIdx R.rd r.2.1)) :=
    ⟨hcovC, hDm₁, by have := hB.head; rw [hb'u, hDb] at this; exact this, hulq, hlenPq,
      by have := hB.key; rw [hb'u] at this; exact this, hnd', hinst, hgrp', hkty⟩
  have hplT : ∀ x ∈ w.getAppArgs.take nPcW,
      FvarsOk m₁.M ψ (nlVal mC (rootCtx p₁ env₁) ns ψ xs (i0 + 1)) x := by
    have h := htv (i0 + 1) (Nat.succ_pos _) (by omega) hlive
    rw [hB.hann] at h
    rw [hb'u] at h
    exact h
  -- the class's data are the node's
  have hlvC : (genCi R.g R.rd (genRecIdx R.rd r.2.1)).lvls.map (Level.eval ψ) = us.map (Level.eval ψ) :=
    map_eval_of_isEquivList ψ (ConLeche.targetClassMatch_true hCM).1
  have hlpC : (cvc (genRecIdx R.rd r.2.1)).levelParams = (Dc (genRecIdx R.rd r.2.1)).lps := by
    obtain ⟨-, -, hRd, -, -⟩ := mC.lfp_ok _ hTO.hD
    obtain ⟨cv, caps, hfC, hlpsC, -⟩ := hRd _ hmm
    obtain ⟨caps', hfI⟩ := hTO.hfind
    rw [hTO.hmem, hfI] at hfC
    injection hfC with hfC; injection hfC with h1
    rw [h1]; exact hlpsC
  have hψC : (genCls mC.M ψ R.g R.rd (BlockData.ofRun m.M p₁ isorts).toLfp Dc mc cvc).ψ
      (genRecIdx R.rd r.2.1) = keyLv (Dc (genRecIdx R.rd r.2.1)) ψ us := by
    rw [hψq]; unfold keyLv; rw [hlpC]; congr 1
  refine ⟨i0 + 1, Nat.succ_pos _, by omega, hocc, ?_, hlive, fun bs hbs Y hY hfY => ?_⟩
  · rw [hb'u]
    exact ⟨hmq, by
      rw [show (R.g.cls.getD (genClsOf R.rd (genRecIdx R.rd r.2.1)) default).ind = n from hnM.symm]
      exact hgrp, hCM⟩
  rw [hmc'] at hfY
  obtain ⟨hplY, hfitY, hmemY⟩ := hperY bs hbs Y hY hfY
  have hidxY : ∀ c', c' < (Dc (genRecIdx R.rd r.2.1)).k →
      (Dc (genRecIdx R.rd r.2.1)).idx (keyLv (Dc (genRecIdx R.rd r.2.1)) ψ us)
        (keyVals m₁.M ψ (w.getAppArgs.take nPcW)
          (rootVal (rootCtx p₁ env₁) (BlockData.ofRun m.M p₁ isorts).toLfp ψ (xs.take R.g.nP) Y
            (nlVal mC (rootCtx p₁ env₁) ns ψ xs (i0 + 1)))) c' =
      (Dc (genRecIdx R.rd r.2.1)).idx (keyLv (Dc (genRecIdx R.rd r.2.1)) ψ us)
        (keyVals m₁.M ψ (w.getAppArgs.take nPcW) (nlVal mC (rootCtx p₁ env₁) ns ψ xs (i0 + 1)))
        c' := fun c' hc' =>
    F.n2_idx hoff₁ (fun l hl => by
        unfold rootVal; rw [ite_eq_right (by simpa using hl)])
      (fun x hx => ⟨hplY x hx, F.keyArgsWD hoff₁ hne' hplY x hx⟩)
      (fun x hx => ⟨hplT x hx, F.keyArgsWD hoff₁ hne' hplT x hx⟩) hfitY hfitT hc'
  have hidxF : ∀ c', c' < (Dc (genRecIdx R.rd r.2.1)).N →
      (Dc (genRecIdx R.rd r.2.1)).idx (nlψ (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) ns ψ
        (i0 + 1)) (nlKey mC ns ψ (i0 + 1)
          (rootVal (rootCtx p₁ env₁) (BlockData.ofRun m.M p₁ isorts).toLfp ψ (xs.take R.g.nP) Y
            (nlVal mC (rootCtx p₁ env₁) ns ψ xs (i0 + 1)))) c' =
      (Dc (genRecIdx R.rd r.2.1)).idx (nlψ (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) ns ψ
        (i0 + 1)) (nlFr mC (rootCtx p₁ env₁) R.g.nP ns ψ xs (i0 + 1)) c' := by
    intro c' hc'
    rw [← nlKeyS_val mC (rootCtx p₁ env₁) R.g.nP ns ψ xs (Nat.succ_ne_zero i0), ← hψB, ← hkpB,
      ← hkpB]
    exact hidxY c' (by rw [← hBlk.wid]; exact hc')
  rw [hDb]
  refine ⟨?_, ?_, hidxF, ?_⟩
  · rw [hB.hann, hb'u]; exact hplY
  · rw [← hψB, ← hkpB]; exact hfitY
  · rw [hmq']
    have hfitY' : FitsS ((Dc (genRecIdx R.rd r.2.1)).params
        (nlψ (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) ns ψ (i0 + 1)))
        (nlKey mC ns ψ (i0 + 1)
          (rootVal (rootCtx p₁ env₁) (BlockData.ofRun m.M p₁ isorts).toLfp ψ (xs.take R.g.nP) Y
            (nlVal mC (rootCtx p₁ env₁) ns ψ xs (i0 + 1)))) := by
      rw [← hψB, ← hkpB]; exact hfitY
    have hkeyLen : (nlKey mC ns ψ (i0 + 1)
        (rootVal (rootCtx p₁ env₁) (BlockData.ofRun m.M p₁ isorts).toLfp ψ (xs.take R.g.nP) Y
          (nlVal mC (rootCtx p₁ env₁) ns ψ xs (i0 + 1)))).length =
        (Dc (genRecIdx R.rd r.2.1)).nP := by
      simpa using hfitY'.length_eq
    have hcar : (lfpSClause (Dc (genRecIdx R.rd r.2.1))
        (nlψ (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) ns ψ (i0 + 1))
        ((Dc (genRecIdx R.rd r.2.1)).idx
          (nlψ (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) ns ψ (i0 + 1))
          (nlFr mC (rootCtx p₁ env₁) R.g.nP ns ψ xs (i0 + 1)))).carrier
          (frOf (Dc (genRecIdx R.rd r.2.1)).nP
            (nlKey mC ns ψ (i0 + 1)
              (rootVal (rootCtx p₁ env₁) (BlockData.ofRun m.M p₁ isorts).toLfp ψ (xs.take R.g.nP) Y
                (nlVal mC (rootCtx p₁ env₁) ns ψ xs (i0 + 1))))) (mc (genRecIdx R.rd r.2.1)) =
        (Dc (genRecIdx R.rd r.2.1)).carrier
          (nlψ (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) ns ψ (i0 + 1))
          (nlKey mC ns ψ (i0 + 1)
            (rootVal (rootCtx p₁ env₁) (BlockData.ofRun m.M p₁ isorts).toLfp ψ (xs.take R.g.nP) Y
              (nlVal mC (rootCtx p₁ env₁) ns ψ xs (i0 + 1)))) (mc (genRecIdx R.rd r.2.1)) := by
      refine Eq.trans ?_ (congrFun (lfpSClauseS_carrier_list hkeyLen rfl) _)
      exact ConLeche.SetTheory.lfpTuple_congr_Is (fun c' hc' => (hidxF c' hc').symm)
        (by rw [hBlk.wid]; exact hmm)
    rw [hcar]
    show _ ∈ˢ SetTheory.app _ (ptAt ((genCls mC.M ψ R.g R.rd (BlockData.ofRun m.M p₁ isorts).toLfp
      Dc mc cvc).u (genRecIdx R.rd r.2.1)) (mkTower (q.is bs)))
    rw [TgtCls.u, hDq, hmq', hψC, ← hkpB, ← hψB]
    exact hmemY

end ConLeche.Model
