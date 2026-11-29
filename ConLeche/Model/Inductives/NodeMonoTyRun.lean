module

public import ConLeche.Model.Inductives.NodeMonoRun
public import ConLeche.Model.Inductives.NodePlacedRun
public import ConLeche.Model.Inductives.GenWalkDomOutRun
import ConLeche.Model.Inductives.StackHolePt
import ConLeche.Model.Inductives.BlockInstallS
import ConLeche.Model.Inductives.BlockOffS
import ConLeche.Model.Inductives.GenOutLive
import ConLeche.Model.Inductives.GenNodeFamFit
import ConLeche.Model.Inductives.ContCoverS
import ConLeche.Model.Inductives.ContKeyS
import ConLeche.Verify.Cached.Erase
import ConLeche.Verify.Inductives.GenRecScoped
import ConLeche.Verify.Inductives.GenNodeFacts
import ConLeche.Model.Inductives.GenParamsLive
import ConLeche.Model.Inductives.BlockFormersS

public section

/-!
# The listed nodes' monotonicity at the run (task NOTERM, Gen bulk X4)

`nodeMonoTyS_run`: at the block install's run, every live derived node of a node list of walk
nodes (`genNodeList_forest`) is monotone at the typed valuations (`NodeMonoTyS`), by
`nodeMonoTyS_of_walk` at a model `m₁` of the formers' environment.  The model is chosen to agree
with the constructors' model `mC` on the whole formers' environment (`blockFormers_agreeC`: the
formers valued by their true leaves, `blockFormers_real`), so the key and its leaves read alike
in both (`eval_congr_M`).  Its other premises:

* **the node bridges** (`nodeBridgeS_run`, `NodeBridgeS`): the node's selected block is a block
  of `m₁` (the container is an old inductive, `ContCoverS`), holding the frame's head, at the
  key's counts and levels;
* **the true valuation places the key** (`genRun_nodePlaced_fit`, read in `m₁`);
* **its stack's holes never hold the point** (`hptT`): a member hole is its hole value at the
  block's carrier (`nodeValS_member_holeVal`, `holeVal_carrier_ptFree`), a frame hole by
  `stackHole_ptFree`.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory ConLeche.SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal BlockShape TargetMajor
  GenRecRun NestCtx NestHole NestFieldKind PosTree PosNodeOk pureOps mkFEnv ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

variable {env env₁ : Env} {block : List ConstantInfo} {p p₁ : BlockShape} {isRec : Bool}
  {sortsss : List (List (List Level))} {kinds : List (List (List NestFieldKind))}
  {nfs : List (List Expr)} {pos : ConLeche.NestState} {nb : Bool}
  {out : List (ConstantVal × TargetMajor × List Expr)}

/-! ## The walk's model -/

/-- **A model of the formers' environment agreeing with the constructors' model on it**: the
formers valued by their true leaves (`blockFormers_real`), which the constructors' model holds at
the members' names. -/
theorem blockFormers_agreeC (m : EnvModelS V env) (hoff : OffBase env m.M)
    (hcov : LfpCover m [])
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    (hresM : ∀ ms ∈ p.members, ConLeche.reservedBasisNames.contains ms.cvT.name = false)
    (hnd : p.memberNames.Nodup) (isorts : List (List Level)) {envC : Env}
    (mC : EnvModelS V envC) (hagC : AgreeOn env m.M mC.M)
    (hformC : ∀ c, c < p₁.k →
      mC.M (blkMem p₁ c).cvT.name = (BlockDataS.ofRun m.M p₁ isorts).formerLeaf c) :
    ∃ m₁ : EnvModelS V env₁, AgreeOn env₁ m₁.M mC.M ∧ m₁.lfpBlocks = m.lfpBlocks ∧
      OffBase env₁ m₁.M ∧ LfpCover m₁ p₁.memberNames := by
  obtain ⟨m₁, hag, hL, hoff₁, hcov₁, hval⟩ :=
    blockFormers_real m hoff hcov hInd hAt hlps hresM hnd isorts
  refine ⟨m₁, fun n hn => ?_, hL, hoff₁, hcov₁⟩
  have hnd₁ : p₁.memberNames.Nodup := by rw [(blockInds_keeps hInd).2.2.2.1]; exact hnd
  cases hc : p₁.memberNames.contains n with
  | false =>
    have he : (env.find? n).isSome = true := by rw [← blockInds_find_off hInd hAt hc]; exact hn
    exact (hag n he).symm.trans (hagC n he)
  | true =>
    obtain ⟨c, hck, -, hname, -⟩ := blockInds_find_member hInd hAt hnd₁ hc
    have hn' : (blkMem p₁ c).cvT.name = n := by
      rw [← hname]; exact (blockMemberAt hInd hAt hck).name
    rw [← hn', hval c hck, hformC c hck]

/-! ## The node bridges -/

/-- A term's leaves placed alike in two models agreeing on an environment its leaves' types
resolve in. -/
theorem fvarsOk_congr_M {env : Env} {M M' : Name → List Nat → V} (hM : AgreeOn env M M')
    {φ : Name → Nat} {σ : Nat → V} {x : Expr}
    (hres : ∀ l ∈ x.fvarLeaves, ConLeche.Verify.Res env l.2) :
    FvarsOk M φ σ x ↔ FvarsOk M' φ σ x := by
  have h : ∀ l ∈ x.fvarLeaves, eval M φ σ ρ₀ l.2 = eval M' φ σ ρ₀ l.2 ∧
      (WellDenoted M φ σ ρ₀ l.2 ↔ WellDenoted M' φ σ ρ₀ l.2) := fun l hl =>
    ⟨eval_congr_M hM ρ₀ (hres l hl), WD_congr_M hM ρ₀ (hres l hl)⟩
  constructor
  · intro hx l hl
    obtain ⟨he, hw⟩ := h l hl
    obtain ⟨hm, hwd, hty⟩ := hx l hl
    exact ⟨he ▸ hm, hw.mp hwd, he ▸ hty⟩
  · intro hx l hl
    obtain ⟨he, hw⟩ := h l hl
    obtain ⟨hm, hwd, hty⟩ := hx l hl
    exact ⟨he ▸ hm, hw.mpr hwd, he ▸ hty⟩

/-- The `frame` rule's head container and key checks, inverted. -/
theorem posD_frame_keyS {env : Env} {ctx : NestCtx} {prog : List NestHole} {us : List Level}
    {ds : List Expr} {grp : List (Name × Expr)} {ts : List PosTree}
    (h : ConLeche.PosD (pureOps .verified) env ctx (.frame prog us ds grp) ts) :
    (∃ L, ConLeche.nestContainer ctx (grp.headD default).1 = some (ds.length, L)) ∧
    ∀ p ∈ grp, ConLeche.familyKeyCheck (pureOps .verified) env ctx.find? (ctx.hiAt prog.length)
      p.1 us ds = .ok () := by
  cases h with
  | frame _ _ hhdC _ _ _ _ _ hkty _ => exact ⟨hhdC, hkty⟩

/-- **The node bridges at a node list of walk nodes** (`NodeBridgeS`, see the module docstring):
at a model `m₁` of the walk's environment covering every stored inductive off the walk's members
and agreeing with the list's model `mC` on that environment, whose blocks are `mC`'s but for
blocks of members. -/
theorem nodeBridgeS_of {envC : Env} {m₁ : EnvModelS V env₁} {mC : EnvModelS V envC}
    {ctx : NestCtx} {ex : List Name} (hcov₁ : LfpCover m₁ ctx.names)
    (hfind : ∀ n, ctx.find? n = env₁.find? n) (hcovC : LfpCover mC ex)
    (hsubL : ∀ D ∈ m₁.lfpBlocks, D ∈ mC.lfpBlocks)
    (hnew : ∀ D ∈ mC.lfpBlocks, D ∉ m₁.lfpBlocks → ∀ n ∈ D.names, ctx.names.contains n = true)
    (hfindC : ∀ n cv caps, env₁.find? n = some (.indInfo cv caps) →
      envC.find? n = some (.indInfo cv caps))
    (hag : AgreeOn env₁ m₁.M mC.M) (hS₁ : ConLeche.Verify.StoredFacts env₁)
    (hbase : ∀ hs, ConLeche.nestHoles ctx = some hs → ∀ a ∈ ctx.params ++ hs,
      ∀ l ∈ a.fvarLeaves, ConLeche.Verify.Res env₁ l.2 ∧ l.2.looseBVarsBounded 0 = true)
    (DB : LfpDatumS V) {ns : List PosTree} (ψ : Name → Nat)
    (hok : ∀ t ∈ ns, PosNodeOk (pureOps .verified) env₁ ctx t)
    (hleaf : ∀ t ∈ ns, ConLeche.NodeLeafOk (pureOps .verified) env₁ ctx t) :
    ∀ b, 0 < b → b ≤ ns.length → NodeBridgeS m₁ mC ctx DB ns ψ b := by
  intro b hb0 hbl
  have ht := getD_mem_of_lt hb0 hbl
  have hb : b ≠ 0 := by omega
  have hcovS : ContCoverS m₁ ctx := contCoverS_of hcov₁ hfind fun n hn hm => by
    have : ctx.names.contains n = true := List.elem_eq_true_of_mem hm
    rw [this] at hn; exact Bool.noConfusion hn
  obtain ⟨hfr, hmemC, -, -, hdsS, hanc⟩ := hok _ ht
  obtain ⟨D₁, hD₁, mm, hmm, hmC, mm₀, hmm₀, hm₀⟩ := frame_keyBlockS hcovS hmemC hfr
  obtain ⟨cv, caps, hf⟩ := LfpCover.member_find hD₁ hmm
  have hall₁ := hcov₁.all D₁ hD₁ mm hmm cv caps hf
  have hmemN : ∀ i, i < D₁.k → D₁.member i ∈ D₁.names := fun i hi => by
    unfold LfpDatumS.member
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [hcov₁.len D₁ hD₁]; exact hi), Option.getD_some]
    exact List.getElem_mem _
  rw [hmC] at hf
  obtain ⟨hDs, hDsn, hCs⟩ := lfpSel_spec hcovC DB (hsubL D₁ hD₁) (hmC ▸ hmemN mm hmm)
    (hfindC _ _ _ hf)
  have hDs₁ : lfpSel mC DB (ns.getD (b - 1) default).key.cname ∈ m₁.lfpBlocks := by
    by_cases hn : lfpSel mC DB (ns.getD (b - 1) default).key.cname ∈ m₁.lfpBlocks
    · exact hn
    · exfalso
      have h1 := hnew _ hDs hn _ hCs
      have h2 := hcov₁.fresh D₁ hD₁ mm hmm
      rw [hmC] at h2
      exact h2 (List.elem_iff.mp h1)
  have hnl : nlDbS mC DB ns b = lfpSel mC DB (ns.getD (b - 1) default).key.cname := by
    unfold nlDbS; rw [ite_eq_right hb]
  have hnames := hDsn.trans hall₁
  -- the frame's head
  have hhead : ∃ mm', mm' < (nlDbS mC DB ns b).k ∧
      (nlDbS mC DB ns b).member mm' = ((ns.getD (b - 1) default).grp.headD default).1 := by
    rw [hnl]
    exact lfp_mem_names hcovC hDs (by rw [hnames, ← hm₀]; exact hmemN mm₀ hmm₀)
  obtain ⟨hne, -, hinst, -⟩ := posD_frame_invS hfr
  obtain ⟨⟨L, hC⟩, hkty⟩ := posD_frame_keyS hfr
  obtain ⟨nI, hnI⟩ := hinst _ (ConLeche.headD_mem_of_ne_nil hne)
  have hcnt : (ns.getD (b - 1) default).key.lvls.length = (nlDbS mC DB ns b).lps.length ∧
      (ns.getD (b - 1) default).key.ds.length = (nlDbS mC DB ns b).nP := by
    obtain ⟨mm', hmm', hm'⟩ := hhead
    rw [← hm'] at hC hnI
    obtain ⟨h1, h2, -⟩ := contHeadAt (hnl ▸ hDs₁) hmm' hcovS hC hnI rfl
    exact ⟨h1, h2⟩
  -- the key's leaves resolve and are bvar-closed
  have hres : ∀ x ∈ (ns.getD (b - 1) default).key.ds, ∀ l ∈ x.fvarLeaves,
      ConLeche.Verify.Res env₁ l.2 ∧ l.2.looseBVarsBounded 0 = true := fun x hx l hl =>
    stackLeaf_good hS₁ (funext hfind) hbase (hleaf _ ht).1 l ((hleaf _ ht).2 x hx l hl)
  have hdsW : ∀ a ∈ (ns.getD (b - 1) default).key.ds,
      Expr.WScoped (ctx.hiAt (ns.getD (b - 1) default).anc.length) a := by
    intro a ha
    rcases hanc with ⟨he, -⟩ | ⟨he, hw⟩
    · rw [he]; exact (hdsS a ha).1
    · rw [he]; exact (hw a ha).2
  -- the key's parameters resolve (its certificates)
  have hdsR : ∀ a ∈ (ns.getD (b - 1) default).key.ds, ConLeche.Verify.Res env₁ a := by
    obtain ⟨q, hq, hqC⟩ := List.mem_map.mp hmemC
    have hk := hkty q hq
    rw [hqC] at hk
    obtain ⟨_, _, hsp⟩ := familyKeyCheck_invS (by rw [hfind]; exact hf) hk
    intro a ha
    obtain ⟨ta, hta⟩ := CertsF.infer (checkSpineAt_certsS hsp) a ha
    exact res_of_rnf (Infer.rnf hta rfl) fun l hl => (hres a ha l hl).1
  refine
    { hD := hnl ▸ hDs₁
      head := hhead
      hul := hcnt.1
      hlenP := hcnt.2
      key := fun x hx => ⟨ConLeche.Expr.bvarB_le (Nat.le_of_eq (hdsS x hx).2), hdsW x hx,
        fun l hl => (hres x hx l hl).2⟩
      hψ := ?_
      hkp := fun σ => List.map_congr_left fun x hx => eval_congr_M hag ρ₀ (hdsR x hx)
      hann := fun σ => ⟨fun h x hx => (fvarsOk_congr_M hag fun l hl => (hres x hx l hl).1).mpr
          (h x hx),
        fun h x hx => (fvarsOk_congr_M hag fun l hl => (hres x hx l hl).1).mp (h x hx)⟩ }
  unfold nlψS nodeψS keyLvS
  rw [ite_eq_right hb, hnl, lpsOf_blk hcovC hDs hCs]

/-! ## The stack at the walk's model -/

section Stack

variable {envC : Env} {m₁ : EnvModelS V env₁} {mC : EnvModelS V envC} {ctx : NestCtx}

/-- **A checked stack's keys resolve** at the walk's environment (their certificates, the
stack's leaves resolving, `stackLeaf_good`), and so do their containers. -/
theorem stackKey_res (hS₁ : ConLeche.Verify.StoredFacts env₁)
    (hfind : ∀ n, ctx.find? n = env₁.find? n)
    (hbase : ∀ hs, ConLeche.nestHoles ctx = some hs → ∀ a ∈ ctx.params ++ hs,
      ∀ l ∈ a.fvarLeaves, ConLeche.Verify.Res env₁ l.2 ∧ l.2.looseBVarsBounded 0 = true)
    {prog : List NestHole} (hS : ConLeche.StackOk (pureOps .verified) env₁ ctx prog) :
    ∀ hk ∈ prog, (env₁.find? hk.key.cname).isSome = true ∧
      ∀ x ∈ hk.key.ds, ConLeche.Verify.Res env₁ x := by
  intro hk hkm
  obtain ⟨j, hj⟩ := List.getElem?_of_mem (List.mem_reverse.mpr hkm)
  obtain ⟨-, ⟨⟨cty, hnI⟩, -⟩, hkty, hds⟩ := hS j hk hj
  obtain ⟨cvC, capsC, tyC, hfC0, -, -⟩ := ConLeche.nestInstType_inv hnI
  refine ⟨by rw [← hfind, hfC0]; rfl, fun a ha => ?_⟩
  obtain ⟨_, _, hsp⟩ := familyKeyCheck_invS hfC0 hkty
  obtain ⟨ta, hta⟩ := CertsF.infer (checkSpineAt_certsS hsp) a ha
  exact res_of_rnf (Infer.rnf hta rfl) fun l hl =>
    (stackLeaf_good hS₁ (funext hfind) hbase hS l ((hds a ha).2.2 l hl)).1

/-- **The stack's leaves placed at its true valuation, their types read in the walk's model**
(`stackPlacedS_of` at `m₁`, the hole values in `mC`, the two models agreeing on the walk's
environment). -/
theorem stackPlacedS_walk (hoff₁ : OffBase env₁ m₁.M) (hag : AgreeOn env₁ m₁.M mC.M)
    (hS₁ : ConLeche.Verify.StoredFacts env₁) (hfind : ∀ n, ctx.find? n = env₁.find? n)
    (hpar : ∀ x ∈ ctx.params, ConLeche.ScB ctx.nP x)
    (hbase : ∀ hs, ConLeche.nestHoles ctx = some hs → ∀ a ∈ ctx.params ++ hs,
      ∀ l ∈ a.fvarLeaves, ConLeche.Verify.Res env₁ l.2 ∧ l.2.looseBVarsBounded 0 = true)
    {ψ : Name → Nat} {xs : List V} (hbaseC : StackBasePlacedS mC.M mC.M ψ ctx xs)
    {prog : List NestHole} (hsc : ConLeche.ProgScB ctx prog)
    (hS : ConLeche.StackOk (pureOps .verified) env₁ ctx prog) :
    StackPlacedS m₁.M mC.M ψ (pureOps .verified) env₁ ctx prog xs := by
  have hR := stackKey_res hS₁ hfind hbase hS
  refine stackPlacedS_of m₁ hoff₁ hfind hpar hsc hS (fun hs hhs x hx => ?_)
    (fun hk hk' => (hag _ (hR hk hk').1).symm)
    (fun hk hk' x hx σ => (eval_congr_M hag ρ₀ ((hR hk hk').2 x hx)).symm)
  obtain ⟨h1, h2, h3⟩ := hbaseC hs hhs x hx
  exact ⟨h1, h2, (fvarsOk_congr_M hag fun l hl => (hbase hs hhs x hx l hl).1).mpr h3⟩

/-- **The stack's holes never hold the point above `Prop`** (`hptT`'s form), from the member
holes' (`hmem`): a frame hole is its container applied to its key at the true valuation
(`nodeValS_frame`), read in the walk's model, where `stackHole_ptFree` applies. -/
theorem stack_ptFree (hoff₁ : OffBase env₁ m₁.M) (hcov : ContCoverS m₁ ctx)
    (hag : AgreeOn env₁ m₁.M mC.M) (hS₁ : ConLeche.Verify.StoredFacts env₁)
    (hpar : ∀ x ∈ ctx.params, ConLeche.ScB ctx.nP x)
    (hbase : ∀ hs, ConLeche.nestHoles ctx = some hs → ∀ a ∈ ctx.params ++ hs,
      ∀ l ∈ a.fvarLeaves, ConLeche.Verify.Res env₁ l.2 ∧ l.2.looseBVarsBounded 0 = true)
    {ψ : Name → Nat} {xs : List V} {prog : List NestHole} (hsc : ConLeche.ProgScB ctx prog)
    (hS : ConLeche.StackOk (pureOps .verified) env₁ ctx prog)
    (hP : StackPlacedS m₁.M mC.M ψ (pureOps .verified) env₁ ctx prog xs)
    (hmem : ∀ t, t < ctx.names.length → ∀ vs : List V, vs.length = ctx.nIdxs.getD t 0 →
      ¬ (pt : V) ∈ˢ appList (nodeValS mC.M ψ ctx prog xs (ctx.nP + t)) vs)
    (hw : ctx.sort.eval ψ ≠ 0) :
    ∀ (i : Nat) (vs : List V), HoleQS ctx prog i vs.length →
      ¬ (pt : V) ∈ˢ appList (nodeValS mC.M ψ ctx prog xs i) vs := by
  intro i vs hq
  rcases hq with ⟨t, ht, rfl, hn⟩ | ⟨j, hk, hj, rfl, hn⟩
  · exact hmem t ht vs hn
  obtain ⟨hb, hSk, hkty, hds⟩ := hS j hk hj
  have hR := stackKey_res hS₁ hcov.find hbase hS hk
    (List.mem_reverse.mp (List.mem_of_getElem? hj))
  have hjH : ctx.hiAt 0 + j = ctx.hiAt j := by simp only [NestCtx.hiAt]; omega
  rw [hjH, nodeValS_frame mC.M ψ hpar hsc xs hj
    (fun x hx => Expr.WScoped.mono (by omega) (hds x hx).1), eval_const,
    ← hag _ hR.1, List.map_congr_left fun x hx => (eval_congr_M hag ρ₀ (hR.2 x hx)).symm]
  refine stackHole_ptFree m₁ hoff₁ hcov hSk hkty (fun x hx => ⟨?_, (hds x hx).1, fun l hl => ?_⟩)
    (fun x hx l hl => hP l ((hds x hx).2.2 l hl)) hw hn
  · exact ConLeche.Expr.bvarB_le (Nat.le_of_eq (hds x hx).2.1)
  · exact (stackLeaf_good hS₁ (funext hcov.find) hbase hS l ((hds x hx).2.2 l hl)).2

end Stack

/-- **The group of a node's frame is its whole block** (`FrameAtS.grp_iff`, the block as wide
as its members). -/
theorem inGrpS_of_frame {m₁ : EnvModelS V env₁} {ctx : NestCtx} (hcov : ContCoverS m₁ ctx)
    {prog : List NestHole} {us : List Level} {ds : List Expr} {grp : List (Name × Expr)}
    {ts : List PosTree} {D : LfpDatumS V} (hD : D ∈ m₁.lfpBlocks)
    (hhead : ∃ mm, mm < D.k ∧ D.member mm = (grp.headD default).1)
    (hul : us.length = D.lps.length) (hlenP : ds.length = D.nP)
    (hkey : KeyArgsOkS ds (ctx.hiAt prog.length))
    (hfr : ConLeche.PosD (pureOps .verified) env₁ ctx (.frame prog us ds grp) ts) :
    ∀ c, c < D.N → InGrpS D grp c := by
  cases hfr with
  | frame hne hhd hhdC hnd hinst hblk hgrp hctors hkty hwalk =>
  have F : FrameAtS m₁ ctx prog us ds grp D :=
    ⟨hcov, hD, hhead, hul, hlenP, hkey, hnd, hinst, hgrp, hkty⟩
  intro c hc
  have hk : c < D.k := by rw [← (hcov.block D hD).wid]; exact hc
  exact ⟨hk, (F.grp_iff _).mpr (F.member_mem hk)⟩

/-! ## At the run -/

section Run

variable {isorts : List (List Level)}

/-- **The run's member holes never hold the point above `Prop`**: at a fit of the generator's
prefix, a member hole's true value is its hole value at the block's carrier
(`nodeValS_member_holeVal`), whose items are pairs (`holeVal_carrier_ptFree`). -/
theorem genRun_memberHole_ptFree (m : EnvModelS V env)
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    {envC : Env} (mC : EnvModelS V envC) (hagC : AgreeOn env m.M mC.M)
    (hDB : (BlockDataS.ofRun m.M p₁ isorts).toLfp ∈ mC.lfpBlocks)
    (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p₁ nb pos block out)
    (hg : ConLeche.ClassGenScoped R.g) (ψ : Name → Nat) {xs : List V}
    (hfit : FitsS (openTele mC.M ψ ρ₀ σ₀ 0 R.g.pre) xs) (hw : R.ctx.sort.eval ψ ≠ 0)
    (prog : List NestHole) :
    ∀ t, t < R.ctx.names.length → ∀ vs : List V, vs.length = R.ctx.nIdxs.getD t 0 →
      ¬ (pt : V) ∈ˢ appList (nodeValS mC.M ψ R.ctx prog xs (R.ctx.nP + t)) vs := by
  intro t ht vs hvs
  have h0 : 0 < p₁.k := R.hk
  have hF0 := blockFormer_facts hInd hAt hlps h0
  have hps := genParamsLive_member R hg m.M mC.M hagC hF0.1 hF0.2.1 isorts ψ xs hfit
  obtain ⟨-, -, -, -, hctx, -⟩ := ConLeche.genRun_ctx R
  have hparR : ∀ (i : Nat) (x : Expr), R.ctx.params[i]? = some x → ∃ ty, x = .fvar i ty :=
    fun i x h => (hg.params i x h).imp fun _ h => h.1
  have hplen := R.ctx_params_length.1
  have hnP : R.ctx.nP = p₁.nP := by rw [hctx]; rfl
  have hgnP : R.g.nP = p₁.nP := rfl
  have hxs : R.ctx.nP ≤ xs.length := by
    have := hps.length_eq; simp only [List.length_take] at this
    have h2 : (BlockDataS.ofRun m.M p₁ isorts).toLfp.nP = p₁.nP := rfl
    omega
  have hnames : R.ctx.names = p₁.memberNames := by rw [hctx]; rfl
  have htk : t < p₁.k := by
    rw [hnames] at ht; simpa [BlockShape.memberNames, BlockShape.k] using ht
  rw [nodeValS_member_holeVal mC hDB ψ R.ctx prog xs hparR (hplen.trans hnP.symm) hxs ht htk
    (by rw [hnames]; rfl) (by rw [hctx]; rfl) (by rw [hnP, ← hgnP]; exact hps)]
  refine holeVal_carrier_ptFree (mC.lfp_ok _ hDB).1.kN ?_ htk ?_
  · have hs : R.ctx.sort = p₁.resSort := by rw [hctx]; rfl
    rw [hs] at hw; exact hw
  · rw [hvs]
    have hi : R.ctx.nIdxs = p₁.nIdxs := by rw [hctx]; rfl
    have htl : t < p₁.members.length := htk
    rw [hi]
    simp only [BlockShape.nIdxs, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem htl, Option.map_some, Option.getD_some]
    show p₁.members[t].nIdx = (blkMem p₁ t).nIdx
    simp only [blkMem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htl, Option.getD_some]

/-- **The run's facts the walk's model reads** (the shared setup of `nodeBridgeS_run` and
`nodeMonoTyS_run`). -/
theorem genRun_walkFacts (hN : NatFacts env)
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
      (mkFEnv (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) p₁ nb pos block out) :
    ConLeche.ClassGenScoped R.g ∧ ConLeche.Verify.StoredFacts env₁ ∧
      (∀ n, R.ctx.find? n = env₁.find? n) ∧ R.ctx.names = p₁.memberNames ∧
      (∀ n cv caps, env₁.find? n = some (.indInfo cv caps) →
        (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁).find? n = some (.indInfo cv caps)) ∧
      ∀ hs, ConLeche.nestHoles R.ctx = some hs → ∀ a ∈ R.ctx.params ++ hs,
        ∀ l ∈ a.fvarLeaves, ConLeche.Verify.Res env₁ l.2 ∧ l.2.looseBVarsBounded 0 = true := by
  have hg := blockGenScoped m₁.wf mC.wf hInd hAt hlps hCtors hPos R
  have hS₁ := EnvModelS.storedFacts m₁ (natFacts_formers hN hInd hAt hresM)
  have hx := envExt_blockCtors hS₁ hCtors
  obtain ⟨-, -, -, -, hctx, -⟩ := ConLeche.genRun_ctx R
  refine ⟨hg, hS₁, fun n => by rw [hctx]; rfl, by rw [hctx]; rfl,
    fun n cv caps h => hx.find _ _ h,
    genRun_baseLeaves R hg (blockFormers_scB hInd hAt hlps) (blockFormers_res hInd hAt hlps hnd)⟩

/-- **THE NODE BRIDGES AT THE RUN** (`NodeBridgeS` at every listed node, see the module
docstring): at a model `m₁` of the formers' environment agreeing with `mC` on it, recording the
pre-block blocks (`blockFormers_agreeC`). -/
theorem nodeBridgeS_run (m : EnvModelS V env) (hN : NatFacts env)
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    (hresM : ∀ ms ∈ p.members, ConLeche.reservedBasisNames.contains ms.cvT.name = false)
    (hnd : p.memberNames.Nodup)
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss)
    (hPos : ConLeche.PositivityRun (pureOps .verified) env₁ env₁.find? p₁ kinds nfs pos)
    (mC : EnvModelS V (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁))
    (hLC : mC.lfpBlocks = (BlockDataS.ofRun m.M p₁ isorts).toLfp :: m.lfpBlocks)
    (hcovC : LfpCover mC [])
    (m₁ : EnvModelS V env₁) (hag₁ : AgreeOn env₁ m₁.M mC.M) (hL₁ : m₁.lfpBlocks = m.lfpBlocks)
    (hcov₁ : LfpCover m₁ p₁.memberNames)
    (R : GenRecRun .verified (mkFEnv env₁) env₁
      (mkFEnv (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) p₁ nb pos block out)
    (ψ : Name → Nat) {ns : List PosTree}
    (hok : ∀ t ∈ ns, PosNodeOk (pureOps .verified) env₁ R.ctx t)
    (hleaf : ∀ t ∈ ns, ConLeche.NodeLeafOk (pureOps .verified) env₁ R.ctx t) :
    ∀ b, 0 < b → b ≤ ns.length →
      NodeBridgeS m₁ mC R.ctx (BlockDataS.ofRun m.M p₁ isorts).toLfp ns ψ b := by
  obtain ⟨-, hS₁, hfind, hnames, hfindC, hbase⟩ :=
    genRun_walkFacts hN hInd hAt hlps hresM hnd hCtors hPos mC m₁ R
  refine nodeBridgeS_of (hnames ▸ hcov₁) hfind hcovC
    (fun D hD => by rw [hLC]; rw [hL₁] at hD; exact List.mem_cons_of_mem _ hD)
    (fun D hD hn n hnD => ?_) hfindC hag₁ hS₁ hbase _ ψ hok hleaf
  rw [hLC] at hD
  rcases List.mem_cons.mp hD with rfl | hD
  · rw [hnames]; exact List.elem_eq_true_of_mem hnD
  · exact absurd (hL₁ ▸ hD) hn

/-- **THE LISTED NODES' MONOTONICITY AT THE RUN** (see the module docstring): at every fit of
the generator's prefix, every live derived node of a node list of walk nodes is monotone at the
typed valuations. -/
theorem nodeMonoTyS_run (m : EnvModelS V env) (hoff : OffBase env m.M) (hN : NatFacts env)
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    (hresM : ∀ ms ∈ p.members, ConLeche.reservedBasisNames.contains ms.cvT.name = false)
    (hnd : p.memberNames.Nodup)
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss)
    (hPos : ConLeche.PositivityRun (pureOps .verified) env₁ env₁.find? p₁ kinds nfs pos)
    (mC : EnvModelS V (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁))
    (hagC : AgreeOn env m.M mC.M)
    (hLC : mC.lfpBlocks = (BlockDataS.ofRun m.M p₁ isorts).toLfp :: m.lfpBlocks)
    (hcovC : LfpCover mC [])
    (m₁ : EnvModelS V env₁) (hag₁ : AgreeOn env₁ m₁.M mC.M) (hL₁ : m₁.lfpBlocks = m.lfpBlocks)
    (hoff₁ : OffBase env₁ m₁.M) (hcov₁ : LfpCover m₁ p₁.memberNames)
    (R : GenRecRun .verified (mkFEnv env₁) env₁
      (mkFEnv (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) p₁ nb pos block out)
    (ψ : Name → Nat) {xs : List V} (hfit : FitsS (openTele mC.M ψ ρ₀ σ₀ 0 R.g.pre) xs)
    {ns : List PosTree}
    (hok : ∀ t ∈ ns, PosNodeOk (pureOps .verified) env₁ R.ctx t)
    (hleaf : ∀ t ∈ ns, ConLeche.NodeLeafOk (pureOps .verified) env₁ R.ctx t)
    (hF : NodeListFactsS mC R.ctx ns) :
    ∀ b, 0 < b → b < ns.length + 1 →
      nlLiveS mC R.ctx (BlockDataS.ofRun m.M p₁ isorts).toLfp R.g.nP ns ψ xs b →
      NodeMonoTyS mC R.ctx (BlockDataS.ofRun m.M p₁ isorts).toLfp R.g.nP ns ψ xs b := by
  intro b hb0 hbl hlive
  have hDB : (BlockDataS.ofRun m.M p₁ isorts).toLfp ∈ mC.lfpBlocks := by
    rw [hLC]; exact List.mem_cons_self
  obtain ⟨hg, hS₁, hfind, hnames, -, hbase⟩ :=
    genRun_walkFacts hN hInd hAt hlps hresM hnd hCtors hPos mC m₁ R
  have hbr := nodeBridgeS_run m hN hInd hAt hlps hresM hnd hCtors hPos mC hLC hcovC m₁ hag₁ hL₁
    hcov₁ R ψ hok hleaf b hb0 (by omega)
  have hcovS : ContCoverS m₁ R.ctx := contCoverS_of (hnames ▸ hcov₁) hfind fun n hn hm => by
    have : R.ctx.names.contains n = true := List.elem_eq_true_of_mem hm
    rw [this] at hn; exact Bool.noConfusion hn
  have ht := getD_mem_of_lt hb0 (by omega : b ≤ ns.length)
  obtain ⟨hfr, -, -, -, hdsS, hanc⟩ := hok _ ht
  have hanc' : (ns.getD (b - 1) default).anc = (ns.getD (b - 1) default).occ ∨
      (ns.getD (b - 1) default).anc = [] := by
    rcases hanc with ⟨he, -⟩ | ⟨he, -⟩
    · exact Or.inl he
    · exact Or.inr he
  have hscA : ConLeche.ProgScB R.ctx (ns.getD (b - 1) default).anc := by
    rcases hanc' with he | he
    · rw [he]; exact hF.sc _ ht
    · rw [he]; trivial
  have hStk := (hleaf _ ht).1
  have hbaseC := stackBasePlacedS_run m hoff hInd hAt hlps isorts mC hagC hDB R hg ψ hfit
  have hP := stackPlacedS_walk hoff₁ hag₁ hS₁ hfind hF.par hbase hbaseC hscA hStk
  have hgrT : NodeKeyPlacedS m₁.M ψ (ns.getD (b - 1) default)
      (nlValS mC R.ctx ns ψ xs b) :=
    nodeKeyPlacedS_of_stack (hleaf _ ht) hanc' (fun x hx => hbr.key x hx |>.2.1) hP
  have hmem := genRun_memberHole_ptFree m hInd hAt hlps mC hagC hDB R hg ψ hfit
  have hptT : R.ctx.sort.eval ψ ≠ 0 → ∀ (i : Nat) (vs : List V),
      HoleQS R.ctx (ns.getD (b - 1) default).anc i vs.length →
        ¬ (pt : V) ∈ˢ appList (nlValS mC R.ctx ns ψ xs b i) vs := by
    intro hw i vs hq
    unfold nlValS
    rcases hanc' with he | he
    · rw [he] at hq hP hStk hscA
      exact stack_ptFree hoff₁ hcovS hag₁ hS₁ hF.par hbase hscA hStk hP (hmem hw _) hw i vs hq
    · rw [he] at hq
      rcases hq with ⟨t, htl, rfl, hn⟩ | ⟨j, hk, hj, -, -⟩
      · exact hmem hw _ t htl vs hn
      · simp at hj
  exact nodeMonoTyS_of_walk m₁ hoff₁ (by omega) hcovS (hok _ ht) hbr.hD hbr.head hbr.hul
    hbr.hlenP hbr.key hbr.hψ hbr.hkp (fun σ => (hbr.hann σ).mp)
    (inGrpS_of_frame hcovS hbr.hD hbr.head hbr.hul hbr.hlenP hbr.key hfr) hgrT hptT hlive

end Run

end ConLeche.Model
