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
    {φ : Name → Nat} {σ : Nat → V} {x : Expr} (hres : ∀ l ∈ x.fvarLeaves, ConLeche.Verify.Res env l.2) :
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

end ConLeche.Model
