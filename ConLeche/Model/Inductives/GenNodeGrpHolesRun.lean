module

public import ConLeche.Model.Inductives.GenNodeLandDer
public import ConLeche.Model.Inductives.GenWalkDomOutRun
import ConLeche.Model.Inductives.NodeMonoRun
import ConLeche.Model.Inductives.NodeTrueVal
import ConLeche.Model.Inductives.TargetNodeRb
import ConLeche.Model.Env.LfpFormer
import ConLeche.SetModel.PiTeleSort

public section

/-!
# A derived node's group holes, as its kids see them (task NOTERM, Gen bulk X5)

`nodeGrpHolesS_of` — `NodeGrpHoles` (`GenNodeLandDer.lean`) at a listed walk node with its
bridges (`NodeBridge`): the node's frame at its recorded block (`FrameAt`, in the walk's model
`m₁`) gives

* the group member's component and arity (`FrameAt.grp_member`, `FrameAt.keyInst`: a group
  hole's index count is its member's);
* N2 (`FrameAt.n2`): at an admissible valuation and the true one the member's index
  telescopes have one function space over the universe, so one set of fits and, off a fit, one
  hole value (`appList_lamTele_nofit_tele`);
* the kid's true value at a group hole (`nodeValS_frame`): the member's former at the key's
  levels applied to the node's true frame, its hole value at the true carrier
  (`EnvModel.former_app_eq`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche.SetTheory (InTupleSpace)
open ConLeche.SetTheory.Tower (TeleS FitsS ptAt mkTower)
open ConLeche (Env Expr Name Level NestCtx NestHole PosTree pureOps ρ₀)

universe w

variable {V : Type w} [SetTheory V]

/-- A kid's stack read from the bottom at the parent's group: the group's new hole. -/
theorem kid_occ_grp? {anc : List NestHole} {us : List Level} {ds : List Expr} {hi : Nat}
    {grp : List (Name × Expr)} {i : Nat} (hi' : i < grp.length) :
    ((ConLeche.grpNews us ds hi grp).reverse ++ anc).reverse[anc.length + i]? =
      some { key := ⟨grp[i].1, us, ds⟩, base := hi, nIdx := grp[i].2.piBinders.1.length } := by
  rw [List.reverse_append, List.reverse_reverse,
    List.getElem?_append_right (by simp), List.length_reverse, Nat.add_sub_cancel_left]
  simp [ConLeche.grpNews, hi']

theorem kid_occ_grp {anc : List NestHole} {us : List Level} {ds : List Expr} {hi : Nat}
    {grp : List (Name × Expr)} {i : Nat} (hi' : i < grp.length) :
    ((ConLeche.grpNews us ds hi grp).reverse ++ anc).reverse.getD (anc.length + i) default =
      { key := ⟨grp[i].1, us, ds⟩, base := hi, nIdx := grp[i].2.piBinders.1.length } := by
  rw [List.getD_eq_getElem?_getD, kid_occ_grp? hi', Option.getD_some]

/-- **A kid's true value at its parent's group hole** (the parent `b` live): the parent's group
member's hole value at the parent's true frame and carrier. -/
theorem nlValS_kidGrp {env₁ envC : Env} {m₁ : EnvModel V env₁} {mC : EnvModel V envC}
    {ctx : NestCtx} (hcovC : ContCover m₁ ctx) {DB : LfpDatum V}
    (hDB : DB ∈ mC.lfpBlocks) {nP : Nat} {ns : List PosTree} {ψ : Name → Nat} {xs : List V}
    (hF : NodeListFacts mC ctx ns) (hok : ∀ t ∈ ns, PosNodeOk (pureOps .verified) env₁ ctx t)
    (hanc : ∀ t ∈ ns, t.anc = t.occ ∨ t.anc = [])
    {b : Nat} (h0 : 0 < b) (hb : b ≤ ns.length) (hB : NodeBridge m₁ mC ctx DB ns ψ b)
    (hlive : nlLive mC ctx DB nP ns ψ xs b) {b'' : Nat} (h0'' : 0 < b'') (hb'' : b'' ≤ ns.length)
    (hk : ns.getD (b'' - 1) default ∈ (ns.getD (b - 1) default).kids) {i : Nat}
    (hi : i < (ns.getD (b - 1) default).grp.length) :
    nlVal mC ctx ns ψ xs b'' (ctx.hiAt (ns.getD (b - 1) default).anc.length + i) =
      (nlDb mC DB ns b).holeVal (nlψ envC ns ψ b) (nlFr mC ctx nP ns ψ xs b)
        ((nlDb mC DB ns b).carrier (nlψ envC ns ψ b) (nlFr mC ctx nP ns ψ xs b))
        ((nlDb mC DB ns b).names.idxOf (ns.getD (b - 1) default).grp[i].1) := by
  have hu := getD_mem_of_lt h0 hb
  have hu'' := getD_mem_of_lt h0'' hb''
  obtain ⟨hfrN, -, hkids, -, -, -⟩ := hok _ hu
  have hokid := hkids _ hk
  cases hfrN with
  | frame hne hhd hhdC hnd hinst hblk hgrp hctors hkty hwalk =>
  have F : FrameAt m₁ ctx (ns.getD (b - 1) default).anc (ns.getD (b - 1) default).key.lvls
      (ns.getD (b - 1) default).key.ds (ns.getD (b - 1) default).grp (nlDb mC DB ns b) :=
    ⟨hcovC, hB.hD, hB.head, hB.hul, hB.hlenP, hB.key, hnd, hinst, hgrp, hkty⟩
  obtain ⟨hmmk, hmem⟩ := F.grp_member hi
  have hval := nodeValS_frame mC.M ψ hF.par (hF.sc _ hu'') xs (by
      rw [hokid]; exact kid_occ_grp? hi)
    (fun x hx => (F.key x hx).2.1.mono (hiAt_le_hiAt (by omega)))
  have hhi : ctx.hiAt ((ns.getD (b - 1) default).anc.length + i) =
      ctx.hiAt (ns.getD (b - 1) default).anc.length + i := by simp only [NestCtx.hiAt]; omega
  rw [hhi] at hval
  have hagF : ∀ l, l < ctx.hiAt (ns.getD (b - 1) default).anc.length →
      nodeVal mC.M ψ ctx (ns.getD (b'' - 1) default).occ xs l =
        nodeVal mC.M ψ ctx (ns.getD (b - 1) default).occ xs l := by
    intro l hl
    have e : nodeVal mC.M ψ ctx (ns.getD (b'' - 1) default).occ xs l =
        nodeVal mC.M ψ ctx (ns.getD (b - 1) default).anc xs l := by
      unfold nodeVal replVal; rw [hokid, nestHoleImg_append _ _ hl]
    rcases hanc _ hu with h | h
    · rw [e, h]
    · rw [e, h]; rw [h] at hl
      exact (nodeValS_below _ _ _ _ _ (by simpa using hl)).symm
  have hfr : (ns.getD (b - 1) default).key.ds.map
      (eval mC.M ψ (nodeVal mC.M ψ ctx (ns.getD (b'' - 1) default).occ xs) ρ₀) =
      nlFr mC ctx nP ns ψ xs b := by
    unfold nlFr nodeFr
    rw [ite_eq_right (by omega)]
    exact List.map_congr_left fun x hx => eval_congr_σ hagF ρ₀ (F.key x hx).2.1.fvarsBelow
  have hlv : (ns.getD (b - 1) default).key.lvls.map (Level.eval ψ) =
      (nlDb mC DB ns b).lps.map (nlψ envC ns ψ b) := by
    rw [← hB.hψ]; unfold keyLv
    rw [map_assign_self ((hcovC.block _ hB.hD).lpsNodup _ hmmk) (by rw [List.length_map, hB.hul])]
  unfold nlVal
  rw [hval, hfr, eval_const]
  dsimp only
  rw [hlv]
  have h := mC.former_app_eq (nlDbS_mem hDB ns b) hmmk hlive
  rw [hmem] at h
  exact h

/-- **A listed node's group holes, as its kids see them** (see the module docstring). -/
theorem nodeGrpHolesS_of {env₁ envC : Env} {m₁ : EnvModel V env₁} {mC : EnvModel V envC}
    (hoff₁ : OffBase env₁ m₁.M) {ctx : NestCtx} (hcovC : ContCover m₁ ctx) {DB : LfpDatum V}
    (hDB : DB ∈ mC.lfpBlocks) {nP : Nat} {ns : List PosTree} {ψ : Name → Nat} {xs : List V}
    (hF : NodeListFacts mC ctx ns) (hok : ∀ t ∈ ns, PosNodeOk (pureOps .verified) env₁ ctx t)
    (hanc : ∀ t ∈ ns, t.anc = t.occ ∨ t.anc = [])
    {b : Nat} (h0 : 0 < b) (hb : b ≤ ns.length) (hB : NodeBridge m₁ mC ctx DB ns ψ b)
    (htv : nlLive mC ctx DB nP ns ψ xs b →
      NodeKeyPlaced mC.M ψ (ns.getD (b - 1) default) (nlVal mC ctx ns ψ xs b))
    (own : Nat → Nat → Nat × Nat) :
    NodeGrpHoles mC ctx DB nP ns ψ xs own b := by
  intro hlive b'' h0'' hb'' hk G σ hσ hfit hidx Y hY l hl1 hl2
  have hu := getD_mem_of_lt h0 hb
  have hu'' := getD_mem_of_lt h0'' hb''
  have hkid := hk
  obtain ⟨hfrN, -, hkids, -, -, -⟩ := hok _ hu
  have hokid := hkids _ hk
  cases hfrN with
  | frame hne hhd hhdC hnd hinst hblk hgrp hctors hkty hwalk =>
  have F : FrameAt m₁ ctx (ns.getD (b - 1) default).anc (ns.getD (b - 1) default).key.lvls
      (ns.getD (b - 1) default).key.ds (ns.getD (b - 1) default).grp (nlDb mC DB ns b) :=
    ⟨hcovC, hB.hD, hB.head, hB.hul, hB.hlenP, hB.key, hnd, hinst, hgrp, hkty⟩
  -- the group hole
  have hlen'' : ctx.hiAt (ns.getD (b'' - 1) default).occ.length =
      ctx.hiAt (ns.getD (b - 1) default).anc.length + (ns.getD (b - 1) default).grp.length := by
    rw [hokid]; simp [NestCtx.hiAt, ConLeche.grpNews]; omega
  obtain ⟨i, rfl⟩ : ∃ i, l = ctx.hiAt (ns.getD (b - 1) default).anc.length + i :=
    ⟨l - ctx.hiAt (ns.getD (b - 1) default).anc.length, by omega⟩
  have hi : i < (ns.getD (b - 1) default).grp.length := by omega
  have hsub : ctx.hiAt (ns.getD (b - 1) default).anc.length + i - ctx.hiAt 0 =
      (ns.getD (b - 1) default).anc.length + i := by simp only [NestCtx.hiAt]; omega
  have hget := kid_occ_grp (anc := (ns.getD (b - 1) default).anc)
    (us := (ns.getD (b - 1) default).key.lvls) (ds := (ns.getD (b - 1) default).key.ds)
    (hi := ctx.hiAt (ns.getD (b - 1) default).anc.length) hi
  rw [← hokid] at hget
  rw [hsub, hget]
  simp only
  obtain ⟨hmmk, hmem⟩ := F.grp_member hi
  obtain ⟨-, -, -, hnI, -⟩ := F.keyInst hoff₁ hi
  have hkN : (nlDb mC DB ns b).k ≤ (nlDb mC DB ns b).N := (m₁.lfp_ok _ hB.hD).1.kN
  have hlt0 : ¬ ctx.hiAt (ns.getD (b - 1) default).anc.length + i < ctx.hiAt 0 := by
    simp only [NestCtx.hiAt]; omega
  have har : nlArity ctx ns b'' (ctx.hiAt (ns.getD (b - 1) default).anc.length + i) =
      (nlDb mC DB ns b).nIdx
        ((nlDb mC DB ns b).names.idxOf (ns.getD (b - 1) default).grp[i].1) := by
    unfold nlArity; rw [ite_eq_right hlt0, hsub, hget]; exact hnI
  refine ⟨Nat.lt_of_lt_of_le hmmk hkN, fun is hlen => ?_⟩
  rw [har] at hlen
  -- N2, at `σ` cut to the frame's stack and the true valuation
  have hag0 : ∀ l, l < ctx.hiAt (ns.getD (b - 1) default).anc.length →
      σ l = (fun l => if l < ctx.hiAt (ns.getD (b - 1) default).anc.length then σ l
        else nlVal mC ctx ns ψ xs b l) l := fun l hl => by simp only [ite_eq_left hl]
  have hkσ : nlKey mC ns ψ b (fun l => if l < ctx.hiAt (ns.getD (b - 1) default).anc.length
      then σ l else nlVal mC ctx ns ψ xs b l) = nlKey mC ns ψ b σ := by
    unfold nlKey
    exact List.map_congr_left fun x hx => (eval_congr_σ hag0 ρ₀ (F.key x hx).2.1.fvarsBelow).symm
  have hag : ∀ l, ¬ (ctx.nP ≤ l ∧ l < ctx.hiAt (ns.getD (b - 1) default).anc.length) →
      (fun l => if l < ctx.hiAt (ns.getD (b - 1) default).anc.length then σ l
        else nlVal mC ctx ns ψ xs b l) l = nlVal mC ctx ns ψ xs b l := by
    intro l hl
    by_cases h : l < ctx.hiAt (ns.getD (b - 1) default).anc.length
    · simp only [ite_eq_left h]
      exact hσ.agree l fun h' => hl ⟨h'.1, h⟩
    · simp only [ite_eq_right h]
  have hpl : ∀ x ∈ (ns.getD (b - 1) default).key.ds, FvarsOk m₁.M ψ
      (fun l => if l < ctx.hiAt (ns.getD (b - 1) default).anc.length then σ l
        else nlVal mC ctx ns ψ xs b l) x :=
    fun x hx => FvarsOk.congr_σ hag0 (F.key x hx).2.1 (((hB.hann σ).mp hσ.ty) x hx)
  have hplT : ∀ x ∈ (ns.getD (b - 1) default).key.ds, FvarsOk m₁.M ψ
      (nlVal mC ctx ns ψ xs b) x := (hB.hann _).mp (htv hlive)
  have hk : FitsS ((nlDb mC DB ns b).params (keyLv (nlDb mC DB ns b) ψ
      (ns.getD (b - 1) default).key.lvls)) (keyVals m₁.M ψ (ns.getD (b - 1) default).key.ds
        (fun l => if l < ctx.hiAt (ns.getD (b - 1) default).anc.length then σ l
          else nlVal mC ctx ns ψ xs b l)) := by
    rw [hB.hψ, hB.hkp, hkσ]; exact hfit
  have hk' : FitsS ((nlDb mC DB ns b).params (keyLv (nlDb mC DB ns b) ψ
      (ns.getD (b - 1) default).key.lvls)) (keyVals m₁.M ψ (ns.getD (b - 1) default).key.ds
        (nlVal mC ctx ns ψ xs b)) := by
    rw [hB.hψ, hB.hkp, nlKeyS_val mC ctx nP ns ψ xs (by omega)]; exact hlive
  have hn2_raw := F.n2 hoff₁ hag (fun x hx => ⟨hpl x hx, F.keyArgsWD hoff₁ hne hpl x hx⟩)
    (fun x hx => ⟨hplT x hx, F.keyArgsWD hoff₁ hne hplT x hx⟩) hk hk' hmmk
  have hpi_eq : ∀ {ψ₁ ψ₂ : Name → Nat} {ps₁ ps₂ : List V}
      {hT1 : ConLeche.SetTheory.Tower.HasTele ((nlDb mC DB ns b).ids
        ((nlDb mC DB ns b).names.idxOf (ns.getD (b - 1) default).grp[i].1) ψ₁ ps₁)}
      {hT2 : ConLeche.SetTheory.Tower.HasTele ((nlDb mC DB ns b).ids
        ((nlDb mC DB ns b).names.idxOf (ns.getD (b - 1) default).grp[i].1) ψ₂ ps₂)}
      {hB1 : ConLeche.SetTheory.Tower.HasListFun ((nlDb mC DB ns b).nIdx
        ((nlDb mC DB ns b).names.idxOf (ns.getD (b - 1) default).grp[i].1))
        (fun _ => (univ ((nlDb mC DB ns b).w ψ₁) : V))}
      {hB2 : ConLeche.SetTheory.Tower.HasListFun ((nlDb mC DB ns b).nIdx
        ((nlDb mC DB ns b).names.idxOf (ns.getD (b - 1) default).grp[i].1))
        (fun _ => (univ ((nlDb mC DB ns b).w ψ₂) : V))},
      ψ₁ = ψ₂ → ps₁ = ps₂ →
      piTele ((nlDb mC DB ns b).ids
        ((nlDb mC DB ns b).names.idxOf (ns.getD (b - 1) default).grp[i].1) ψ₁ ps₁)
        (fun _ => (univ ((nlDb mC DB ns b).w ψ₁) : V)) hT1 hB1 =
      piTele ((nlDb mC DB ns b).ids
        ((nlDb mC DB ns b).names.idxOf (ns.getD (b - 1) default).grp[i].1) ψ₂ ps₂)
        (fun _ => (univ ((nlDb mC DB ns b).w ψ₂) : V)) hT2 hB2 := by
    intro ψ₁ ψ₂ ps₁ ps₂ hT1 hT2 hB1 hB2 hψ hps
    subst hψ hps
    rfl
  have hn2 : piTele ((nlDb mC DB ns b).ids
        ((nlDb mC DB ns b).names.idxOf (ns.getD (b - 1) default).grp[i].1)
        (nlψ envC ns ψ b) (nlKey mC ns ψ b σ))
        (fun _ => (univ ((nlDb mC DB ns b).w (nlψ envC ns ψ b)) : V)) =
      piTele ((nlDb mC DB ns b).ids
        ((nlDb mC DB ns b).names.idxOf (ns.getD (b - 1) default).grp[i].1)
        (nlψ envC ns ψ b) (nlFr mC ctx nP ns ψ xs b))
        (fun _ => (univ ((nlDb mC DB ns b).w (nlψ envC ns ψ b)) : V)) :=
    (hpi_eq hB.hψ.symm (by rw [hB.hkp, hkσ])).trans
      (hn2_raw.trans (hpi_eq hB.hψ (by rw [hB.hkp, nlKeyS_val mC ctx nP ns ψ xs (by omega)])))
  have hiff := (piTele_univ_fitsS_iff hn2 is).1
  have hTV := nlValS_kidGrp hcovC hDB hF hok hanc h0 hb hB hlive h0'' hb'' hkid hi
  refine ⟨hiff, fun hf => ?_, fun hnf => ?_⟩
  · rw [hTV, LfpDatum.holeVal_app hf]
  · have hmN := Nat.lt_of_lt_of_le hmmk hkN
    have hYσ : InTupleSpace ((nlDb mC DB ns b).w (nlψ envC ns ψ b)) (nlDb mC DB ns b).N
        ((nlDb mC DB ns b).idx (nlψ envC ns ψ b) (nlKey mC ns ψ b σ)) Y :=
      fun c hc => by rw [hidx c hc]; exact hY c hc
    have hC : InTupleSpace ((nlDb mC DB ns b).w (nlψ envC ns ψ b)) (nlDb mC DB ns b).N
        ((nlDb mC DB ns b).idx (nlψ envC ns ψ b) (nlFr mC ctx nP ns ψ xs b))
        ((nlDb mC DB ns b).carrier (nlψ envC ns ψ b) (nlFr mC ctx nP ns ψ xs b)) :=
      lfpTuple_mem _ _ _ _
    rw [hTV]
    unfold LfpDatum.holeVal
    exact appList_lamTele_nofit_tele hn2 (holeBody_ne_pt hYσ hmN) (holeBody_ne_pt hC hmN) hlen
      fun h => hnf (hiff.mp h)

end ConLeche.Model
