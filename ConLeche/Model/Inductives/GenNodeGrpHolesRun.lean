module

public import ConLeche.Model.Inductives.GenNodeLandRoot
public import ConLeche.Model.Inductives.TargetNodeOwn
public import ConLeche.Model.Inductives.GenWalkDomOutRun
import ConLeche.Model.Inductives.NodeMonoRun
import ConLeche.Model.Inductives.NodeTrueVal
import ConLeche.Model.Inductives.TargetNodeRb
import ConLeche.Model.Env.LfpFormer

public section

/-!
# A derived node's group holes, as its kids see them (task NOTERM, Gen bulk X5)

The node's frame at its recorded block (`FrameAt`, in the walk's model `m₁`) gives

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

/-- **A kid's valuation** at a valuation `σ` of its parent `b` and a hole tuple `Y` of the
parent's group: `σ` below the parent's derivation stack, the parent's group hole values at `Y`
(at the parent's key read at `σ`) on the parent's group holes, the kid's true valuation above. -/
@[expose] noncomputable def kidVal {envC : Env} (mC : EnvModel V envC) (ctx : NestCtx)
    (DB : LfpDatum V) (ns : List PosTree) (ψ : Name → Nat) (xs : List V)
    (b b'' : Nat) (σ Y : Nat → V) : Nat → V :=
  fun l => if l < ctx.hiAt (ns.getD (b - 1) default).anc.length then σ l
    else if l < ctx.hiAt (ns.getD (b'' - 1) default).occ.length then
      (nlDb mC DB ns b).holeVal (nlψ envC ns ψ b) (nlKey mC ns ψ b σ) Y
        ((nlDb mC DB ns b).names.idxOf
          ((ns.getD (b'' - 1) default).occ.reverse.getD (l - ctx.hiAt 0) default).key.cname)
    else nlVal mC ctx ns ψ xs b'' l

theorem hiAt_le_hiAt {ctx : NestCtx} {a b : Nat} (h : a ≤ b) : ctx.hiAt a ≤ ctx.hiAt b := by
  simp only [NestCtx.hiAt]; omega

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
    {ctx : NestCtx} {DB : LfpDatum V}
    (hDB : DB ∈ mC.lfpBlocks) {nP : Nat} {ns : List PosTree} {ψ : Name → Nat} {xs : List V}
    (hF : NodeListFacts mC ctx ns) (hok : ∀ t ∈ ns, PosNodeOk (pureOps .verified) env₁ ctx t)
    (hanc : ∀ t ∈ ns, t.anc = t.occ ∨ t.anc = [])
    {b : Nat} (h0 : 0 < b) (hb : b ≤ ns.length) (hB : NodeBridge m₁ mC ctx DB ns ψ b)
    (F : FrameAt m₁ ctx (ns.getD (b - 1) default).anc (ns.getD (b - 1) default).key.lvls
      (ns.getD (b - 1) default).key.ds (ns.getD (b - 1) default).grp (nlDb mC DB ns b))
    (hlive : nlLive mC ctx DB nP ns ψ xs b) {b'' : Nat} (h0'' : 0 < b'') (hb'' : b'' ≤ ns.length)
    (hk : ns.getD (b'' - 1) default ∈ (ns.getD (b - 1) default).kids) {i : Nat}
    (hi : i < (ns.getD (b - 1) default).grp.length) :
    nlVal mC ctx ns ψ xs b'' (ctx.hiAt (ns.getD (b - 1) default).anc.length + i) =
      (nlDb mC DB ns b).holeVal (nlψ envC ns ψ b) (nlFr mC ctx nP ns ψ xs b)
        ((nlDb mC DB ns b).carrier (nlψ envC ns ψ b) (nlFr mC ctx nP ns ψ xs b))
        ((nlDb mC DB ns b).names.idxOf (ns.getD (b - 1) default).grp[i].1) := by
  have hu := getD_mem_of_lt h0 hb
  have hu'' := getD_mem_of_lt h0'' hb''
  have hokid := (hok _ hu).2.2.1 _ hk
  have ⟨hmmk, hmem⟩ := F.grp_member hi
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
    rw [map_assign_self ((F.cov.block _ hB.hD).lpsNodup _ hmmk) (by rw [List.length_map, hB.hul])]
  unfold nlVal
  rw [hval, hfr, eval_const]
  dsimp only
  rw [hlv]
  have h := mC.former_app_eq (nlDbS_mem hDB ns b) hmmk hlive
  rw [hmem] at h
  exact h

/-- **A kid's valuation is admissible at the kid**, the parent's tuple `Y` added to the
hypotheses (see the module docstring). -/
theorem admValS_kid {env₁ envC : Env} {m₁ : EnvModel V env₁} {mC : EnvModel V envC}
    (hoff₁ : OffBase env₁ m₁.M) {ctx : NestCtx} {DB : LfpDatum V}
    (hDB : DB ∈ mC.lfpBlocks) {nP : Nat} {ns : List PosTree} {ψ : Name → Nat} {xs : List V}
    (hF : NodeListFacts mC ctx ns) (hok : ∀ t ∈ ns, PosNodeOk (pureOps .verified) env₁ ctx t)
    (hanc : ∀ t ∈ ns, t.anc = t.occ ∨ t.anc = [])
    {b : Nat} (h0 : 0 < b) (hb : b ≤ ns.length) (hB : NodeBridge m₁ mC ctx DB ns ψ b)
    (F : FrameAt m₁ ctx (ns.getD (b - 1) default).anc (ns.getD (b - 1) default).key.lvls
      (ns.getD (b - 1) default).key.ds (ns.getD (b - 1) default).grp (nlDb mC DB ns b))
    {par : Nat → Nat} {b'' : Nat} (h0'' : 0 < b'') (hb'' : b'' ≤ ns.length)
    (hk : ns.getD (b'' - 1) default ∈ (ns.getD (b - 1) default).kids) (hp : par b'' = b)
    (hlt : b < b'')
    (hlive : nlLive mC ctx DB nP ns ψ xs b)
    {G : Nat → Nat → V → V → Prop} {σ : Nat → V}
    (hσ : AdmVal mC ctx DB nP ns ψ xs (nlOwn mC DB ctx ns par) b G σ)
    (hidx : ∀ c, c < (nlDb mC DB ns b).N →
      (nlDb mC DB ns b).holeTy (nlψ envC ns ψ b) (nlKey mC ns ψ b σ) c
        = (nlDb mC DB ns b).holeTy (nlψ envC ns ψ b) (nlFr mC ctx nP ns ψ xs b) c)
    {Y : Nat → V}
    (hY : InTupleSpace ((nlDb mC DB ns b).w (nlψ envC ns ψ b)) (nlDb mC DB ns b).N
      ((nlDb mC DB ns b).idx (nlψ envC ns ψ b) (nlFr mC ctx nP ns ψ xs b)) Y)
    (hty : NodeKeyPlaced mC.M ψ (ns.getD (b'' - 1) default)
      (kidVal mC ctx DB ns ψ xs b b'' σ Y)) :
    AdmVal mC ctx DB nP ns ψ xs (nlOwn mC DB ctx ns par) b''
      (addOwn G b (nlDb mC DB ns b).N
        ((nlDb mC DB ns b).idx (nlψ envC ns ψ b) (nlFr mC ctx nP ns ψ xs b)) Y)
      (kidVal mC ctx DB ns ψ xs b b'' σ Y) := by
  have hu := getD_mem_of_lt h0 hb
  have hokid := (hok _ hu).2.2.1 _ hk
  have hocc'' : ctx.hiAt (ns.getD (b'' - 1) default).occ.length =
      ctx.hiAt (ns.getD (b - 1) default).anc.length + (ns.getD (b - 1) default).grp.length := by
    rw [hokid]; simp [NestCtx.hiAt, ConLeche.grpNews]; omega
  have hanc0 : ctx.hiAt 0 ≤ ctx.hiAt (ns.getD (b - 1) default).anc.length := hiAt_le_hiAt (by omega)
  have hancO : ctx.hiAt (ns.getD (b - 1) default).anc.length ≤
      ctx.hiAt (ns.getD (b - 1) default).occ.length := by
    rcases hanc _ hu with h | h
    · exact Nat.le_of_eq (by rw [h])
    · rw [h]; exact hiAt_le_hiAt (by simp)
  -- below the parent's derivation stack, the kid's data are the parent's
  have hbelow : ∀ l, l < ctx.hiAt (ns.getD (b - 1) default).anc.length →
      nlVal mC ctx ns ψ xs b'' l = nlVal mC ctx ns ψ xs b l ∧
      nlArity ctx ns b'' l = nlArity ctx ns b l ∧
      nlOwn mC DB ctx ns par b'' l = nlOwn mC DB ctx ns par b l := by
    intro l hl
    by_cases hl0 : l < ctx.hiAt 0
    · refine ⟨?_, ?_, ?_⟩
      · unfold nlVal
        rw [nodeValS_below _ _ _ (ns.getD (b'' - 1) default).occ _ hl0,
          nodeValS_below _ _ _ (ns.getD (b - 1) default).occ _ hl0]
      · unfold nlArity; rw [ite_eq_left hl0, ite_eq_left hl0]
      · rw [nlOwnS_member hl0, nlOwnS_member hl0]
    · rcases hanc _ hu with ha | ha
      · obtain ⟨i, rfl⟩ : ∃ i, l = ctx.hiAt 0 + i := ⟨l - ctx.hiAt 0, by omega⟩
        have hi : i < (ns.getD (b - 1) default).anc.length := by
          simp only [NestCtx.hiAt] at hl; omega
        refine ⟨?_, ?_, ?_⟩
        · unfold nlVal nodeVal replVal
          rw [hokid, nestHoleImg_append _ _ hl, ha]
        · unfold nlArity
          rw [ite_eq_right hl0, ite_eq_right hl0, Nat.add_sub_cancel_left, hokid,
            kid_occ_reverse_getD hi, ha]
        · exact nlOwnS_kid_anc hp hlt hokid ha hi
      · rw [ha] at hl; exact absurd hl hl0
  refine ⟨fun l hl => ?_, hty, fun l hl is hlen y hy => ?_⟩
  · -- off the kid's holes: the parameters, or above the kid's stack
    unfold kidVal
    by_cases h1 : l < ctx.hiAt (ns.getD (b - 1) default).anc.length
    · rw [ite_eq_left h1]
      have hlP : l < ctx.nP := by
        refine Nat.lt_of_not_le fun h => hl ⟨h, ?_⟩
        rw [hocc'']; omega
      rw [hσ.agree l fun h => absurd h.1 (by omega), (hbelow l h1).1]
    · rw [ite_eq_right h1, ite_eq_right fun h => hl ⟨by
        simp only [NestCtx.hiAt] at h1 ⊢; omega, h⟩]
  · by_cases h1 : l < ctx.hiAt (ns.getD (b - 1) default).anc.length
    · -- a hole of the parent's derivation stack
      obtain ⟨hV, hA, hO⟩ := hbelow l h1
      have hy' : y ∈ˢ appList (σ l) is := by
        have := hy; unfold kidVal at this; rwa [ite_eq_left h1] at this
      have hlb : nlHole ctx ns b l := ⟨hl.1, Nat.lt_of_lt_of_le h1 hancO⟩
      have ⟨hown, hno⟩ := hσ.hole l hlb is (by rw [← hA]; exact hlen) y hy'
      unfold HoleOwn at hown hno ⊢
      rw [hV, hO]
      exact ⟨fun o c ho => Or.inl (hown o c ho), hno⟩
    · -- a group hole of the parent: its owner the parent
      have hl2 := hl.2
      have hy' : y ∈ˢ appList ((nlDb mC DB ns b).holeVal (nlψ envC ns ψ b)
          (nlKey mC ns ψ b σ) Y ((nlDb mC DB ns b).names.idxOf
            ((ns.getD (b'' - 1) default).occ.reverse.getD (l - ctx.hiAt 0) default).key.cname))
          is := by
        have := hy; unfold kidVal at this; rwa [ite_eq_right h1, ite_eq_left hl2] at this
      have hOw : nlOwn mC DB ctx ns par b'' l = (b, (nlDb mC DB ns b).names.idxOf
          ((ns.getD (b'' - 1) default).occ.reverse.getD (l - ctx.hiAt 0) default).key.cname) := by
        obtain ⟨i, rfl⟩ : ∃ i, l = ctx.hiAt 0 + i := ⟨l - ctx.hiAt 0, by omega⟩
        rw [Nat.add_sub_cancel_left]
        exact nlOwnS_kid_grp hp hlt (by simp only [NestCtx.hiAt] at h1; omega)
      obtain ⟨i, rfl⟩ : ∃ i, l = ctx.hiAt (ns.getD (b - 1) default).anc.length + i :=
        ⟨l - ctx.hiAt (ns.getD (b - 1) default).anc.length, by omega⟩
      have hi : i < (ns.getD (b - 1) default).grp.length := by omega
      have hsub : ctx.hiAt (ns.getD (b - 1) default).anc.length + i - ctx.hiAt 0 =
          (ns.getD (b - 1) default).anc.length + i := by simp only [NestCtx.hiAt]; omega
      have hget := kid_occ_grp (anc := (ns.getD (b - 1) default).anc)
        (us := (ns.getD (b - 1) default).key.lvls) (ds := (ns.getD (b - 1) default).key.ds)
        (hi := ctx.hiAt (ns.getD (b - 1) default).anc.length) hi
      rw [← hokid] at hget
      obtain ⟨hmmk, hmem⟩ := F.grp_member hi
      obtain ⟨-, -, -, hnI, -⟩ := F.keyInst hoff₁ hi
      have hkN : (nlDb mC DB ns b).k ≤ (nlDb mC DB ns b).N := (m₁.lfp_ok _ hB.hD).1.kN
      have hlt0 : ¬ ctx.hiAt (ns.getD (b - 1) default).anc.length + i < ctx.hiAt 0 := by
        simp only [NestCtx.hiAt]; omega
      have har : nlArity ctx ns b'' (ctx.hiAt (ns.getD (b - 1) default).anc.length + i) =
          (nlDb mC DB ns b).nIdx
            ((nlDb mC DB ns b).names.idxOf (ns.getD (b - 1) default).grp[i].1) := by
        unfold nlArity; rw [ite_eq_right hlt0, hsub, hget]; exact hnI
      have hv := nlValS_kidGrp hDB hF hok hanc h0 hb hB F hlive h0'' hb'' hk hi
      rw [hsub, hget] at hOw hy'
      exact admHole hOw hlive (Nat.lt_of_lt_of_le hmmk hkN) (hlen.trans har) hv hidx hY hy'

end ConLeche.Model
