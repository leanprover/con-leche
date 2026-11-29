module

public import ConLeche.Model.Inductives.TargetNodeMonoS
public import ConLeche.Model.Inductives.ContFrameReadS
import ConLeche.Model.Inductives.BlockAccS
import ConLeche.Model.Inductives.ContKeyS
import ConLeche.Model.Capstone
import ConLeche.Model.RulesS.Sound
import ConLeche.SetModel.IdxTuple

public section

/-!
# A derived node's monotonicity from its own frame derivation (task NOTERM, Gen bulk W9, W12)

`NodeMonoS` (`TargetNodeList.lean`) at a derived node `b` of a node list, from the node's frame
derivation (`PosNodeOk`'s `.frame` judgment at the stack `t.anc`) read at a model `m₁` of the
WALK's environment: the `.ctors` sub-derivation is accessible (`posD_accS` at the nested kit,
`CtorsJS`), its walked constructors are (`FrameAtS.ctorAcc`), and the constructors'
accessibility along the hole relation's fitting pairs gives the monotonicity.

The hole relation is the FLAT one (`belowRelS`): two frames related when each agrees with the
true valuation off the stack's holes, lies below it on them, and places the key's leaves.  Its
admissible items never hold the point where the true valuation's do not (`hptT`); the key's
leaves are graded at its frames by the key's `familyKeyCheck` certificates
(`FrameAtS.keyArgsWD`).  Three reductions make the walk's premises the node's own:

* **typed valuations** (`NodeMonoTyS`, `TargetNodeList.lean`: `NodeMonoAS` at the valuations
  PLACING THE KEY'S LEAVES, an admissible valuation's hole values lying in their hole types,
  `AdmValS.ty`, the old `AdmVal.sat`): the walk reads the key at its frames, so it cannot
  reach an untyped one;
* **the patch** (`nodeMonoOnS_patch`): a valuation agreeing with the true one above the frames
  the node's frame is derived under (`t.anc`) reads the key alike, so a cache hit (`t.anc = []`,
  its key below every frame hole) is handled at the empty stack;
* **the block's level** (no premise): where the block does not live at the walk's level above
  `Prop`, no member's index telescope has a fit at the true key (N3, `keyInst_sort`), so no
  constructor fits at all (the clause's `resIdxFit`) and the monotonicity is vacuous.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory ConLeche.SetTheory
open ConLeche.SetTheory.Tower (FitsS ptAt mkTower ptAt_mkTower_mem)
open ConLeche (Env Expr Name Level NestCtx NestHole PosTree PosNodeOk PosD pureOps ρ₀)

universe w

variable {V : Type w} [SetTheory V]

variable {env₁ envC : Env} {mC : EnvModelS V envC} {ctx : NestCtx} {DB : LfpDatumS V} {nP : Nat}
  {ns : List PosTree} {ψ : Name → Nat} {xs : List V}

/-! ## The monotonicity at a class of valuations -/

section On

variable (mC ctx DB nP ns ψ xs)

/-- **`NodeMonoS` at the valuations satisfying `H`.** -/
@[expose] def NodeMonoOnS (H : (Nat → V) → Prop) (b : Nat) : Prop :=
  ∀ σ : Nat → V, H σ → (∀ l, ¬ nlHole ctx ns b l → σ l = nlValS mC ctx ns ψ xs b l) →
    (∀ l, nlHole ctx ns b l → ∀ is : List V, is.length = nlArity ctx ns b l →
      appList (σ l) is ⊆ˢ appList (nlValS mC ctx ns ψ xs b l) is) →
    FitsS ((nlDbS mC DB ns b).params (nlψS envC ns ψ b)) (nlKeyS mC ns ψ b σ) →
    (∀ c, c < (nlDbS mC DB ns b).N →
      (nlDbS mC DB ns b).idx (nlψS envC ns ψ b) (nlKeyS mC ns ψ b σ) c
        = (nlDbS mC DB ns b).idx (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b) c) →
    ∀ Y, InTupleSpace ((nlDbS mC DB ns b).w (nlψS envC ns ψ b)) (nlDbS mC DB ns b).N
      ((nlDbS mC DB ns b).idx (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b)) Y →
    TupleLe (nlDbS mC DB ns b).N
      ((nlDbS mC DB ns b).idx (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b)) Y
      ((nlDbS mC DB ns b).carrier (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b)) →
    ∀ t c j fs, c < (nlDbS mC DB ns b).N →
      (nlDbS mC DB ns b).HFits (nlψS envC ns ψ b) (nlKeyS mC ns ψ b σ) Y t c j fs →
      (nlDbS mC DB ns b).HFits (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b)
        ((nlDbS mC DB ns b).carrier (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b)) t c j fs

end On

/-- `NodeMonoAS` is the monotonicity at every valuation. -/
theorem nodeMonoAS_of_on {b : Nat} (h : NodeMonoOnS mC ctx DB nP ns ψ xs (fun _ => True) b) :
    NodeMonoAS mC ctx DB nP ns ψ xs b :=
  fun σ => h σ trivial

/-- **A derived node's monotonicity from its constructors' accessibility, at a class of
valuations** (`nodeMonoS_of_ctorAcc` with the relation asked only at the valuations of `H`). -/
theorem nodeMonoOnS_of_ctorAcc {M : Name → List Nat → V} {b : Nat} (hb : b ≠ 0)
    (hcl : LfpClauseS M (nlDbS mC DB ns b)) {w' : Nat} {Q : Nat → Nat → Prop}
    {R₀ : FrameRelS V} {Gc : Nat → Prop} {H : (Nat → V) → Prop}
    (hQ : ∀ i n, Q i n → nlHole ctx ns b i ∧ n = nlArity ctx ns b i)
    (hGc : ∀ c, c < (nlDbS mC DB ns b).N → Gc c)
    (hR : ∀ σ : Nat → V, H σ → (∀ l, ¬ nlHole ctx ns b l → σ l = nlValS mC ctx ns ψ xs b l) →
      (∀ l, nlHole ctx ns b l → ∀ is : List V, is.length = nlArity ctx ns b l →
        appList (σ l) is ⊆ˢ appList (nlValS mC ctx ns ψ xs b l) is) →
      FitsS ((nlDbS mC DB ns b).params (nlψS envC ns ψ b)) (nlKeyS mC ns ψ b σ) →
      (∀ c, c < (nlDbS mC DB ns b).N →
        (nlDbS mC DB ns b).idx (nlψS envC ns ψ b) (nlKeyS mC ns ψ b σ) c
          = (nlDbS mC DB ns b).idx (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b) c) →
      R₀ σ (nlValS mC ctx ns ψ xs b))
    (hacc : ∀ g j, g < (nlDbS mC DB ns b).N → j < (nlDbS mC DB ns b).nctors g →
      FrameCtorAccTS (nlDbS mC DB ns b) (nlψS envC ns ψ b) (nlKeyS mC ns ψ b) w' Q ctx.nP R₀ Gc
        g j) :
    NodeMonoOnS mC ctx DB nP ns ψ xs H b := by
  classical
  intro σ hH hag hbelow hfit hidx Y hY hle t c j fs hc hf
  have hval := nlKeyS_val mC ctx nP ns ψ xs hb
  have hY' : InTupleSpace ((nlDbS mC DB ns b).w (nlψS envC ns ψ b)) (nlDbS mC DB ns b).N
      ((nlDbS mC DB ns b).idx (nlψS envC ns ψ b) (nlKeyS mC ns ψ b σ)) Y :=
    fun m hm => by rw [hidx m hm]; exact hY m hm
  have hX : InTupleSpace ((nlDbS mC DB ns b).w (nlψS envC ns ψ b)) (nlDbS mC DB ns b).N
      ((nlDbS mC DB ns b).idx (nlψS envC ns ψ b) (nlKeyS mC ns ψ b σ))
      (fun x => if Gc x then (nlDbS mC DB ns b).carrier (nlψS envC ns ψ b)
        (nlKeyS mC ns ψ b (nlValS mC ctx ns ψ xs b)) x
        else (nlDbS mC DB ns b).carrier (nlψS envC ns ψ b) (nlKeyS mC ns ψ b σ) x) := by
    intro m hm
    simp only [ite_eq_left (hGc m hm)]
    rw [hidx m hm, ← hval]; exact lfpTuple_mem _ _ _ _ m hm
  have hle' : TupleLe (nlDbS mC DB ns b).N
      ((nlDbS mC DB ns b).idx (nlψS envC ns ψ b) (nlKeyS mC ns ψ b σ)) Y
      (fun x => if Gc x then (nlDbS mC DB ns b).carrier (nlψS envC ns ψ b)
        (nlKeyS mC ns ψ b (nlValS mC ctx ns ψ xs b)) x
        else (nlDbS mC DB ns b).carrier (nlψS envC ns ψ b) (nlKeyS mC ns ψ b σ) x) := by
    intro m hm
    simp only [ite_eq_left (hGc m hm)]
    rw [hidx m hm, hval]; exact hle m hm
  have hf' := hcl.fitsMono _ _ hfit Y _ hY' hX hle' c hc t j fs hf
  have h := hwalk_of_frameCtorAccTS (hR σ hH hag hbelow hfit hidx)
    (fun g hg _ => by rw [hidx g hg, hval])
    (fun o hQo hHo => by
      obtain ⟨hl, hn⟩ := hQ o.1 _ hQo
      exact hbelow o.1 hl o.2.1 hn _ hHo) (hacc c j hc hf.1) hf'
  rwa [hval] at h

/-- Weakening the class of valuations. -/
theorem NodeMonoOnS.mono {H H' : (Nat → V) → Prop} {b : Nat}
    (h : NodeMonoOnS mC ctx DB nP ns ψ xs H' b) (hH : ∀ σ, H σ → H' σ) :
    NodeMonoOnS mC ctx DB nP ns ψ xs H b :=
  fun σ hσ => h σ (hH σ hσ)

/-! ## The patch above a level -/

/-- **A valuation patched above `h`**: `σ` below, `τ` from `h` on. -/
@[expose] def patchS (h : Nat) (σ τ : Nat → V) : Nat → V :=
  fun l => if l < h then σ l else τ l

omit [SetTheory V] in
theorem patchS_lt {h : Nat} {σ τ : Nat → V} {l : Nat} (hl : l < h) : patchS h σ τ l = σ l := by
  unfold patchS; rw [ite_eq_left hl]

omit [SetTheory V] in
theorem patchS_ge {h : Nat} {σ τ : Nat → V} {l : Nat} (hl : h ≤ l) : patchS h σ τ l = τ l := by
  unfold patchS; rw [ite_eq_right (by omega)]

/-- **The patch**: a key scoped below `h` reads alike at a valuation and at its patch by the true
valuation above `h`, so the monotonicity at the patched valuations is the monotonicity. -/
theorem nodeMonoOnS_patch {b h : Nat} {H H' : (Nat → V) → Prop}
    (hds : ∀ x ∈ (ns.getD (b - 1) default).key.ds, Expr.WScoped h x)
    (hH : ∀ σ, H σ → H' (patchS h σ (nlValS mC ctx ns ψ xs b)))
    (h' : NodeMonoOnS mC ctx DB nP ns ψ xs H' b) : NodeMonoOnS mC ctx DB nP ns ψ xs H b := by
  intro σ hσ hag hbelow hfit hidx Y hY hle t c j fs hc hf
  have hk : nlKeyS mC ns ψ b (patchS h σ (nlValS mC ctx ns ψ xs b)) = nlKeyS mC ns ψ b σ :=
    List.map_congr_left fun x hx =>
      eval_congr_σ (fun l hl => patchS_lt hl) ρ₀ (hds x hx).fvarsBelow
  refine h' _ (hH σ hσ) (fun l hl => ?_) (fun l hl is => ?_) (by rw [hk]; exact hfit)
    (by rw [hk]; exact hidx) Y hY hle t c j fs hc (by rw [hk]; exact hf)
  · by_cases hlh : l < h
    · rw [patchS_lt hlh]; exact hag l hl
    · rw [patchS_ge (by omega)]
  · intro hn
    by_cases hlh : l < h
    · rw [patchS_lt hlh]; exact hbelow l hl is hn
    · rw [patchS_ge (by omega)]; exact Subset.refl _

/-! ## The flat hole relation -/

section Flat

/-- **The frames below a valuation `τ` on the holes `[lo, hi)`**: agreeing with `τ` off them,
below it on them, and passing the test `T`. -/
@[expose] def belowDomS (τ : Nat → V) (lo hi : Nat) (ar : Nat → Nat) (T : (Nat → V) → Prop)
    (σ : Nat → V) : Prop :=
  (∀ l, ¬ (lo ≤ l ∧ l < hi) → σ l = τ l) ∧
    (∀ l, lo ≤ l → l < hi → ∀ is : List V, is.length = ar l →
      appList (σ l) is ⊆ˢ appList (τ l) is) ∧ T σ

/-- **The flat relation**: any two frames below `τ`. -/
@[expose] def belowRelS (τ : Nat → V) (lo hi : Nat) (ar : Nat → Nat) (T : (Nat → V) → Prop) :
    FrameRelS V :=
  fun σ σ' => belowDomS τ lo hi ar T σ ∧ belowDomS τ lo hi ar T σ'

/-- **The flat relation is a hole relation** of the stack `prog`, where `τ`'s admissible items
never hold the point (above `Prop`). -/
theorem belowRelS_holeRel {w : Nat} {prog : List NestHole} {τ : Nat → V} {ar : Nat → Nat}
    {T : (Nat → V) → Prop} (har : ∀ i n, HoleQS ctx prog i n → n = ar i)
    (hpt : w ≠ 0 → ∀ (i : Nat) (vs : List V), HoleQS ctx prog i vs.length →
      ¬ (pt : V) ∈ˢ appList (τ i) vs) :
    HoleRelAS w ctx prog (belowDomS τ ctx.nP (ctx.hiAt prog.length) ar T)
      (belowRelS τ ctx.nP (ctx.hiAt prog.length) ar T) where
  dom _ _ h := h
  agree σ σ' h l hl := (h.1.1 l hl).trans (h.2.1 l hl).symm
  symm _ _ h := ⟨h.2, h.1⟩
  ptFree hw σ σ' h i vs hq hp := by
    obtain ⟨h1, h2⟩ := holeQS_lt hq
    exact hpt hw i vs hq (h.1.2.1 i h1 h2 vs (har i _ hq) _ hp)
  lrefl _ _ h := ⟨h.1, h.1⟩

end Flat

/-! ## The key's grading from its certificates -/

section KeyWD

variable {env : Env} {m : EnvModelS V env} {prog : List NestHole} {us : List Level}
  {ds : List Expr} {grp : List (Name × Expr)} {D : LfpDatumS V}

/-- **A placed key is graded** (the frame's `familyKeyCheck` at its head, a full-grade
certificate run, `certsF_sound`). -/
theorem FrameAtS.keyArgsWD (F : FrameAtS m ctx prog us ds grp D) (hoff : OffBase env m.M)
    (hne : grp ≠ []) {φ : Name → Nat} {σ : Nat → V} (hσ : ∀ x ∈ ds, FvarsOk m.M φ σ x) :
    ∀ x ∈ ds, WellDenoted m.M φ σ ρ₀ x := by
  obtain ⟨mm, hmm, hmh⟩ := F.head
  have hp := ConLeche.headD_mem_of_ne_nil hne
  have hkey := F.keyty _ hp
  obtain ⟨-, -, hRd, -, -⟩ := m.lfp_ok D F.hD
  obtain ⟨cv, caps, hfC, -⟩ := hRd mm hmm
  rw [hmh] at hfC
  have hfC0 : ctx.find? (grp.headD default).1 = some (.indInfo cv caps) := by
    rw [F.cov.find]; exact hfC
  obtain ⟨tyC, hfam, hspine⟩ := familyKeyCheck_invS hfC0 hkey
  rw [← hmh] at hfC
  obtain ⟨-, hcl, hbcl, -, hsem⟩ := familyInstS m hoff F.hD hmm hfC hfam F.hul φ
  have hnl : (tyC.instantiateLevelParams cv.levelParams us).fvarLeaves = [] :=
    Expr.fvarLeaves_eq_nil_of_not_hasFvar hcl
  have hfrT : Frame (ctx.hiAt prog.length) (tyC.instantiateLevelParams cv.levelParams us) :=
    ⟨ConLeche.Expr.WScoped.of_not_hasFvar hcl, hbcl, fun l hl => by
      rw [hnl] at hl; exact absurd hl List.not_mem_nil⟩
  exact (RulesS.certsF_sound m (rulesInputsS_of m hoff φ) (checkSpineAt_certsS hspine) hfrT
    (fun x hx => ⟨(F.key x hx).2.1, (F.key x hx).1, (F.key x hx).2.2⟩) σ
    (fun l hl => by rw [hnl] at hl; exact absurd hl List.not_mem_nil) hσ (hsem σ ρ₀).1.1).1

end KeyWD

/-! ## The true carrier's hole values never hold the point -/

/-- **A recorded block's hole values at its carrier never hold the point** at a positive level,
at their full arity (`accRel_ptFree` at the carrier's own pair): the member-hole half of
`nodeMonoTyS_of_walk`'s `hptT` (a member hole's true value is its hole value at the carrier,
`nodeValS_member_holeVal`; a frame hole's, at its owner's block, where the owner's key fits it,
`EnvModelS.former_app_eq`). -/
theorem holeVal_carrier_ptFree {D : LfpDatumS V} (hkN : D.k ≤ D.N) {ψ : Name → Nat}
    {ps : List V} (hw : D.w ψ ≠ 0) {t : Nat} (ht : t < D.k) {vs : List V}
    (hlen : vs.length = D.nIdx t) :
    ¬ (pt : V) ∈ˢ appList (D.holeVal ψ ps (D.carrier ψ ps) t) vs := by
  have h := LfpDatumS.accRel_ptFree hkN hw _ _
    ⟨D.carrier ψ ps, D.carrier ψ ps, lfpTuple_mem _ _ _ _, lfpTuple_mem _ _ _ _, rfl, rfl⟩
    t vs ⟨ht, hlen⟩
  rwa [LfpDatumS.holes_getD ht] at h

/-- **OPEN (the frame-hole half of `hptT`): every frame hole's key fits its container's recorded
block at the stack's true valuation.**  A frame hole's true value is its container applied to the
key (`nodeValS_frame`); the model laws read a recorded former only at fitting parameters
(`EnvModelS.former_app_eq`, then `holeVal_carrier_ptFree`).  The key's certificates
(`familyKeyCheck`) fit it to the container's OWN parameter telescope (`frameHole_mem`); that this
is the block's parameter telescope needs a fit-free form of `piTele_univ_fitsS_of_eq` (today it
asks for a fit of the whole telescope, indices included) — the route to close this. -/
@[expose] def StackFrameFitS {envC : Env} (mC : EnvModelS V envC) (DB : LfpDatumS V)
    (ψ : Name → Nat) (ctx : NestCtx) (prog : List NestHole) (xs : List V) : Prop :=
  ∀ (j : Nat) (hk : NestHole), prog.reverse[j]? = some hk →
    FitsS ((lfpSel mC DB hk.key.cname).params
        (Level.assign (lpsOf envC hk.key.cname) (hk.key.lvls.map (Level.eval ψ))))
      (hk.key.ds.map (eval mC.M ψ (nodeValS mC.M ψ ctx prog xs) ρ₀))

/-! ## The monotonicity from the walk -/

set_option maxHeartbeats 1600000 in
-- the frame rule inverted, the walked constructors' judgment and one `FrameAtS.ctorAcc` per
-- constructor, then `nodeMonoOnS_of_ctorAcc`; the level case split (N3) doubles it
/-- **A derived node's monotonicity from its own frame derivation** (see the module docstring),
at the valuations placing its key's leaves.  The premises: the model `m₁` of the walk's
environment, the node's block one of its blocks holding the node's head at the key's arities,
the whole block in the node's group (`hall`); the key read alike in `m₁` and the list's model
(`hkp`, its leaves' types alike `hann`); and two facts of the TRUE valuation of the node's
frame stack: it places the key's leaves (`hgrT`) and its admissible items never hold the point
above `Prop` (`hptT`). -/
theorem nodeMonoTyS_of_walk (m₁ : EnvModelS V env₁) (hoff₁ : OffBase env₁ m₁.M) {b : Nat}
    (hb : b ≠ 0) (hcov : ContCoverS m₁ ctx)
    (hok : PosNodeOk (pureOps .verified) env₁ ctx (ns.getD (b - 1) default))
    (hD : nlDbS mC DB ns b ∈ m₁.lfpBlocks)
    (hhead : ∃ mm, mm < (nlDbS mC DB ns b).k ∧
      (nlDbS mC DB ns b).member mm = ((ns.getD (b - 1) default).grp.headD default).1)
    (hul : (ns.getD (b - 1) default).key.lvls.length = (nlDbS mC DB ns b).lps.length)
    (hlenP : (ns.getD (b - 1) default).key.ds.length = (nlDbS mC DB ns b).nP)
    (hkey : KeyArgsOkS (ns.getD (b - 1) default).key.ds
      (ctx.hiAt (ns.getD (b - 1) default).anc.length))
    (hψ : keyLvS (nlDbS mC DB ns b) ψ (ns.getD (b - 1) default).key.lvls = nlψS envC ns ψ b)
    (hkp : ∀ σ, keyValsS m₁.M ψ (ns.getD (b - 1) default).key.ds σ = nlKeyS mC ns ψ b σ)
    (hann : ∀ σ, NodeKeyPlacedS mC.M ψ (ns.getD (b - 1) default) σ →
      NodeKeyPlacedS m₁.M ψ (ns.getD (b - 1) default) σ)
    (hall : ∀ c, c < (nlDbS mC DB ns b).N →
      InGrpS (nlDbS mC DB ns b) (ns.getD (b - 1) default).grp c)
    (hgrT : NodeKeyPlacedS m₁.M ψ (ns.getD (b - 1) default) (nlValS mC ctx ns ψ xs b))
    (hptT : ctx.sort.eval ψ ≠ 0 → ∀ (i : Nat) (vs : List V),
      HoleQS ctx (ns.getD (b - 1) default).anc i vs.length →
        ¬ (pt : V) ∈ˢ appList (nlValS mC ctx ns ψ xs b i) vs)
    (hlive : nlLiveS mC ctx DB nP ns ψ xs b) :
    NodeMonoTyS mC ctx DB nP ns ψ xs b := by
  classical
  have hanc : (ns.getD (b - 1) default).anc = (ns.getD (b - 1) default).occ ∨
      (ns.getD (b - 1) default).anc = [] := by
    rcases hok.2.2.2.2.2 with ⟨he, -⟩ | ⟨he, -⟩
    · exact Or.inl he
    · exact Or.inr he
  have hQ : ∀ i n, HoleQS ctx (ns.getD (b - 1) default).anc i n →
      nlHole ctx ns b i ∧ n = nlArity ctx ns b i :=
    fun i n h => holeQS_nlArity hanc h
  have hval := nlKeyS_val mC ctx nP ns ψ xs hb
  unfold nlLiveS at hlive
  rw [← hval] at hlive
  change NodeMonoOnS mC ctx DB nP ns ψ xs
    (NodeKeyPlacedS mC.M ψ (ns.getD (b - 1) default)) b
  let τ := nlValS mC ctx ns ψ xs b
  generalize ht : ns.getD (b - 1) default = t at *
  generalize hDdef : nlDbS mC DB ns b = D at *
  have hocc : ctx.hiAt t.anc.length ≤ ctx.hiAt t.occ.length := by
    rcases hok.2.2.2.2.2 with ⟨he, -⟩ | ⟨he, -⟩
    · rw [he]; exact Nat.le_refl _
    · rw [he]; simp only [NestCtx.hiAt, List.length_nil]; omega
  obtain ⟨hfr, -, -, -, -, -⟩ := hok
  generalize hw : ctx.sort.eval ψ = w at *
  cases hfr with
  | frame hne' hhd hhdC hnd hinst hblk hgrp hctors hkty hwalk =>
  rename_i ctors
  have F : FrameAtS m₁ ctx t.anc t.key.lvls t.key.ds t.grp D :=
    ⟨hcov, hD, hhead, hul, hlenP, hkey, hnd, hinst, hgrp, hkty⟩
  have hkp' : keyValsS m₁.M ψ t.key.ds = nlKeyS mC ns ψ b := funext hkp
  -- the flat relation at the stack the node's frame is derived under
  let T : (Nat → V) → Prop := fun σ => ∀ x ∈ t.key.ds, FvarsOk m₁.M ψ σ x
  let P₀ := belowDomS τ ctx.nP (ctx.hiAt t.anc.length) (nlArity ctx ns b) T
  let R₀ := belowRelS τ ctx.nP (ctx.hiAt t.anc.length) (nlArity ctx ns b) T
  have hR₀ : HoleRelAS w ctx t.anc P₀ R₀ :=
    belowRelS_holeRel (fun i n h => (hQ i n h).2) (fun hw0 => hptT hw0)
  have hgr : ∀ σ, P₀ σ → ∀ x ∈ t.key.ds, FvarsOk m₁.M ψ σ x ∧ WellDenoted m₁.M ψ σ ρ₀ x :=
    fun σ hσ x hx => ⟨hσ.2.2 x hx, F.keyArgsWD hoff₁ hne' hσ.2.2 x hx⟩
  have hP₀τ : P₀ τ := ⟨fun _ _ => rfl, fun _ _ _ _ _ => Subset.refl _, hgrT⟩
  -- N3 at the true valuation
  have hN3 : ∀ c, InGrpS D t.grp c → ∀ is,
      FitsS (D.ids c (keyLvS D ψ t.key.lvls) (keyValsS m₁.M ψ t.key.ds τ)) is →
        D.w (keyLvS D ψ t.key.lvls) = w := by
    intro c hc is his
    obtain ⟨-, -, -, -, hST, hsort, -, hsem⟩ := F.keyInst hoff₁ (F.gidx_lt hc.1)
    rw [F.member_gidx hc.1] at hST hsort hsem
    rw [keyInst_sort m₁ hST hsort ((hsem ψ τ (hgr τ hP₀τ)).2 (by rw [hψ, hkp']; exact hlive))
      his]
    exact hw
  -- the patch: the valuations agreeing with the true one above the frames
  refine nodeMonoOnS_patch (h := ctx.hiAt t.anc.length) (H' := fun σ =>
      NodeKeyPlacedS mC.M ψ t σ ∧ ∀ l, ctx.hiAt t.anc.length ≤ l → σ l = τ l)
    (fun x hx => (hkey x (ht ▸ hx)).2.1)
    (fun σ hσ => ⟨fun x hx => FvarsOk.congr_σS (fun l hl => (patchS_lt hl).symm)
      (hkey x hx).2.1 (hσ x hx), fun l hl => patchS_ge hl⟩) ?_
  by_cases hW : w ≠ 0 → D.w (keyLvS D ψ t.key.lvls) = w
  · let K : ContAccKitS m₁.M ψ w ctx env₁ :=
      ContAccKitS.nested m₁ ψ w ctx (frameStepS_of (frameReadS_of m₁ hoff₁ ψ w ctx))
    have hJ : CtorsJS m₁ ψ w ctx
        ((ConLeche.grpNews t.key.lvls t.key.ds (ctx.hiAt t.anc.length) t.grp).reverse ++ t.anc)
        (ctx.hiAt t.anc.length + t.grp.length) t.key.lvls t.key.ds (t.grp.map (·.1))
        (ConLeche.grpHoles (ctx.hiAt t.anc.length) t.grp) ctors :=
      ContAccKitS.nested_ctorsJ m₁ ψ w ctx _ ▸ posD_accS K (redSoundS_of m₁ hoff₁ ψ) hwalk
    have hokK : ContOkS m₁ ψ w ctx := ⟨hcov, hw⟩
    -- every group constructor accessible
    have hacc : ∀ g j, g < D.N → j < D.nctors g →
        FrameCtorAccTS D (keyLvS D ψ t.key.lvls) (keyValsS m₁.M ψ t.key.ds) w
          (HoleQS ctx t.anc) ctx.nP
          (fitRelS D (keyLvS D ψ t.key.lvls) (keyValsS m₁.M ψ t.key.ds) R₀)
          (InGrpS D t.grp) g j := by
      intro g j hgN hj
      have hg := hall g hgN
      obtain ⟨nP', L, hL, hLl, hLj⟩ := (F.cov.block D hD).ctors g hg.1
      have hjL : j < L.length := by rw [hLl]; exact hj
      obtain ⟨iT, hfc⟩ := hLj j hjL
      obtain ⟨-, -, -, ⟨-, hrdC⟩, -⟩ := m₁.lfp_ok D hD
      obtain ⟨cv', iT', hf', -⟩ := hrdC g hg.1 j hj
      rw [hfc] at hf'
      simp only [Option.some.injEq, ConLeche.ConstantInfo.ctorInfo.injEq] at hf'
      obtain ⟨-, rfl, -, -⟩ := hf'
      have hmem : L[j] ∈ ctors := groupCtors_memR hctors hg.2 hL _ (List.getElem_mem hjL)
      have hwk := hJ hokK (hiAt_frame' ctx t.anc t.key.lvls t.key.ds t.grp) (F.holeRel hoff₁ hR₀ hW)
        (· ∈ ctors)
        (fun x crest hx hcr ⟨ty, u, hty, hsort⟩ => by
          obtain ⟨C, hC, nP₁, L₁, hL₁, hxL⟩ := groupCtors_mem_inv hctors x hx
          obtain ⟨c, hc, rfl⟩ : ∃ c, c < D.k ∧ D.member c = C := by
            have hm := (F.grp_iff C).mp hC
            obtain ⟨c, hc, he⟩ := List.getElem_of_mem hm
            exact ⟨c, by rw [← F.kN]; exact hc, by rw [F.member_get (by rw [← F.kN]; exact hc), he]⟩
          obtain ⟨nP₂, L₂, hL₂, -, hL₂j⟩ := (F.cov.block D hD).ctors c hc
          rw [hL₁] at hL₂
          obtain ⟨rfl, rfl⟩ : nP₁ = nP₂ ∧ L₁ = L₂ := by simpa using hL₂
          obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hxL
          obtain ⟨iT₂, hf₂⟩ := hL₂j j' hj'
          have hwc := m₁.wf.consts _ (ConLeche.Env.find?_mem hf₂)
          exact F.crestDom hoff₁ hR₀ hgr
            (by rw [Expr.hasFvar_instantiateLevelParams]; exact hwc.1)
            (by rw [Expr.looseBVarsBounded_instantiateLevelParams]; exact hwc.2.2.2.1)
            hcr hty hsort)
        (fun _ hx => hx) L[j] hmem
      exact F.ctorAcc hoff₁ hR₀ hgr hW hg.1 hj hfc hwk
    rw [hψ, hkp'] at hacc
    subst hDdef
    refine nodeMonoOnS_of_ctorAcc hb (m₁.lfp_ok _ hD).1 (Q := HoleQS ctx t.anc)
      (R₀ := fitRelS (nlDbS mC DB ns b) (nlψS envC ns ψ b) (nlKeyS mC ns ψ b) R₀)
      (Gc := InGrpS (nlDbS mC DB ns b) t.grp) hQ hall ?_ hacc
    intro σ ⟨hTσ, habove⟩ hag hbelow hfit _
    refine ⟨⟨⟨fun l hl => ?_, fun l hl1 hl2 is hn => hbelow l ⟨hl1, by
        show l < ctx.hiAt (ns.getD (b - 1) default).occ.length
        rw [ht]; exact Nat.lt_of_lt_of_le hl2 hocc⟩ is hn,
      hann σ hTσ⟩, hP₀τ⟩, hfit, hlive⟩
    by_cases hlh : ctx.hiAt t.anc.length ≤ l
    · exact habove l hlh
    · exact hag l fun ⟨h1, _⟩ => hl ⟨h1, by omega⟩
  · -- the block is not at the walk's level: no constructor fits at all
    have hw0 : w ≠ 0 := fun h => hW fun h' => absurd h h'
    have hnofit : ∀ c, c < D.N → ∀ is,
        ¬ FitsS (D.ids c (keyLvS D ψ t.key.lvls) (keyValsS m₁.M ψ t.key.ds τ)) is :=
      fun c hc is his => hW fun _ => hN3 c (hall c hc) is his
    intro σ _ _ _ hfit hidx Y hY _ tt c j fs hc hf
    exfalso
    rw [hDdef] at hfit hidx hY hf hc
    rw [← hψ, ← hkp'] at hfit hf
    rw [← hψ] at hidx hY
    rw [← hval, ← hkp'] at hidx hY
    have hle0 : TupleLe D.N (D.idx (keyLvS D ψ t.key.lvls) (keyValsS m₁.M ψ t.key.ds σ)) Y
        (D.carrier (keyLvS D ψ t.key.lvls) (keyValsS m₁.M ψ t.key.ds σ)) := by
      intro m hm u hu
      rw [hidx m hm] at hu
      obtain ⟨is, his, -⟩ := ConLeche.SetModel.mem_towerSet_elim' hu
      exact absurd his (hnofit m hm is)
    have hY' : InTupleSpace (D.w (keyLvS D ψ t.key.lvls)) D.N
        (D.idx (keyLvS D ψ t.key.lvls) (keyValsS m₁.M ψ t.key.ds σ)) Y :=
      fun m hm => by rw [hidx m hm]; exact hY m hm
    have hcl : LfpClauseS m₁.M D := (m₁.lfp_ok D hD).1
    have hf' := hcl.fitsMono _ _ hfit Y _ hY' (lfpTuple_mem _ _ _ _) hle0 c hc tt j fs hf
    have hres := hcl.resIdxFit _ _ hfit c hc j hf'.1 fs hf'.2.1
    have hmem := ptAt_mkTower_mem (w := D.u c (keyLvS D ψ t.key.lvls)) hres
    have hmem' : ptAt (D.u c (keyLvS D ψ t.key.lvls)) (mkTower (D.resIdx (keyLvS D ψ t.key.lvls)
        c j (keyValsS m₁.M ψ t.key.ds σ)
        (D.holes (keyLvS D ψ t.key.lvls) (keyValsS m₁.M ψ t.key.ds σ)
          (D.carrier (keyLvS D ψ t.key.lvls) (keyValsS m₁.M ψ t.key.ds σ))) fs)) ∈ˢ
        D.idx (keyLvS D ψ t.key.lvls) (keyValsS m₁.M ψ t.key.ds τ) c := by
      rw [← hidx c hc]; exact hmem
    obtain ⟨is, his, -⟩ := ConLeche.SetModel.mem_towerSet_elim' hmem'
    exact hnofit c hc is his

end ConLeche.Model
