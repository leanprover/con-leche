module

public import ConLeche.Model.Inductives.TargetNodeMono
public import ConLeche.Model.Inductives.ContFrameRead
import ConLeche.Model.Inductives.BlockAcc
import ConLeche.Model.Inductives.ContKey
import ConLeche.Model.Capstone
import ConLeche.Model.Rules.Sound
import ConLeche.SetModel.IdxTuple

public section

/-!
# A derived node's monotonicity from its own frame derivation (task NOTERM, Gen bulk W9, W12)

`NodeMono` (`TargetNodeList.lean`) at a derived node `b` of a node list, from the node's frame
derivation (`PosNodeOk`'s `.frame` judgment at the stack `t.anc`) read at a model `m₁` of the
WALK's environment: the `.ctors` sub-derivation is accessible (`posD_acc` at the nested kit,
`CtorsJ`), its walked constructors are (`FrameAt.ctorAcc`), and the constructors'
accessibility along the hole relation's fitting pairs gives the monotonicity.

The hole relation is the FLAT one (`belowRel`): two frames related when each agrees with the
true valuation off the stack's holes, lies below it on them, and places the key's leaves.  Its
admissible items never hold the point where the true valuation's do not (`hptT`); the key's
leaves are graded at its frames by the key's `familyKeyCheck` certificates
(`FrameAt.keyArgsWD`).  Three reductions make the walk's premises the node's own:

* **typed valuations** (`NodeMonoTy`, `TargetNodeList.lean`: `NodeMonoA` at the valuations
  PLACING THE KEY'S LEAVES, an admissible valuation's hole values lying in their hole types,
  `AdmVal.ty`, the old `AdmVal.sat`): the walk reads the key at its frames, so it cannot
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

variable {env₁ envC : Env} {mC : EnvModel V envC} {ctx : NestCtx} {DB : LfpDatum V} {nP : Nat}
  {ns : List PosTree} {ψ : Name → Nat} {xs : List V}

/-! ## The monotonicity at a class of valuations -/

section On

variable (mC ctx DB nP ns ψ xs)

/-- **`NodeMono` at the valuations satisfying `H`.** -/
@[expose] def NodeMonoOn (H : (Nat → V) → Prop) (b : Nat) : Prop :=
  ∀ σ : Nat → V, H σ → (∀ l, ¬ nlHole ctx ns b l → σ l = nlVal mC ctx ns ψ xs b l) →
    (∀ l, nlHole ctx ns b l → ∀ is : List V, is.length = nlArity ctx ns b l →
      appList (σ l) is ⊆ˢ appList (nlVal mC ctx ns ψ xs b l) is) →
    FitsS ((nlDb mC DB ns b).params (nlψ envC ns ψ b)) (nlKey mC ns ψ b σ) →
    (∀ c, c < (nlDb mC DB ns b).N →
      (nlDb mC DB ns b).idx (nlψ envC ns ψ b) (nlKey mC ns ψ b σ) c
        = (nlDb mC DB ns b).idx (nlψ envC ns ψ b) (nlFr mC ctx nP ns ψ xs b) c) →
    ∀ Y, InTupleSpace ((nlDb mC DB ns b).w (nlψ envC ns ψ b)) (nlDb mC DB ns b).N
      ((nlDb mC DB ns b).idx (nlψ envC ns ψ b) (nlFr mC ctx nP ns ψ xs b)) Y →
    TupleLe (nlDb mC DB ns b).N
      ((nlDb mC DB ns b).idx (nlψ envC ns ψ b) (nlFr mC ctx nP ns ψ xs b)) Y
      ((nlDb mC DB ns b).carrier (nlψ envC ns ψ b) (nlFr mC ctx nP ns ψ xs b)) →
    ∀ t c j fs, c < (nlDb mC DB ns b).N →
      (nlDb mC DB ns b).HFits (nlψ envC ns ψ b) (nlKey mC ns ψ b σ) Y t c j fs →
      (nlDb mC DB ns b).HFits (nlψ envC ns ψ b) (nlFr mC ctx nP ns ψ xs b)
        ((nlDb mC DB ns b).carrier (nlψ envC ns ψ b) (nlFr mC ctx nP ns ψ xs b)) t c j fs

end On

/-- `NodeMonoA` is the monotonicity at every valuation. -/
theorem nodeMonoAS_of_on {b : Nat} (h : NodeMonoOn mC ctx DB nP ns ψ xs (fun _ => True) b) :
    NodeMonoA mC ctx DB nP ns ψ xs b :=
  fun σ => h σ trivial

/-- **A derived node's monotonicity from its constructors' accessibility, at a class of
valuations** (`nodeMonoS_of_ctorAcc` with the relation asked only at the valuations of `H`). -/
theorem nodeMonoOnS_of_ctorAcc {M : Name → List Nat → V} {b : Nat} (hb : b ≠ 0)
    (hcl : LfpClause M (nlDb mC DB ns b)) {w' : Nat} {Q : Nat → Nat → Prop}
    {R₀ : FrameRel V} {Gc : Nat → Prop} {H : (Nat → V) → Prop}
    (hQ : ∀ i n, Q i n → nlHole ctx ns b i ∧ n = nlArity ctx ns b i)
    (hGc : ∀ c, c < (nlDb mC DB ns b).N → Gc c)
    (hR : ∀ σ : Nat → V, H σ → (∀ l, ¬ nlHole ctx ns b l → σ l = nlVal mC ctx ns ψ xs b l) →
      (∀ l, nlHole ctx ns b l → ∀ is : List V, is.length = nlArity ctx ns b l →
        appList (σ l) is ⊆ˢ appList (nlVal mC ctx ns ψ xs b l) is) →
      FitsS ((nlDb mC DB ns b).params (nlψ envC ns ψ b)) (nlKey mC ns ψ b σ) →
      (∀ c, c < (nlDb mC DB ns b).N →
        (nlDb mC DB ns b).idx (nlψ envC ns ψ b) (nlKey mC ns ψ b σ) c
          = (nlDb mC DB ns b).idx (nlψ envC ns ψ b) (nlFr mC ctx nP ns ψ xs b) c) →
      R₀ σ (nlVal mC ctx ns ψ xs b))
    (hacc : ∀ g j, g < (nlDb mC DB ns b).N → j < (nlDb mC DB ns b).nctors g →
      FrameCtorAccT (nlDb mC DB ns b) (nlψ envC ns ψ b) (nlKey mC ns ψ b) w' Q ctx.nP R₀ Gc
        g j) :
    NodeMonoOn mC ctx DB nP ns ψ xs H b := by
  classical
  intro σ hH hag hbelow hfit hidx Y hY hle t c j fs hc hf
  have hval := nlKeyS_val mC ctx nP ns ψ xs hb
  have hY' : InTupleSpace ((nlDb mC DB ns b).w (nlψ envC ns ψ b)) (nlDb mC DB ns b).N
      ((nlDb mC DB ns b).idx (nlψ envC ns ψ b) (nlKey mC ns ψ b σ)) Y :=
    fun m hm => by rw [hidx m hm]; exact hY m hm
  have hX : InTupleSpace ((nlDb mC DB ns b).w (nlψ envC ns ψ b)) (nlDb mC DB ns b).N
      ((nlDb mC DB ns b).idx (nlψ envC ns ψ b) (nlKey mC ns ψ b σ))
      (fun x => if Gc x then (nlDb mC DB ns b).carrier (nlψ envC ns ψ b)
        (nlKey mC ns ψ b (nlVal mC ctx ns ψ xs b)) x
        else (nlDb mC DB ns b).carrier (nlψ envC ns ψ b) (nlKey mC ns ψ b σ) x) := by
    intro m hm
    simp only [ite_eq_left (hGc m hm)]
    rw [hidx m hm, ← hval]; exact lfpTuple_mem _ _ _ _ m hm
  have hle' : TupleLe (nlDb mC DB ns b).N
      ((nlDb mC DB ns b).idx (nlψ envC ns ψ b) (nlKey mC ns ψ b σ)) Y
      (fun x => if Gc x then (nlDb mC DB ns b).carrier (nlψ envC ns ψ b)
        (nlKey mC ns ψ b (nlVal mC ctx ns ψ xs b)) x
        else (nlDb mC DB ns b).carrier (nlψ envC ns ψ b) (nlKey mC ns ψ b σ) x) := by
    intro m hm
    simp only [ite_eq_left (hGc m hm)]
    rw [hidx m hm, hval]; exact hle m hm
  have hf' := hcl.fitsMono _ _ hfit Y _ hY' hX hle' c hc t j fs hf
  have h := hwalk_of_frameCtorAccT (hR σ hH hag hbelow hfit hidx)
    (fun g hg _ => by rw [hidx g hg, hval])
    (fun o hQo hHo => by
      obtain ⟨hl, hn⟩ := hQ o.1 _ hQo
      exact hbelow o.1 hl o.2.1 hn _ hHo) (hacc c j hc hf.1) hf'
  rwa [hval] at h

/-- Weakening the class of valuations. -/
theorem NodeMonoOn.mono {H H' : (Nat → V) → Prop} {b : Nat}
    (h : NodeMonoOn mC ctx DB nP ns ψ xs H' b) (hH : ∀ σ, H σ → H' σ) :
    NodeMonoOn mC ctx DB nP ns ψ xs H b :=
  fun σ hσ => h σ (hH σ hσ)

/-! ## The patch above a level -/

/-- **A valuation patched above `h`**: `σ` below, `τ` from `h` on. -/
@[expose] def patch (h : Nat) (σ τ : Nat → V) : Nat → V :=
  fun l => if l < h then σ l else τ l

omit [SetTheory V] in
theorem patchS_lt {h : Nat} {σ τ : Nat → V} {l : Nat} (hl : l < h) : patch h σ τ l = σ l := by
  unfold patch; rw [ite_eq_left hl]

omit [SetTheory V] in
theorem patchS_ge {h : Nat} {σ τ : Nat → V} {l : Nat} (hl : h ≤ l) : patch h σ τ l = τ l := by
  unfold patch; rw [ite_eq_right (by omega)]

/-- **The patch**: a key scoped below `h` reads alike at a valuation and at its patch by the true
valuation above `h`, so the monotonicity at the patched valuations is the monotonicity. -/
theorem nodeMonoOnS_patch {b h : Nat} {H H' : (Nat → V) → Prop}
    (hds : ∀ x ∈ (ns.getD (b - 1) default).key.ds, Expr.WScoped h x)
    (hH : ∀ σ, H σ → H' (patch h σ (nlVal mC ctx ns ψ xs b)))
    (h' : NodeMonoOn mC ctx DB nP ns ψ xs H' b) : NodeMonoOn mC ctx DB nP ns ψ xs H b := by
  intro σ hσ hag hbelow hfit hidx Y hY hle t c j fs hc hf
  have hk : nlKey mC ns ψ b (patch h σ (nlVal mC ctx ns ψ xs b)) = nlKey mC ns ψ b σ :=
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
@[expose] def belowDom (τ : Nat → V) (lo hi : Nat) (ar : Nat → Nat) (T : (Nat → V) → Prop)
    (σ : Nat → V) : Prop :=
  (∀ l, ¬ (lo ≤ l ∧ l < hi) → σ l = τ l) ∧
    (∀ l, lo ≤ l → l < hi → ∀ is : List V, is.length = ar l →
      appList (σ l) is ⊆ˢ appList (τ l) is) ∧ T σ

/-- **The flat relation**: any two frames below `τ`. -/
@[expose] def belowRel (τ : Nat → V) (lo hi : Nat) (ar : Nat → Nat) (T : (Nat → V) → Prop) :
    FrameRel V :=
  fun σ σ' => belowDom τ lo hi ar T σ ∧ belowDom τ lo hi ar T σ'

/-- **The flat relation is a hole relation** of the stack `prog`, where `τ`'s admissible items
never hold the point (above `Prop`). -/
theorem belowRelS_holeRel {w : Nat} {prog : List NestHole} {τ : Nat → V} {ar : Nat → Nat}
    {T : (Nat → V) → Prop} (har : ∀ i n, HoleQ ctx prog i n → n = ar i)
    (hpt : w ≠ 0 → ∀ (i : Nat) (vs : List V), HoleQ ctx prog i vs.length →
      ¬ (pt : V) ∈ˢ appList (τ i) vs) :
    HoleRelA w ctx prog (belowDom τ ctx.nP (ctx.hiAt prog.length) ar T)
      (belowRel τ ctx.nP (ctx.hiAt prog.length) ar T) where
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

variable {env : Env} {m : EnvModel V env} {prog : List NestHole} {us : List Level}
  {ds : List Expr} {grp : List (Name × Expr)} {D : LfpDatum V}

/-- **A placed key is graded** (the frame's `familyKeyCheck` at its head, a full-grade
certificate run, `certsF_sound`). -/
theorem FrameAt.keyArgsWD (F : FrameAt m ctx prog us ds grp D) (hoff : OffBase env m.M)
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
  obtain ⟨tyC, hfam, hspine⟩ := familyKeyCheck_inv hfC0 hkey
  rw [← hmh] at hfC
  obtain ⟨-, hcl, hbcl, -, hsem⟩ := familyInst m hoff F.hD hmm hfC hfam F.hul φ
  have hnl : (tyC.instantiateLevelParams cv.levelParams us).fvarLeaves = [] :=
    Expr.fvarLeaves_eq_nil_of_not_hasFvar hcl
  have hfrT : Frame (ctx.hiAt prog.length) (tyC.instantiateLevelParams cv.levelParams us) :=
    ⟨ConLeche.Expr.WScoped.of_not_hasFvar hcl, hbcl, fun l hl => by
      rw [hnl] at hl; exact absurd hl List.not_mem_nil⟩
  exact (Rules.certsF_sound m (rulesInputsS_of m hoff φ) (checkSpineAt_certs hspine) hfrT
    (fun x hx => ⟨(F.key x hx).2.1, (F.key x hx).1, (F.key x hx).2.2⟩) σ
    (fun l hl => by rw [hnl] at hl; exact absurd hl List.not_mem_nil) hσ (hsem σ ρ₀).1.1).1

end KeyWD

/-! ## The true carrier's hole values never hold the point -/

/-- **A recorded block's hole values at its carrier never hold the point** at a positive level,
at their full arity (`accRel_ptFree` at the carrier's own pair): the member-hole half of
`nodeMonoTyS_of_walk`'s `hptT` (a member hole's true value is its hole value at the carrier,
`nodeValS_member_holeVal`; a frame hole's, along a full fit of its container's telescope,
`stackHole_ptFree`, `StackHolePt.lean`). -/
theorem holeVal_carrier_ptFree {D : LfpDatum V} (hkN : D.k ≤ D.N) {ψ : Name → Nat}
    {ps : List V} (hw : D.w ψ ≠ 0) {t : Nat} (ht : t < D.k) {vs : List V}
    (hlen : vs.length = D.nIdx t) :
    ¬ (pt : V) ∈ˢ appList (D.holeVal ψ ps (D.carrier ψ ps) t) vs := by
  have h := LfpDatum.accRel_ptFree hkN hw _ _
    ⟨D.carrier ψ ps, D.carrier ψ ps, lfpTuple_mem _ _ _ _, lfpTuple_mem _ _ _ _, rfl, rfl⟩
    t vs ⟨ht, hlen⟩
  rwa [LfpDatum.holes_getD ht] at h

/-! ## The monotonicity from the walk -/

set_option maxHeartbeats 1600000 in
-- the frame rule inverted, the walked constructors' judgment and one `FrameAt.ctorAcc` per
-- constructor, then `nodeMonoOnS_of_ctorAcc`; the level case split (N3) doubles it
/-- **A derived node's monotonicity from its own frame derivation** (see the module docstring),
at the valuations placing its key's leaves.  The premises: the model `m₁` of the walk's
environment, the node's block one of its blocks holding the node's head at the key's arities,
the whole block in the node's group (`hall`); the key read alike in `m₁` and the list's model
(`hkp`, its leaves' types alike `hann`); and two facts of the TRUE valuation of the node's
frame stack: it places the key's leaves (`hgrT`) and its admissible items never hold the point
above `Prop` (`hptT`). -/
theorem nodeMonoTyS_of_walk (m₁ : EnvModel V env₁) (hoff₁ : OffBase env₁ m₁.M) {b : Nat}
    (hb : b ≠ 0) (hcov : ContCover m₁ ctx)
    (hok : PosNodeOk (pureOps .verified) env₁ ctx (ns.getD (b - 1) default))
    (hD : nlDb mC DB ns b ∈ m₁.lfpBlocks)
    (hhead : ∃ mm, mm < (nlDb mC DB ns b).k ∧
      (nlDb mC DB ns b).member mm = ((ns.getD (b - 1) default).grp.headD default).1)
    (hul : (ns.getD (b - 1) default).key.lvls.length = (nlDb mC DB ns b).lps.length)
    (hlenP : (ns.getD (b - 1) default).key.ds.length = (nlDb mC DB ns b).nP)
    (hkey : KeyArgsOk (ns.getD (b - 1) default).key.ds
      (ctx.hiAt (ns.getD (b - 1) default).anc.length))
    (hψ : keyLv (nlDb mC DB ns b) ψ (ns.getD (b - 1) default).key.lvls = nlψ envC ns ψ b)
    (hkp : ∀ σ, keyVals m₁.M ψ (ns.getD (b - 1) default).key.ds σ = nlKey mC ns ψ b σ)
    (hann : ∀ σ, NodeKeyPlaced mC.M ψ (ns.getD (b - 1) default) σ →
      NodeKeyPlaced m₁.M ψ (ns.getD (b - 1) default) σ)
    (hall : ∀ c, c < (nlDb mC DB ns b).N →
      InGrp (nlDb mC DB ns b) (ns.getD (b - 1) default).grp c)
    (hgrT : NodeKeyPlaced m₁.M ψ (ns.getD (b - 1) default) (nlVal mC ctx ns ψ xs b))
    (hptT : ctx.sort.eval ψ ≠ 0 → ∀ (i : Nat) (vs : List V),
      HoleQ ctx (ns.getD (b - 1) default).anc i vs.length →
        ¬ (pt : V) ∈ˢ appList (nlVal mC ctx ns ψ xs b i) vs)
    (hlive : nlLive mC ctx DB nP ns ψ xs b) :
    NodeMonoTy mC ctx DB nP ns ψ xs b := by
  classical
  have hanc : (ns.getD (b - 1) default).anc = (ns.getD (b - 1) default).occ ∨
      (ns.getD (b - 1) default).anc = [] := by
    rcases hok.2.2.2.2.2 with ⟨he, -⟩ | ⟨he, -⟩
    · exact Or.inl he
    · exact Or.inr he
  have hQ : ∀ i n, HoleQ ctx (ns.getD (b - 1) default).anc i n →
      nlHole ctx ns b i ∧ n = nlArity ctx ns b i :=
    fun i n h => holeQS_nlArity hanc h
  have hval := nlKeyS_val mC ctx nP ns ψ xs hb
  unfold nlLive at hlive
  rw [← hval] at hlive
  change NodeMonoOn mC ctx DB nP ns ψ xs
    (NodeKeyPlaced mC.M ψ (ns.getD (b - 1) default)) b
  let τ := nlVal mC ctx ns ψ xs b
  generalize ht : ns.getD (b - 1) default = t at *
  generalize hDdef : nlDb mC DB ns b = D at *
  have hocc : ctx.hiAt t.anc.length ≤ ctx.hiAt t.occ.length := by
    rcases hok.2.2.2.2.2 with ⟨he, -⟩ | ⟨he, -⟩
    · rw [he]; exact Nat.le_refl _
    · rw [he]; simp only [NestCtx.hiAt, List.length_nil]; omega
  obtain ⟨hfr, -, -, -, -, -⟩ := hok
  generalize hw : ctx.sort.eval ψ = w at *
  cases hfr with
  | frame hne' hhd hhdC hnd hinst hblk hgrp hctors hkty hwalk =>
  rename_i ctors
  have F : FrameAt m₁ ctx t.anc t.key.lvls t.key.ds t.grp D :=
    ⟨hcov, hD, hhead, hul, hlenP, hkey, hnd, hinst, hgrp, hkty⟩
  have hkp' : keyVals m₁.M ψ t.key.ds = nlKey mC ns ψ b := funext hkp
  -- the flat relation at the stack the node's frame is derived under
  let T : (Nat → V) → Prop := fun σ => ∀ x ∈ t.key.ds, FvarsOk m₁.M ψ σ x
  let P₀ := belowDom τ ctx.nP (ctx.hiAt t.anc.length) (nlArity ctx ns b) T
  let R₀ := belowRel τ ctx.nP (ctx.hiAt t.anc.length) (nlArity ctx ns b) T
  have hR₀ : HoleRelA w ctx t.anc P₀ R₀ :=
    belowRelS_holeRel (fun i n h => (hQ i n h).2) (fun hw0 => hptT hw0)
  have hgr : ∀ σ, P₀ σ → ∀ x ∈ t.key.ds, FvarsOk m₁.M ψ σ x ∧ WellDenoted m₁.M ψ σ ρ₀ x :=
    fun σ hσ x hx => ⟨hσ.2.2 x hx, F.keyArgsWD hoff₁ hne' hσ.2.2 x hx⟩
  have hP₀τ : P₀ τ := ⟨fun _ _ => rfl, fun _ _ _ _ _ => Subset.refl _, hgrT⟩
  -- N3 at the true valuation
  have hN3 : ∀ c, InGrp D t.grp c → ∀ is,
      FitsS (D.ids c (keyLv D ψ t.key.lvls) (keyVals m₁.M ψ t.key.ds τ)) is →
        D.w (keyLv D ψ t.key.lvls) = w := by
    intro c hc is his
    obtain ⟨-, -, -, -, hST, hsort, -, hsem⟩ := F.keyInst hoff₁ (F.gidx_lt hc.1)
    rw [F.member_gidx hc.1] at hST hsort hsem
    rw [keyInst_sort m₁ hST hsort ((hsem ψ τ (hgr τ hP₀τ)).2 (by rw [hψ, hkp']; exact hlive))
      his]
    exact hw
  -- the patch: the valuations agreeing with the true one above the frames
  refine nodeMonoOnS_patch (h := ctx.hiAt t.anc.length) (H' := fun σ =>
      NodeKeyPlaced mC.M ψ t σ ∧ ∀ l, ctx.hiAt t.anc.length ≤ l → σ l = τ l)
    (fun x hx => (hkey x (ht ▸ hx)).2.1)
    (fun σ hσ => ⟨fun x hx => FvarsOk.congr_σ (fun l hl => (patchS_lt hl).symm)
      (hkey x hx).2.1 (hσ x hx), fun l hl => patchS_ge hl⟩) ?_
  by_cases hW : w ≠ 0 → D.w (keyLv D ψ t.key.lvls) = w
  · let K : ContAccKit m₁.M ψ w ctx env₁ :=
      ContAccKit.nested m₁ ψ w ctx (frameStepS_of (frameReadS_of m₁ hoff₁ ψ w ctx))
    have hJ : CtorsJ m₁ ψ w ctx
        ((ConLeche.grpNews t.key.lvls t.key.ds (ctx.hiAt t.anc.length) t.grp).reverse ++ t.anc)
        (ctx.hiAt t.anc.length + t.grp.length) t.key.lvls t.key.ds (t.grp.map (·.1))
        (ConLeche.grpHoles (ctx.hiAt t.anc.length) t.grp) ctors :=
      ContAccKit.nested_ctorsJ m₁ ψ w ctx _ ▸ posD_acc K (redSoundS_of m₁ hoff₁ ψ) hwalk
    have hokK : ContOk m₁ ψ w ctx := ⟨hcov, hw⟩
    -- every group constructor accessible
    have hacc : ∀ g j, g < D.N → j < D.nctors g →
        FrameCtorAccT D (keyLv D ψ t.key.lvls) (keyVals m₁.M ψ t.key.ds) w
          (HoleQ ctx t.anc) ctx.nP
          (fitRel D (keyLv D ψ t.key.lvls) (keyVals m₁.M ψ t.key.ds) R₀)
          (InGrp D t.grp) g j := by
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
    refine nodeMonoOnS_of_ctorAcc hb (m₁.lfp_ok _ hD).1 (Q := HoleQ ctx t.anc)
      (R₀ := fitRel (nlDb mC DB ns b) (nlψ envC ns ψ b) (nlKey mC ns ψ b) R₀)
      (Gc := InGrp (nlDb mC DB ns b) t.grp) hQ hall ?_ hacc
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
        ¬ FitsS (D.ids c (keyLv D ψ t.key.lvls) (keyVals m₁.M ψ t.key.ds τ)) is :=
      fun c hc is his => hW fun _ => hN3 c (hall c hc) is his
    intro σ _ _ _ hfit hidx Y hY _ tt c j fs hc hf
    exfalso
    rw [hDdef] at hfit hidx hY hf hc
    rw [← hψ, ← hkp'] at hfit hf
    rw [← hψ] at hidx hY
    rw [← hval, ← hkp'] at hidx hY
    have hle0 : TupleLe D.N (D.idx (keyLv D ψ t.key.lvls) (keyVals m₁.M ψ t.key.ds σ)) Y
        (D.carrier (keyLv D ψ t.key.lvls) (keyVals m₁.M ψ t.key.ds σ)) := by
      intro m hm u hu
      rw [hidx m hm] at hu
      obtain ⟨is, his, -⟩ := ConLeche.SetModel.mem_towerSet_elim' hu
      exact absurd his (hnofit m hm is)
    have hY' : InTupleSpace (D.w (keyLv D ψ t.key.lvls)) D.N
        (D.idx (keyLv D ψ t.key.lvls) (keyVals m₁.M ψ t.key.ds σ)) Y :=
      fun m hm => by rw [hidx m hm]; exact hY m hm
    have hcl : LfpClause m₁.M D := (m₁.lfp_ok D hD).1
    have hf' := hcl.fitsMono _ _ hfit Y _ hY' (lfpTuple_mem _ _ _ _) hle0 c hc tt j fs hf
    have hres := hcl.resIdxFit _ _ hfit c hc j hf'.1 fs hf'.2.1
    have hmem := ptAt_mkTower_mem (w := D.u c (keyLv D ψ t.key.lvls)) hres
    have hmem' : ptAt (D.u c (keyLv D ψ t.key.lvls)) (mkTower (D.resIdx (keyLv D ψ t.key.lvls)
        c j (keyVals m₁.M ψ t.key.ds σ)
        (D.holes (keyLv D ψ t.key.lvls) (keyVals m₁.M ψ t.key.ds σ)
          (D.carrier (keyLv D ψ t.key.lvls) (keyVals m₁.M ψ t.key.ds σ))) fs)) ∈ˢ
        D.idx (keyLv D ψ t.key.lvls) (keyVals m₁.M ψ t.key.ds τ) c := by
      rw [← hidx c hc]; exact hmem
    obtain ⟨is, his, -⟩ := ConLeche.SetModel.mem_towerSet_elim' hmem'
    exact hnofit c hc is his

end ConLeche.Model
