module

public import ConLeche.Model.Inductives.TargetNodeMonoS
public import ConLeche.Model.Inductives.ContFrameReadS
import ConLeche.Model.Inductives.BlockAccS

public section

/-!
# A derived node's monotonicity from its own frame derivation (task NOTERM, Gen bulk W9)

`nodeMonoS_of_walk` — `NodeMonoS` (`TargetNodeList.lean`) at a derived node `b` of a node list,
from the node's frame derivation (`PosNodeOk`'s `.frame` judgment at the stack `t.anc`) read at a
model `m₁` of the WALK's environment: the `.ctors` sub-derivation is accessible (`posD_accS` at
the nested kit, `CtorsJS`), its walked constructors are (`FrameAtS.ctorAcc`), and the
constructors' accessibility along the hole relation's fitting pairs gives the monotonicity
(`nodeMonoS_of_ctorAcc`).  The premises are the transfer from `m₁` to the node list's model
(`hψ`, `hkp`: the key's levels and values agree, `hD`: the node's block is `m₁`'s), the whole block
in the node's group (`hall`), and the hole relation of the node's frame stack (`hR₀`, its frames
placing the key's leaves `hgr`, relating every valuation below the true one to the true one
`hrel`), with the block at the walk's level (`hW`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory ConLeche.SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Expr Name Level ConstantVal NestCtx NestHole PosTree PosNodeOk PosD pureOps ρ₀)

universe w

variable {V : Type w} [SetTheory V]

variable {env₁ envC : Env} {mC : EnvModelS V envC} {ctx : NestCtx} {DB : LfpDatumS V} {nP : Nat}
  {ns : List PosTree} {ψ : Name → Nat} {xs : List V}

/-- An admissible item of a node's own frame stack is a hole level of the node. -/
theorem holeQS_nlHole {b : Nat} (hok : PosNodeOk (pureOps .verified) env₁ ctx (ns.getD (b - 1) default))
    {i n : Nat} (h : HoleQS ctx (ns.getD (b - 1) default).anc i n) : nlHole ctx ns b i := by
  have := holeQS_lt h
  refine ⟨this.1, Nat.lt_of_lt_of_le this.2 ?_⟩
  simp only [NestCtx.hiAt]
  rcases hok.2.2.2.2.2 with ⟨he, -⟩ | ⟨he, -⟩
  · rw [he]; exact Nat.le_refl _
  · rw [he]; simp

set_option maxHeartbeats 800000 in
-- the frame rule inverted, the walked constructors' judgment and one `FrameAtS.ctorAcc` per
-- constructor, then `nodeMonoS_of_ctorAcc`
/-- **A derived node's monotonicity from its own frame derivation** (see the module
docstring). -/
theorem nodeMonoS_of_walk (m₁ : EnvModelS V env₁) (hoff₁ : OffBase env₁ m₁.M) {b : Nat}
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
    (hall : ∀ c, c < (nlDbS mC DB ns b).N → InGrpS (nlDbS mC DB ns b) (ns.getD (b - 1) default).grp c)
    {P₀ : (Nat → V) → Prop} {R₀ : FrameRelS V}
    (hR₀ : HoleRelAS (ctx.sort.eval ψ) ctx (ns.getD (b - 1) default).anc P₀ R₀)
    (hgr : ∀ σ, P₀ σ → ∀ x ∈ (ns.getD (b - 1) default).key.ds,
      FvarsOk m₁.M ψ σ x ∧ WellDenoted m₁.M ψ σ ρ₀ x)
    (hW : ctx.sort.eval ψ ≠ 0 →
      (nlDbS mC DB ns b).w (keyLvS (nlDbS mC DB ns b) ψ (ns.getD (b - 1) default).key.lvls)
        = ctx.sort.eval ψ)
    (hrel : ∀ σ : Nat → V, (∀ l, ¬ nlHole ctx ns b l → σ l = nlValS mC ctx ns ψ xs b l) →
      (∀ l, nlHole ctx ns b l → ∀ is : List V,
        appList (σ l) is ⊆ˢ appList (nlValS mC ctx ns ψ xs b l) is) →
      FitsS ((nlDbS mC DB ns b).params (nlψS envC ns ψ b)) (nlKeyS mC ns ψ b σ) →
      (∀ c, c < (nlDbS mC DB ns b).N →
        (nlDbS mC DB ns b).idx (nlψS envC ns ψ b) (nlKeyS mC ns ψ b σ) c
          = (nlDbS mC DB ns b).idx (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b) c) →
      R₀ σ (nlValS mC ctx ns ψ xs b))
    (hlive : nlLiveS mC ctx DB nP ns ψ xs b) :
    NodeMonoS mC ctx DB nP ns ψ xs b := by
  classical
  have hQ : ∀ i n, HoleQS ctx (ns.getD (b - 1) default).anc i n → nlHole ctx ns b i :=
    fun i n h => holeQS_nlHole hok h
  generalize ht : ns.getD (b - 1) default = t at *
  generalize hDdef : nlDbS mC DB ns b = D at *
  obtain ⟨hfr, -, -, -, -, -⟩ := hok
  generalize hw : ctx.sort.eval ψ = w at *
  cases hfr with
  | frame hne hhd hhdC hnd hinst hblk hgrp hctors hkty hwalk =>
  rename_i ctors
  have F : FrameAtS m₁ ctx t.anc t.key.lvls t.key.ds t.grp D :=
    ⟨hcov, hD, hhead, hul, hlenP, hkey, hnd, hinst, hgrp, hkty⟩
  let K : ContAccKitS m₁.M ψ w ctx env₁ :=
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
        (HoleQS ctx t.anc) ctx.nP (fitRelS D (keyLvS D ψ t.key.lvls) (keyValsS m₁.M ψ t.key.ds) R₀)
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
          (by rw [Expr.looseBVarsBounded_instantiateLevelParams]; exact hwc.2.2.2.1) hcr hty hsort)
      (fun _ hx => hx) L[j] hmem
    exact F.ctorAcc hoff₁ hR₀ hgr hW hg.1 hj hfc hwk
  have hkp' : keyValsS m₁.M ψ t.key.ds = nlKeyS mC ns ψ b := funext hkp
  rw [hψ, hkp'] at hacc
  subst hDdef
  refine nodeMonoS_of_ctorAcc hb (m₁.lfp_ok _ hD).1 (Q := HoleQS ctx t.anc)
    (R₀ := fitRelS (nlDbS mC DB ns b) (nlψS envC ns ψ b) (nlKeyS mC ns ψ b) R₀)
    (Gc := InGrpS (nlDbS mC DB ns b) t.grp) hQ hall ?_ hacc
  · intro σ hag hbelow hfit hidx
    refine ⟨hrel σ hag hbelow hfit hidx, hfit, ?_⟩
    show FitsS _ (nlKeyS mC ns ψ b (nlValS mC ctx ns ψ xs b))
    rw [nlKeyS_val mC ctx nP ns ψ xs hb]
    unfold nlLiveS at hlive
    exact hlive

end ConLeche.Model
