module

public import ConLeche.Model.Inductives.TargetNodeList
public import ConLeche.Model.Inductives.ContFrameAccS

public section

/-!
# A derived node's monotonicity from its constructors' accessibility (task NOTERM, Gen bulk W7)

`NodeMonoS` (`TargetNodeList.lean`, the `trans` of the admissible frames `nodeAdmS` at a derived
node) from the accessibility of the node's container constructors along a frame relation
relating every valuation below the true one to the true one (`FrameCtorAccTS`,
`ContFrameAccS.lean`, the index-tuple-free form the walked constructor's support gives,
`FrameAtS.ctorAcc`): a fit at holes below the true carrier is first moved to the true carrier at
the same frame (the clause's `fitsMono`, the index sets agreeing), then along the relation
(`hwalk_of_frameCtorAccTS`), the held enclosing items growing because the hole values do.  No
monotone induction (`posD_mono` is not ported, Overnight decision 1).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory ConLeche.SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Name NestCtx PosTree)

universe w

variable {V : Type w} [SetTheory V]

variable {envC : Env} {mC : EnvModelS V envC} {ctx : NestCtx} {DB : LfpDatumS V} {nP : Nat}
  {ns : List PosTree} {ψ : Name → Nat} {xs : List V}

/-- **A derived node's monotonicity from its constructors' accessibility**: along a relation
relating every valuation below the true one (where the key fits with the true index sets) to the
true one, whose admissible items are hole levels of the node, every constructor of the node's
block accessible over a group covering the block's components. -/
theorem nodeMonoS_of_ctorAcc {M : Name → List Nat → V} {b : Nat} (hb : b ≠ 0)
    (hcl : LfpClauseS M (nlDbS mC DB ns b)) {w' : Nat} {Q : Nat → Nat → Prop}
    {R₀ : FrameRelS V} {Gc : Nat → Prop}
    (hQ : ∀ i n, Q i n → nlHole ctx ns b i)
    (hGc : ∀ c, c < (nlDbS mC DB ns b).N → Gc c)
    (hR : ∀ σ : Nat → V, (∀ l, ¬ nlHole ctx ns b l → σ l = nlValS mC ctx ns ψ xs b l) →
      (∀ l, nlHole ctx ns b l → ∀ is : List V,
        appList (σ l) is ⊆ˢ appList (nlValS mC ctx ns ψ xs b l) is) →
      FitsS ((nlDbS mC DB ns b).params (nlψS envC ns ψ b)) (nlKeyS mC ns ψ b σ) →
      (∀ c, c < (nlDbS mC DB ns b).N →
        (nlDbS mC DB ns b).idx (nlψS envC ns ψ b) (nlKeyS mC ns ψ b σ) c
          = (nlDbS mC DB ns b).idx (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b) c) →
      R₀ σ (nlValS mC ctx ns ψ xs b))
    (hacc : ∀ g j, g < (nlDbS mC DB ns b).N → j < (nlDbS mC DB ns b).nctors g →
      FrameCtorAccTS (nlDbS mC DB ns b) (nlψS envC ns ψ b) (nlKeyS mC ns ψ b) w' Q ctx.nP R₀ Gc
        g j) :
    NodeMonoS mC ctx DB nP ns ψ xs b := by
  classical
  intro σ hag hbelow hfit hidx Y hY hle t c j fs hc hf
  have hval := nlKeyS_val mC ctx nP ns ψ xs hb
  -- the fit at the true carrier, at the same frame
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
  -- along the relation
  have h := hwalk_of_frameCtorAccTS (hR σ hag hbelow hfit hidx)
    (fun g hg _ => by rw [hidx g hg, hval])
    (fun o hQo hH => hbelow o.1 (hQ o.1 _ hQo) o.2.1 _ hH) (hacc c j hc hf.1) hf'
  rwa [hval] at h

end ConLeche.Model
