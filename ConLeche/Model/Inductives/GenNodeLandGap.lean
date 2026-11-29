module

public import ConLeche.Model.Inductives.GenClassNodes

public section

/-!
# The landing at the canonical admissible frames cannot go up (task NOTERM, Gen bulk W6)

`canonAdmS` (`TargetNodeList.lean`) admits a frame of node `b` at EVERY hypothesis predicate
`G`: its only constraint on `G` is the conditional fit transfer (`trans`).  In particular the
empty predicate is admissible at the true frame (`canonAdmS_true_empty`).  `NodeLands`' middle
arm (`G b' m' t' y`, the kit's case (2), `SetModel/NestRec.lean`: an element at a PARAMETER
position of the frame) is then never available, and a call from node `b` can land only at `b`
itself or at a node of greater depth (`nodeLands_canonAdmS_up`).

Node `0` (the block, every member class) has depth `0`, so no call from a listed node's
decoding to a MEMBER class lands (`nodeLands_canonAdmS_zero`), and `GenNodeFieldLandS` holds
only where no live outside node's true decoding has an `ih` into a member class
(`genNodeFieldLandS_no_up`).  At a genuinely nested block that fails: `Tree ::= node (List Tree)`,
the outside class `List Tree`'s `cons` decoding `node [] :: []` has the `ih` of its head, a
`Tree`.  The kit's own docstring (`NestRec.lean`, the `T ::= node (W T)` counterexample) names
the missing link: an admissible frame's parameter positions hold elements satisfying `G`.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory ConLeche.SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Expr Name NestCtx PosTree BlockShape ConstantVal ClassGen ClassRead)

universe w

variable {V : Type w} [SetTheory V]

section

variable {envC : Env} {mC : EnvModelS V envC} {ctx : NestCtx} {DB : LfpDatumS V} {nP : Nat}
  {ns : List PosTree} {ψ : Name → Nat} {xs : List V}

/-- **The true frame is admissible at the empty hypotheses** (at a live node). -/
theorem canonAdmS_true_empty (hDB : DB ∈ mC.lfpBlocks) {b : Nat}
    (hl : nlLiveS mC ctx DB nP ns ψ xs b) :
    canonAdmS mC ctx DB nP ns ψ xs b (fun _ _ _ _ => False) (nlFrS mC ctx nP ns ψ xs b) :=
  ⟨hl, hl, fun _ _ => rfl, fun _ _ hY hle _ _ _ _ hc hf =>
    lfpS_trans_self (mC.lfp_ok _ (nlDbS_mem hDB ns b)).1 hl hY hle hc hf⟩

/-- **A landing at the canonical frames goes to the node itself or deeper**: at a live node's
true decoding, a call landing at `b' ≠ b` has `b'` strictly deeper. -/
theorem nodeLands_canonAdmS_up (hDB : DB ∈ mC.lfpBlocks) {b m j : Nat} {t : V} {fs : List V}
    {b' m' : Nat} {t' y : V} (hl : nlLiveS mC ctx DB nP ns ψ xs b)
    (hf : (nlDbS mC DB ns b).HFits (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b)
      ((nlDbS mC DB ns b).carrier (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b)) t m j fs)
    (hL : NodeLands (ns.length + 1) (nlDbS mC DB ns) (nlψS envC ns ψ)
      (nlFrS mC ctx nP ns ψ xs) (nlDp ns) (canonAdmS mC ctx DB nP ns ψ xs) b m t j fs b' m' t' y)
    (hb' : b' ≠ b) : nlDp ns b < nlDp ns b' := by
  rcases hL _ _ (canonAdmS_true_empty hDB hl) _ (lfpTuple_mem _ _ _ _) hf with
    ⟨h, -⟩ | h | ⟨h, -⟩
  · exact absurd h hb'
  · exact h.elim
  · exact h

/-- **No call from a listed node lands at node `0`** (the block, depth `0`). -/
theorem nodeLands_canonAdmS_zero (hDB : DB ∈ mC.lfpBlocks) {b m j : Nat} {t : V} {fs : List V}
    {m' : Nat} {t' y : V} (hb : b ≠ 0) (hl : nlLiveS mC ctx DB nP ns ψ xs b)
    (hf : (nlDbS mC DB ns b).HFits (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b)
      ((nlDbS mC DB ns b).carrier (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b)) t m j fs) :
    ¬ NodeLands (ns.length + 1) (nlDbS mC DB ns) (nlψS envC ns ψ)
      (nlFrS mC ctx nP ns ψ xs) (nlDp ns) (canonAdmS mC ctx DB nP ns ψ xs) b m t j fs 0 m' t' y :=
  fun hL => by
    have h := nodeLands_canonAdmS_up hDB hl hf hL (Ne.symm hb)
    simp [nlDp] at h

end

/-- **`GenNodeFieldLandS` forbids every `ih` from a listed node into a member class**: at a
related pair `(c, b)` with `b ≠ 0` (an outside class at its node) and a true decoding there, no
`ih` of the decoding has a live member class as its callee. -/
theorem genNodeFieldLandS_no_up {envC : Env} {mC : EnvModelS V envC} {g : ClassGen}
    {rd : ClassRead} {K : Nat} {DB : LfpDatumS V} {Dc : Nat → LfpDatumS V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal} {ctx : NestCtx} {p : BlockShape} {formerTys : List Expr}
    {ns : List PosTree} {ψ : Name → Nat} {xs : List V} (hDB : DB ∈ mC.lfpBlocks)
    (hF : GenNodeFieldLandS mC g rd K DB Dc mc cvc ctx p formerTys ns ψ xs)
    {c b : Nat} (hc : c < K)
    (hR : nlRelS envC ctx p formerTys (genClsS mC.M ψ g rd DB Dc mc cvc)
      (fun c => g.cls.getD (genClsOf rd c) default) ns xs c b) (hb : b ≠ 0)
    (hl : nlLiveS mC ctx DB g.nP ns ψ xs b)
    {t : V} {j : Nat} {fs : List V}
    (ht : t ∈ˢ (nlDbS mC DB ns b).idx (nlψS envC ns ψ b) (nlFrS mC ctx g.nP ns ψ xs b)
      ((genClsS mC.M ψ g rd DB Dc mc cvc).m c))
    (hf : (nlDbS mC DB ns b).HFits (nlψS envC ns ψ b) (nlFrS mC ctx g.nP ns ψ xs b)
      ((nlDbS mC DB ns b).carrier (nlψS envC ns ψ b) (nlFrS mC ctx g.nP ns ψ xs b)) t
      ((genClsS mC.M ψ g rd DB Dc mc cvc).m c) j fs)
    {q : GenIhS V} (hq : q ∈ genIhdS mC.M ψ g rd xs c j fs) {bs : List V}
    (hbs : FitsS q.tele bs)
    (hqm : (g.cls.getD (genClsOf rd q.t) default).member.isSome = true)
    (hql : (genClsS mC.M ψ g rd DB Dc mc cvc).Live xs q.t) : False :=
  nodeLands_canonAdmS_zero hDB hb hl hf
    (hF c b hc hR t j fs ht hf q hq bs hbs 0 ⟨hql, Or.inl ⟨hqm, rfl⟩⟩)

end ConLeche.Model
