module

public import ConLeche.Model.Inductives.GenNodeLandRoot
public import ConLeche.Model.Inductives.TargetNodeOwn
import ConLeche.Model.Inductives.NodeTrueVal
import ConLeche.Model.Inductives.TargetNodeRb

public section

/-!
# The walk's fields land at a derived node (task NOTERM, Gen bulk X5)

`GenNodeLandDer` (`GenNodeLandRoot.lean`): a call of a decoding at a derived node `b > 0` lands
at a node related to the callee class, at the admissible frames `nodeAdm` of the owner map of
the node list's parent pointers (`nlOwn`, `TargetNodeOwn.lean`).  This module proves it from a
READING of the derived node's walked field at the call (`GenWalkDer`), per admissible
valuation `σ` of the node's frame stack and hole tuple `Y` of its group the decoding's fields fit
at (`DerVisit`), in one of three shapes — the three landings:

* **own group** (`b' = b`): the field's leaf is a group hole of the node; the applied field lies
  in `Y` at the callee's component and index tuple (`NodeLands`' first disjunct);
* **an enclosing owner**: the leaf is a hole `l` of the node's frame stack (a member hole or an
  enclosing frame's group hole) whose designated owner `own b l` is the callee's node, owning the
  hole at the call's index list (`HoleOwn`, the true values); the applied field lies in the
  hole's value at `σ`, so the visit's hypotheses hold of it (`AdmVal.hole`, the second disjunct);
* **a kid**: the leaf is a container instance whose node is a kid `b'` of `b` (its parent pointer
  `b`); at the kid's valuation (`kidVal`: `σ` below the node's derivation stack, the group's hole
  values at `Y` on the node's group holes, the kid's true valuation above) the kid's key is
  placed and fits its block with the true index sets, and the applied field lies in the kid's
  carrier there; that valuation is admissible at the kid with `Y` added to the hypotheses
  (`admValS_kid`: the kid's owners on the parent's holes are the parent's, `nlOwnS_kid_anc`; on
  the parent's group holes the parent, `nlOwnS_kid_grp`, read through the group's hole facts
  `NodeGrpHoles`), the third disjunct.

`genNodeLandDerS_of` assembles the landing; the class tie (`nlRelS_tie`) reads the callee's
tuple and the nodes' liveness.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche.SetTheory (InTupleSpace TupleLe)
open ConLeche.SetTheory.Tower (TeleS FitsS ptAt mkTower ptAt_mkTower_mem)
open ConLeche (Env Expr Name Level ConstantVal NestCtx NestHole PosTree BlockShape TargetMajor
  ClassGen ClassRead ρ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## The vocabulary -/

section Defs

variable {envC : Env} (mC : EnvModel V envC) (ctx : NestCtx) (DB : LfpDatum V) (nP : Nat)
  (ns : List PosTree) (ψ : Name → Nat) (xs : List V)

/-- **A kid's valuation** at a valuation `σ` of its parent `b` and a hole tuple `Y` of the
parent's group: `σ` below the parent's derivation stack, the parent's group hole values at `Y`
(at the parent's key read at `σ`) on the parent's group holes, the kid's true valuation above. -/
@[expose] noncomputable def kidVal (b b'' : Nat) (σ Y : Nat → V) : Nat → V :=
  fun l => if l < ctx.hiAt (ns.getD (b - 1) default).anc.length then σ l
    else if l < ctx.hiAt (ns.getD (b'' - 1) default).occ.length then
      (nlDb mC DB ns b).holeVal (nlψ envC ns ψ b) (nlKey mC ns ψ b σ) Y
        ((nlDb mC DB ns b).names.idxOf
          ((ns.getD (b'' - 1) default).occ.reverse.getD (l - ctx.hiAt 0) default).key.cname)
    else nlVal mC ctx ns ψ xs b'' l

/-- **A visit of a derived node's decoding** `(t, m, j, fs)`: at every admissible valuation `σ`
of the node's frame stack (at any hypotheses `G`) whose key fits the node's block with the true
index sets, and every hole tuple `Y` of the node's block the decoding's fields fit at, `P σ Y`. -/
@[expose] def DerVisit (own : Nat → Nat → Nat × Nat) (b : Nat) (t : V) (m j : Nat)
    (fs : List V) (P : (Nat → V) → (Nat → V) → Prop) : Prop :=
  ∀ (G : V) (σ : Nat → V), AdmVal mC ctx DB nP ns ψ xs own b G σ →
    FitsS ((nlDb mC DB ns b).params (nlψ envC ns ψ b)) (nlKey mC ns ψ b σ) →
    (∀ c, c < (nlDb mC DB ns b).N →
      (nlDb mC DB ns b).idx (nlψ envC ns ψ b) (nlKey mC ns ψ b σ) c
        = (nlDb mC DB ns b).idx (nlψ envC ns ψ b) (nlFr mC ctx nP ns ψ xs b) c) →
    ∀ Y, InTupleSpace ((nlDb mC DB ns b).w (nlψ envC ns ψ b)) (nlDb mC DB ns b).N
      ((nlDb mC DB ns b).idx (nlψ envC ns ψ b) (nlFr mC ctx nP ns ψ xs b)) Y →
    (nlDb mC DB ns b).HFits (nlψ envC ns ψ b) (nlKey mC ns ψ b σ) Y t m j fs → P σ Y

/-- **A derived node's group holes, as its kids see them** (N2 and the true values at the
group's holes): at a live node `b`, an admissible valuation `σ` of it and a hole tuple `Y`, at
each group hole `l` of a kid `b''` (the kid's stack above `b`'s derivation stack) with its
member `mm`, the member is a component of `b`'s block; at every index list of the hole's arity
a fit at the key read at `σ` is one at the true frame; at a fit the kid's true value is `b`'s
true carrier at the tuple; off a fit the group's hole value at `Y` is the kid's true value. -/
@[expose] def NodeGrpHoles (own : Nat → Nat → Nat × Nat) (b : Nat) : Prop :=
  nlLive mC ctx DB nP ns ψ xs b → ∀ b'', 0 < b'' → b'' ≤ ns.length →
    ns.getD (b'' - 1) default ∈ (ns.getD (b - 1) default).kids →
  ∀ (G : V) (σ : Nat → V), AdmVal mC ctx DB nP ns ψ xs own b G σ →
    FitsS ((nlDb mC DB ns b).params (nlψ envC ns ψ b)) (nlKey mC ns ψ b σ) →
    (∀ c, c < (nlDb mC DB ns b).N →
      (nlDb mC DB ns b).idx (nlψ envC ns ψ b) (nlKey mC ns ψ b σ) c
        = (nlDb mC DB ns b).idx (nlψ envC ns ψ b) (nlFr mC ctx nP ns ψ xs b) c) →
  ∀ Y, InTupleSpace ((nlDb mC DB ns b).w (nlψ envC ns ψ b)) (nlDb mC DB ns b).N
      ((nlDb mC DB ns b).idx (nlψ envC ns ψ b) (nlFr mC ctx nP ns ψ xs b)) Y →
  ∀ l, ctx.hiAt (ns.getD (b - 1) default).anc.length ≤ l →
    l < ctx.hiAt (ns.getD (b'' - 1) default).occ.length →
    (nlDb mC DB ns b).names.idxOf
        ((ns.getD (b'' - 1) default).occ.reverse.getD (l - ctx.hiAt 0) default).key.cname
      < (nlDb mC DB ns b).N ∧
    ∀ is : List V, is.length = nlArity ctx ns b'' l →
      (FitsS ((nlDb mC DB ns b).ids ((nlDb mC DB ns b).names.idxOf
          ((ns.getD (b'' - 1) default).occ.reverse.getD (l - ctx.hiAt 0) default).key.cname)
          (nlψ envC ns ψ b) (nlKey mC ns ψ b σ)) is ↔
        FitsS ((nlDb mC DB ns b).ids ((nlDb mC DB ns b).names.idxOf
          ((ns.getD (b'' - 1) default).occ.reverse.getD (l - ctx.hiAt 0) default).key.cname)
          (nlψ envC ns ψ b) (nlFr mC ctx nP ns ψ xs b)) is) ∧
      (FitsS ((nlDb mC DB ns b).ids ((nlDb mC DB ns b).names.idxOf
          ((ns.getD (b'' - 1) default).occ.reverse.getD (l - ctx.hiAt 0) default).key.cname)
          (nlψ envC ns ψ b) (nlFr mC ctx nP ns ψ xs b)) is →
        appList (nlVal mC ctx ns ψ xs b'' l) is =
          SetTheory.app ((nlDb mC DB ns b).carrier (nlψ envC ns ψ b)
            (nlFr mC ctx nP ns ψ xs b) ((nlDb mC DB ns b).names.idxOf
              ((ns.getD (b'' - 1) default).occ.reverse.getD (l - ctx.hiAt 0) default).key.cname))
            (ptAt ((nlDb mC DB ns b).u ((nlDb mC DB ns b).names.idxOf
              ((ns.getD (b'' - 1) default).occ.reverse.getD (l - ctx.hiAt 0) default).key.cname)
              (nlψ envC ns ψ b)) (mkTower is))) ∧
      (¬ FitsS ((nlDb mC DB ns b).ids ((nlDb mC DB ns b).names.idxOf
          ((ns.getD (b'' - 1) default).occ.reverse.getD (l - ctx.hiAt 0) default).key.cname)
          (nlψ envC ns ψ b) (nlFr mC ctx nP ns ψ xs b)) is →
        appList ((nlDb mC DB ns b).holeVal (nlψ envC ns ψ b) (nlKey mC ns ψ b σ) Y
          ((nlDb mC DB ns b).names.idxOf
            ((ns.getD (b'' - 1) default).occ.reverse.getD (l - ctx.hiAt 0) default).key.cname))
          is = appList (nlVal mC ctx ns ψ xs b'' l) is)

end Defs

/-- **The derived node's walked fields, read at the calls** (see the module docstring): at a
derived node `b` related to an outside class `c`, a decoding at the true carrier and a generated
`ih` of it at a fit `bs` of its telescope, whose index tuple is in the callee class's index
set, the callee class is one of the run's, related to a node `b'` at which the walked field's
leaf lands — the node's own group, the designated owner of a hole of the node's frame stack, or
a kid of the node. -/
@[expose] def GenWalkDer {envC : Env} (mC : EnvModel V envC) (g : ClassGen)
    (rd : ClassRead) (K : Nat) (DB : LfpDatum V) (Dc : Nat → LfpDatum V) (mc : Nat → Nat)
    (cvc : Nat → ConstantVal) (ctx : NestCtx) (p : BlockShape) (formerTys : List Expr)
    (ns : List PosTree) (own : Nat → Nat → Nat × Nat) (par : Nat → Nat) (ψ : Name → Nat)
    (xs : List V) : Prop :=
  ∀ c b, c < K → 0 < b → nlRel envC ctx p formerTys (genCls mC.M ψ g rd DB Dc mc cvc)
      (fun c => g.cls.getD (genClsOf rd c) default) ns xs c b → ∀ t j fs,
    t ∈ˢ (nlDb mC DB ns b).idx (nlψ envC ns ψ b) (nlFr mC ctx g.nP ns ψ xs b)
      ((genCls mC.M ψ g rd DB Dc mc cvc).m c) →
    (nlDb mC DB ns b).HFits (nlψ envC ns ψ b) (nlFr mC ctx g.nP ns ψ xs b)
      ((nlDb mC DB ns b).carrier (nlψ envC ns ψ b) (nlFr mC ctx g.nP ns ψ xs b)) t
      ((genCls mC.M ψ g rd DB Dc mc cvc).m c) j fs →
    ∀ q ∈ genIhd mC.M ψ g rd xs c j fs, q.t < K →
      (∃ bs, FitsS q.tele bs ∧
        (genCls mC.M ψ g rd DB Dc mc cvc).tupOf q.t (q.is bs) ∈ˢ
          (genCls mC.M ψ g rd DB Dc mc cvc).Is xs q.t) →
      (genCls mC.M ψ g rd DB Dc mc cvc).Live xs q.t →
      ∃ b', q.t < K ∧ nlRel envC ctx p formerTys (genCls mC.M ψ g rd DB Dc mc cvc)
          (fun c => g.cls.getD (genClsOf rd c) default) ns xs q.t b' ∧
        ∀ bs, FitsS q.tele bs →
          (genCls mC.M ψ g rd DB Dc mc cvc).tupOf q.t (q.is bs) ∈ˢ
            (genCls mC.M ψ g rd DB Dc mc cvc).Is xs q.t →
          ((b' = b ∧ DerVisit mC ctx DB g.nP ns ψ xs own b t
              ((genCls mC.M ψ g rd DB Dc mc cvc).m c) j fs fun _ Y =>
                q.x bs ∈ˢ SetTheory.app (Y ((genCls mC.M ψ g rd DB Dc mc cvc).m q.t))
                  ((genCls mC.M ψ g rd DB Dc mc cvc).tupOf q.t (q.is bs))) ∨
          (∃ l, nlHole ctx ns b l ∧ (q.is bs).length = nlArity ctx ns b l ∧
            HoleOwn mC ctx DB g.nP ns ψ xs own b l b' ((genCls mC.M ψ g rd DB Dc mc cvc).m q.t)
              (q.is bs) ∧
            DerVisit mC ctx DB g.nP ns ψ xs own b t
              ((genCls mC.M ψ g rd DB Dc mc cvc).m c) j fs fun σ _ =>
                q.x bs ∈ˢ appList (σ l) (q.is bs)) ∨
          (0 < b' ∧ b' ≤ ns.length ∧ par b' = b ∧ b < b' ∧
            ns.getD (b' - 1) default ∈ (ns.getD (b - 1) default).kids ∧
            DerVisit mC ctx DB g.nP ns ψ xs own b t
              ((genCls mC.M ψ g rd DB Dc mc cvc).m c) j fs fun σ Y =>
                NodeKeyPlaced mC.M ψ (ns.getD (b' - 1) default)
                  (kidVal mC ctx DB ns ψ xs b b' σ Y) ∧
                FitsS ((nlDb mC DB ns b').params (nlψ envC ns ψ b'))
                  (nlKey mC ns ψ b' (kidVal mC ctx DB ns ψ xs b b' σ Y)) ∧
                (∀ c', c' < (nlDb mC DB ns b').N →
                  (nlDb mC DB ns b').idx (nlψ envC ns ψ b')
                      (nlKey mC ns ψ b' (kidVal mC ctx DB ns ψ xs b b' σ Y)) c'
                    = (nlDb mC DB ns b').idx (nlψ envC ns ψ b') (nlFr mC ctx g.nP ns ψ xs b')
                      c') ∧
                q.x bs ∈ˢ SetTheory.app ((lfpSClause (nlDb mC DB ns b') (nlψ envC ns ψ b')
                    ((nlDb mC DB ns b').idx (nlψ envC ns ψ b')
                      (nlFr mC ctx g.nP ns ψ xs b'))).carrier
                    (frOf (nlDb mC DB ns b').nP (nlKey mC ns ψ b' (kidVal mC ctx DB ns ψ xs b b' σ Y)))
                    ((genCls mC.M ψ g rd DB Dc mc cvc).m q.t))
                  ((genCls mC.M ψ g rd DB Dc mc cvc).tupOf q.t (q.is bs))))

/-! ## The kid's valuation is admissible -/

section Kid

variable {envC : Env} {mC : EnvModel V envC} {ctx : NestCtx} {DB : LfpDatum V} {nP : Nat}
  {ns : List PosTree} {ψ : Name → Nat} {xs : List V} {par : Nat → Nat}

theorem hiAt_le_hiAt {ctx : NestCtx} {a b : Nat} (h : a ≤ b) : ctx.hiAt a ≤ ctx.hiAt b := by
  simp only [NestCtx.hiAt]; omega

/-- **A kid's valuation is admissible at the kid**, the parent's tuple `Y` added to the
hypotheses (see the module docstring). -/
theorem admValS_kid (hPP : ParentPtrs ns par) (hanc : ∀ t ∈ ns, t.anc = t.occ ∨ t.anc = [])
    {b b'' : Nat} (h0 : 0 < b) (hb : b ≤ ns.length) (h0'' : 0 < b'') (hb'' : b'' ≤ ns.length)
    (hk : ns.getD (b'' - 1) default ∈ (ns.getD (b - 1) default).kids) (hp : par b'' = b)
    (hlt : b < b'')
    (hokid : (ns.getD (b'' - 1) default).occ =
      (ConLeche.grpNews (ns.getD (b - 1) default).key.lvls (ns.getD (b - 1) default).key.ds
        (ctx.hiAt (ns.getD (b - 1) default).anc.length) (ns.getD (b - 1) default).grp).reverse
        ++ (ns.getD (b - 1) default).anc)
    (hlive : nlLive mC ctx DB nP ns ψ xs b)
    (hH : NodeGrpHoles mC ctx DB nP ns ψ xs (nlOwn mC DB ctx ns par) b)
    {G : V} {σ : Nat → V}
    (hσ : AdmVal mC ctx DB nP ns ψ xs (nlOwn mC DB ctx ns par) b G σ)
    (hfit : FitsS ((nlDb mC DB ns b).params (nlψ envC ns ψ b)) (nlKey mC ns ψ b σ))
    (hidx : ∀ c, c < (nlDb mC DB ns b).N →
      (nlDb mC DB ns b).idx (nlψ envC ns ψ b) (nlKey mC ns ψ b σ) c
        = (nlDb mC DB ns b).idx (nlψ envC ns ψ b) (nlFr mC ctx nP ns ψ xs b) c)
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
  have hdp : nlDp ns b < nlDp ns b'' := nlDp_par_lt h0 hb h0'' hb'' hk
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
      obtain ⟨hown, hno⟩ := hσ.hole l hlb is (by rw [← hA]; exact hlen) y hy'
      refine ⟨fun o c ho => mem_addOwn_nenc.mpr (Or.inl (hown o c ?_)), fun hn => ?_⟩
      · obtain ⟨h1', h2', -, h4', h5', h6', h7'⟩ := ho
        refine ⟨by rw [← hO]; exact h1', h2', ?_, h4', h5', h6', by rw [← hV]; exact h7'⟩
        have := nlOwnS_dp (mC := mC) (DB := DB) hPP hanc h0 hb hlb
        rw [← hO, h1'] at this
        exact this
      · rw [hV]
        refine hno fun ⟨o, c, ho⟩ => hn ⟨o, c, ?_⟩
        obtain ⟨h1', h2', h3', h4', h5', h6', h7'⟩ := ho
        exact ⟨by rw [hO]; exact h1', h2', Nat.lt_trans h3' hdp, h4', h5', h6',
          by rw [hV]; exact h7'⟩
    · -- a group hole of the parent: its owner the parent
      have hl2 := hl.2
      have hy' : y ∈ˢ appList ((nlDb mC DB ns b).holeVal (nlψ envC ns ψ b)
          (nlKey mC ns ψ b σ) Y ((nlDb mC DB ns b).names.idxOf
            ((ns.getD (b'' - 1) default).occ.reverse.getD (l - ctx.hiAt 0) default).key.cname))
          is := by
        have := hy; unfold kidVal at this; rwa [ite_eq_right h1, ite_eq_left hl2] at this
      obtain ⟨hmm, hfacts⟩ := hH hlive b'' h0'' hb'' hk G σ hσ hfit hidx Y hY l (by omega) hl2
      obtain ⟨hiff, htv, hnofit⟩ := hfacts is hlen
      have hOw : nlOwn mC DB ctx ns par b'' l = (b, (nlDb mC DB ns b).names.idxOf
          ((ns.getD (b'' - 1) default).occ.reverse.getD (l - ctx.hiAt 0) default).key.cname) := by
        obtain ⟨i, rfl⟩ : ∃ i, l = ctx.hiAt 0 + i := ⟨l - ctx.hiAt 0, by omega⟩
        rw [Nat.add_sub_cancel_left]
        exact nlOwnS_kid_grp hp hlt (by simp only [NestCtx.hiAt] at h1; omega)
      refine ⟨fun o c ho => mem_addOwn_nenc.mpr (Or.inr ?_), fun hn => ?_⟩
      · obtain ⟨h1', -, -, -, h5', h6', -⟩ := ho
        rw [hOw] at h1'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1'
        refine ⟨rfl, h5', ptAt_mkTower_mem h6', ?_⟩
        rw [LfpDatum.holeVal_app (hiff.mpr h6')] at hy'
        exact hy'
      · by_cases hf : FitsS ((nlDb mC DB ns b).ids ((nlDb mC DB ns b).names.idxOf
            ((ns.getD (b'' - 1) default).occ.reverse.getD (l - ctx.hiAt 0) default).key.cname)
            (nlψ envC ns ψ b) (nlFr mC ctx nP ns ψ xs b)) is
        · exact absurd ⟨b, _, hOw, Nat.lt_succ_of_le hb, hdp, hlive, hmm, hf, htv hf⟩ hn
        · rw [← hnofit hf]; exact hy'

end Kid

/-! ## The landing -/

/-- **THE DERIVED-NODE ARM** (`GenNodeLandDer`, see the module docstring): from the reading of
the derived nodes' walked fields at the calls (`GenWalkDer`), at the owner map of the node
list's parent pointers, the nodes' group holes as their kids see them (`NodeGrpHoles`), the
kids' stacks (`hokid`, `PosNodeOk`'s kid clause) and the class tie's premises. -/
theorem genNodeLandDerS_of {envC : Env} {mC : EnvModel V envC} {g : ClassGen}
    {rd : ClassRead} {K : Nat} {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal} {ctx : NestCtx} {p : BlockShape} {formerTys : List Expr}
    {ns : List PosTree} {par : Nat → Nat} {ψ : Name → Nat} {xs : List V} {ex : List Name}
    (hcov : LfpCover mC ex) (hF : NodeListFacts mC ctx ns)
    (hcls : ∀ c, c < K → (g.cls.getD (genClsOf rd c) default).member = none →
      TgtOutCls mC (g.cls.getD (genClsOf rd c) default) (Dc c) (mc c) (cvc c))
    (hsel : ∀ c, c < K → (g.cls.getD (genClsOf rd c) default).member = none →
      Dc c = lfpSel mC DB (g.cls.getD (genClsOf rd c) default).ind)
    (hfrT : NodeFrameTie envC mC ctx p formerTys (genCls mC.M ψ g rd DB Dc mc cvc)
      (fun c => g.cls.getD (genClsOf rd c) default) ns ψ xs K)
    (hPP : ParentPtrs ns par) (hanc : ∀ t ∈ ns, t.anc = t.occ ∨ t.anc = [])
    (hokid : ∀ t ∈ ns, ∀ k ∈ t.kids,
      k.occ = (ConLeche.grpNews t.key.lvls t.key.ds (ctx.hiAt t.anc.length) t.grp).reverse
        ++ t.anc)
    (hH : ∀ b, 0 < b → b ≤ ns.length →
      NodeGrpHoles mC ctx DB g.nP ns ψ xs (nlOwn mC DB ctx ns par) b)
    (hW : GenWalkDer mC g rd K DB Dc mc cvc ctx p formerTys ns (nlOwn mC DB ctx ns par) par ψ
      xs) :
    GenNodeLandDer mC g rd K DB Dc mc cvc ctx p formerTys ns (nlOwn mC DB ctx ns par) ψ xs := by
  intro c b hc hb0 hR t j fs ht hf q hq hqt hex hlq
  have hbl : b ≤ ns.length := by
    obtain ⟨-, ⟨-, h⟩ | ⟨-, h, -⟩⟩ := hR
    · omega
    · exact h
  obtain ⟨b', hqt, hR', hcase⟩ := hW c b hc hb0 hR t j fs ht hf q hq hqt hex hlq
  refine ⟨b', hR', fun bs hbs hIs G ρ hA Y hY hfY => ?_⟩
  obtain ⟨σ, hσ, rfl, hfit, hidx⟩ := hA.2.2 (Nat.pos_iff_ne_zero.mp hb0)
  have htie := nlRelS_tie (memTgt := fun c =>
    ((g.cls.getD (genClsOf rd c) default).member).getD 0) (G := fun _ _ => True) hcov hF hcls hsel
    hfrT hqt hR'
  have hD' : (genCls mC.M ψ g rd DB Dc mc cvc).D q.t = nlDb mC DB ns b' := htie.1
  have hψ' : (genCls mC.M ψ g rd DB Dc mc cvc).ψ q.t = nlψ envC ns ψ b' := htie.2.1
  have hfr' : (genCls mC.M ψ g rd DB Dc mc cvc).ps q.t xs = nlFr mC ctx g.nP ns ψ xs b' :=
    htie.2.2
  rcases hcase bs hbs hIs with ⟨rfl, hV⟩ | ⟨l, hl, hlen, hown, hV⟩ | ⟨h0', hb', hp, hlt, hk, hV⟩
  · exact Or.inl ⟨rfl, hV G σ hσ hfit hidx Y hY hfY⟩
  · refine Or.inr (Or.inl ?_)
    have hG := (hσ.hole l hl (q.is bs) hlen (q.x bs) (hV G σ hσ hfit hidx Y hY hfY)).1 _ _ hown
    show nenc b' _ (ptAt ((genCls mC.M ψ g rd DB Dc mc cvc).u q.t) _) _ ∈ˢ G
    rw [TgtCls.u, hD', hψ']
    exact hG
  · obtain ⟨hty, hfitK, hidxK, hmemK⟩ := hV G σ hσ hfit hidx Y hY hfY
    have hlive' : nlLive mC ctx DB g.nP ns ψ xs b' := by
      have h := hlq.2
      unfold nlLive
      rw [← hD', ← hψ', ← hfr']
      exact h
    have hu := getD_mem_of_lt hb0 hbl
    refine Or.inr (Or.inr ⟨nlDp_par_lt hb0 hbl h0' hb' hk, Nat.lt_succ_of_le hb', _,
      ⟨hlive', fun h => absurd h (Nat.pos_iff_ne_zero.mp h0'), fun _ => ⟨_,
        admValS_kid hPP hanc hb0 hbl h0' hb' hk hp hlt (hokid _ hu _ hk) hA.1 (hH b hb0 hbl)
          hσ hfit hidx hY hty, rfl, hfitK, hidxK⟩⟩, hmemK⟩)

end ConLeche.Model
