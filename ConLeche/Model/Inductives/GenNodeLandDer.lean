module

public import ConLeche.Model.Inductives.GenNodeLandRoot
public import ConLeche.Model.Inductives.TargetNodeOwn
import ConLeche.Model.Inductives.NodeTrueValS
import ConLeche.Model.Inductives.TargetNodeRb

public section

/-!
# The walk's fields land at a derived node (task NOTERM, Gen bulk X5)

`GenNodeLandDerS` (`GenNodeLandRoot.lean`): a call of a decoding at a derived node `b > 0` lands
at a node related to the callee class, at the admissible frames `nodeAdmS` of the owner map of
the node list's parent pointers (`nlOwnS`, `TargetNodeOwn.lean`).  This module proves it from a
READING of the derived node's walked field at the call (`GenWalkDerS`), per admissible
valuation `σ` of the node's frame stack and hole tuple `Y` of its group the decoding's fields fit
at (`DerVisitS`), in one of three shapes — the three landings:

* **own group** (`b' = b`): the field's leaf is a group hole of the node; the applied field lies
  in `Y` at the callee's component and index tuple (`NodeLands`' first disjunct);
* **an enclosing owner**: the leaf is a hole `l` of the node's frame stack (a member hole or an
  enclosing frame's group hole) whose designated owner `own b l` is the callee's node, owning the
  hole at the call's index list (`HoleOwnS`, the true values); the applied field lies in the
  hole's value at `σ`, so the visit's hypotheses hold of it (`AdmValS.hole`, the second disjunct);
* **a kid**: the leaf is a container instance whose node is a kid `b'` of `b` (its parent pointer
  `b`); at the kid's valuation (`kidValS`: `σ` below the node's derivation stack, the group's hole
  values at `Y` on the node's group holes, the kid's true valuation above) the kid's key is
  placed and fits its block with the true index sets, and the applied field lies in the kid's
  carrier there; that valuation is admissible at the kid with `Y` added to the hypotheses
  (`admValS_kid`: the kid's owners on the parent's holes are the parent's, `nlOwnS_kid_anc`; on
  the parent's group holes the parent, `nlOwnS_kid_grp`, read through the group's hole facts
  `NodeGrpHolesS`), the third disjunct.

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

variable {envC : Env} (mC : EnvModelS V envC) (ctx : NestCtx) (DB : LfpDatumS V) (nP : Nat)
  (ns : List PosTree) (ψ : Name → Nat) (xs : List V)

/-- **A kid's valuation** at a valuation `σ` of its parent `b` and a hole tuple `Y` of the
parent's group: `σ` below the parent's derivation stack, the parent's group hole values at `Y`
(at the parent's key read at `σ`) on the parent's group holes, the kid's true valuation above. -/
@[expose] noncomputable def kidValS (b b'' : Nat) (σ Y : Nat → V) : Nat → V :=
  fun l => if l < ctx.hiAt (ns.getD (b - 1) default).anc.length then σ l
    else if l < ctx.hiAt (ns.getD (b'' - 1) default).occ.length then
      (nlDbS mC DB ns b).holeVal (nlψS envC ns ψ b) (nlKeyS mC ns ψ b σ) Y
        ((nlDbS mC DB ns b).names.idxOf
          ((ns.getD (b'' - 1) default).occ.reverse.getD (l - ctx.hiAt 0) default).key.cname)
    else nlValS mC ctx ns ψ xs b'' l

/-- **A visit of a derived node's decoding** `(t, m, j, fs)`: at every admissible valuation `σ`
of the node's frame stack (at any hypotheses `G`) whose key fits the node's block with the true
index sets, and every hole tuple `Y` of the node's block the decoding's fields fit at, `P σ Y`. -/
@[expose] def DerVisitS (own : Nat → Nat → Nat × Nat) (b : Nat) (t : V) (m j : Nat)
    (fs : List V) (P : (Nat → V) → (Nat → V) → Prop) : Prop :=
  ∀ (G : Nat → Nat → V → V → Prop) (σ : Nat → V), AdmValS mC ctx DB nP ns ψ xs own b G σ →
    FitsS ((nlDbS mC DB ns b).params (nlψS envC ns ψ b)) (nlKeyS mC ns ψ b σ) →
    (∀ c, c < (nlDbS mC DB ns b).N →
      (nlDbS mC DB ns b).idx (nlψS envC ns ψ b) (nlKeyS mC ns ψ b σ) c
        = (nlDbS mC DB ns b).idx (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b) c) →
    ∀ Y, InTupleSpace ((nlDbS mC DB ns b).w (nlψS envC ns ψ b)) (nlDbS mC DB ns b).N
      ((nlDbS mC DB ns b).idx (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b)) Y →
    (nlDbS mC DB ns b).HFits (nlψS envC ns ψ b) (nlKeyS mC ns ψ b σ) Y t m j fs → P σ Y

/-- **A derived node's group holes, as its kids see them** (N2 and the true values at the
group's holes): at a live node `b`, an admissible valuation `σ` of it and a hole tuple `Y`, at
each group hole `l` of a kid `b''` (the kid's stack above `b`'s derivation stack) with its
member `mm`, the member is a component of `b`'s block; at every index list of the hole's arity
a fit at the key read at `σ` is one at the true frame; at a fit the kid's true value is `b`'s
true carrier at the tuple; off a fit the group's hole value at `Y` is the kid's true value. -/
@[expose] def NodeGrpHolesS (own : Nat → Nat → Nat × Nat) (b : Nat) : Prop :=
  nlLiveS mC ctx DB nP ns ψ xs b → ∀ b'', 0 < b'' → b'' ≤ ns.length →
    ns.getD (b'' - 1) default ∈ (ns.getD (b - 1) default).kids →
  ∀ (G : Nat → Nat → V → V → Prop) (σ : Nat → V), AdmValS mC ctx DB nP ns ψ xs own b G σ →
    FitsS ((nlDbS mC DB ns b).params (nlψS envC ns ψ b)) (nlKeyS mC ns ψ b σ) →
    (∀ c, c < (nlDbS mC DB ns b).N →
      (nlDbS mC DB ns b).idx (nlψS envC ns ψ b) (nlKeyS mC ns ψ b σ) c
        = (nlDbS mC DB ns b).idx (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b) c) →
  ∀ Y, InTupleSpace ((nlDbS mC DB ns b).w (nlψS envC ns ψ b)) (nlDbS mC DB ns b).N
      ((nlDbS mC DB ns b).idx (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b)) Y →
  ∀ l, ctx.hiAt (ns.getD (b - 1) default).anc.length ≤ l →
    l < ctx.hiAt (ns.getD (b'' - 1) default).occ.length →
    (nlDbS mC DB ns b).names.idxOf
        ((ns.getD (b'' - 1) default).occ.reverse.getD (l - ctx.hiAt 0) default).key.cname
      < (nlDbS mC DB ns b).N ∧
    ∀ is : List V, is.length = nlArity ctx ns b'' l →
      (FitsS ((nlDbS mC DB ns b).ids ((nlDbS mC DB ns b).names.idxOf
          ((ns.getD (b'' - 1) default).occ.reverse.getD (l - ctx.hiAt 0) default).key.cname)
          (nlψS envC ns ψ b) (nlKeyS mC ns ψ b σ)) is ↔
        FitsS ((nlDbS mC DB ns b).ids ((nlDbS mC DB ns b).names.idxOf
          ((ns.getD (b'' - 1) default).occ.reverse.getD (l - ctx.hiAt 0) default).key.cname)
          (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b)) is) ∧
      (FitsS ((nlDbS mC DB ns b).ids ((nlDbS mC DB ns b).names.idxOf
          ((ns.getD (b'' - 1) default).occ.reverse.getD (l - ctx.hiAt 0) default).key.cname)
          (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b)) is →
        appList (nlValS mC ctx ns ψ xs b'' l) is =
          SetTheory.app ((nlDbS mC DB ns b).carrier (nlψS envC ns ψ b)
            (nlFrS mC ctx nP ns ψ xs b) ((nlDbS mC DB ns b).names.idxOf
              ((ns.getD (b'' - 1) default).occ.reverse.getD (l - ctx.hiAt 0) default).key.cname))
            (ptAt ((nlDbS mC DB ns b).u ((nlDbS mC DB ns b).names.idxOf
              ((ns.getD (b'' - 1) default).occ.reverse.getD (l - ctx.hiAt 0) default).key.cname)
              (nlψS envC ns ψ b)) (mkTower is))) ∧
      (¬ FitsS ((nlDbS mC DB ns b).ids ((nlDbS mC DB ns b).names.idxOf
          ((ns.getD (b'' - 1) default).occ.reverse.getD (l - ctx.hiAt 0) default).key.cname)
          (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b)) is →
        appList ((nlDbS mC DB ns b).holeVal (nlψS envC ns ψ b) (nlKeyS mC ns ψ b σ) Y
          ((nlDbS mC DB ns b).names.idxOf
            ((ns.getD (b'' - 1) default).occ.reverse.getD (l - ctx.hiAt 0) default).key.cname))
          is = appList (nlValS mC ctx ns ψ xs b'' l) is)

end Defs

/-- **The derived node's walked fields, read at the calls** (see the module docstring): at a
derived node `b` related to an outside class `c`, a decoding at the true carrier and a generated
`ih` of it at a fit `bs` of its telescope, whose index tuple is in the callee class's index
set, the callee class is one of the run's, related to a node `b'` at which the walked field's
leaf lands — the node's own group, the designated owner of a hole of the node's frame stack, or
a kid of the node. -/
@[expose] def GenWalkDerS {envC : Env} (mC : EnvModelS V envC) (g : ClassGen)
    (rd : ClassRead) (K : Nat) (DB : LfpDatumS V) (Dc : Nat → LfpDatumS V) (mc : Nat → Nat)
    (cvc : Nat → ConstantVal) (ctx : NestCtx) (p : BlockShape) (formerTys : List Expr)
    (ns : List PosTree) (own : Nat → Nat → Nat × Nat) (par : Nat → Nat) (ψ : Name → Nat)
    (xs : List V) : Prop :=
  ∀ c b, c < K → 0 < b → nlRelS envC ctx p formerTys (genClsS mC.M ψ g rd DB Dc mc cvc)
      (fun c => g.cls.getD (genClsOf rd c) default) ns xs c b → ∀ t j fs,
    t ∈ˢ (nlDbS mC DB ns b).idx (nlψS envC ns ψ b) (nlFrS mC ctx g.nP ns ψ xs b)
      ((genClsS mC.M ψ g rd DB Dc mc cvc).m c) →
    (nlDbS mC DB ns b).HFits (nlψS envC ns ψ b) (nlFrS mC ctx g.nP ns ψ xs b)
      ((nlDbS mC DB ns b).carrier (nlψS envC ns ψ b) (nlFrS mC ctx g.nP ns ψ xs b)) t
      ((genClsS mC.M ψ g rd DB Dc mc cvc).m c) j fs →
    ∀ q ∈ genIhdS mC.M ψ g rd xs c j fs, ∀ bs, FitsS q.tele bs →
      (genClsS mC.M ψ g rd DB Dc mc cvc).Live xs q.t →
      (genClsS mC.M ψ g rd DB Dc mc cvc).tupOf q.t (q.is bs) ∈ˢ
        (genClsS mC.M ψ g rd DB Dc mc cvc).Is xs q.t →
      ∃ b', q.t < K ∧ nlRelS envC ctx p formerTys (genClsS mC.M ψ g rd DB Dc mc cvc)
          (fun c => g.cls.getD (genClsOf rd c) default) ns xs q.t b' ∧
        ((b' = b ∧ DerVisitS mC ctx DB g.nP ns ψ xs own b t
            ((genClsS mC.M ψ g rd DB Dc mc cvc).m c) j fs fun _ Y =>
              q.x bs ∈ˢ SetTheory.app (Y ((genClsS mC.M ψ g rd DB Dc mc cvc).m q.t))
                ((genClsS mC.M ψ g rd DB Dc mc cvc).tupOf q.t (q.is bs))) ∨
        (∃ l, nlHole ctx ns b l ∧ (q.is bs).length = nlArity ctx ns b l ∧
          HoleOwnS mC ctx DB g.nP ns ψ xs own b l b' ((genClsS mC.M ψ g rd DB Dc mc cvc).m q.t)
            (q.is bs) ∧
          DerVisitS mC ctx DB g.nP ns ψ xs own b t
            ((genClsS mC.M ψ g rd DB Dc mc cvc).m c) j fs fun σ _ =>
              q.x bs ∈ˢ appList (σ l) (q.is bs)) ∨
        (0 < b' ∧ b' ≤ ns.length ∧ par b' = b ∧ b < b' ∧
          ns.getD (b' - 1) default ∈ (ns.getD (b - 1) default).kids ∧
          DerVisitS mC ctx DB g.nP ns ψ xs own b t
            ((genClsS mC.M ψ g rd DB Dc mc cvc).m c) j fs fun σ Y =>
              NodeKeyPlacedS mC.M ψ (ns.getD (b' - 1) default)
                (kidValS mC ctx DB ns ψ xs b b' σ Y) ∧
              FitsS ((nlDbS mC DB ns b').params (nlψS envC ns ψ b'))
                (nlKeyS mC ns ψ b' (kidValS mC ctx DB ns ψ xs b b' σ Y)) ∧
              (∀ c', c' < (nlDbS mC DB ns b').N →
                (nlDbS mC DB ns b').idx (nlψS envC ns ψ b')
                    (nlKeyS mC ns ψ b' (kidValS mC ctx DB ns ψ xs b b' σ Y)) c'
                  = (nlDbS mC DB ns b').idx (nlψS envC ns ψ b') (nlFrS mC ctx g.nP ns ψ xs b')
                    c') ∧
              q.x bs ∈ˢ SetTheory.app ((lfpSClauseS (nlDbS mC DB ns b') (nlψS envC ns ψ b')
                  ((nlDbS mC DB ns b').idx (nlψS envC ns ψ b')
                    (nlFrS mC ctx g.nP ns ψ xs b'))).carrier
                  (nlKeyS mC ns ψ b' (kidValS mC ctx DB ns ψ xs b b' σ Y))
                  ((genClsS mC.M ψ g rd DB Dc mc cvc).m q.t))
                ((genClsS mC.M ψ g rd DB Dc mc cvc).tupOf q.t (q.is bs))))

/-! ## The kid's valuation is admissible -/

section Kid

variable {envC : Env} {mC : EnvModelS V envC} {ctx : NestCtx} {DB : LfpDatumS V} {nP : Nat}
  {ns : List PosTree} {ψ : Name → Nat} {xs : List V} {par : Nat → Nat}

theorem hiAt_le_hiAt {ctx : NestCtx} {a b : Nat} (h : a ≤ b) : ctx.hiAt a ≤ ctx.hiAt b := by
  simp only [NestCtx.hiAt]; omega

/-- **A kid's valuation is admissible at the kid**, the parent's tuple `Y` added to the
hypotheses (see the module docstring). -/
theorem admValS_kid (hPP : ParentPtrsS ns par) (hanc : ∀ t ∈ ns, t.anc = t.occ ∨ t.anc = [])
    {b b'' : Nat} (h0 : 0 < b) (hb : b ≤ ns.length) (h0'' : 0 < b'') (hb'' : b'' ≤ ns.length)
    (hk : ns.getD (b'' - 1) default ∈ (ns.getD (b - 1) default).kids) (hp : par b'' = b)
    (hlt : b < b'')
    (hokid : (ns.getD (b'' - 1) default).occ =
      (ConLeche.grpNews (ns.getD (b - 1) default).key.lvls (ns.getD (b - 1) default).key.ds
        (ctx.hiAt (ns.getD (b - 1) default).anc.length) (ns.getD (b - 1) default).grp).reverse
        ++ (ns.getD (b - 1) default).anc)
    (hlive : nlLiveS mC ctx DB nP ns ψ xs b)
    (hH : NodeGrpHolesS mC ctx DB nP ns ψ xs (nlOwnS mC DB ctx ns par) b)
    {G : Nat → Nat → V → V → Prop} {σ : Nat → V}
    (hσ : AdmValS mC ctx DB nP ns ψ xs (nlOwnS mC DB ctx ns par) b G σ)
    (hfit : FitsS ((nlDbS mC DB ns b).params (nlψS envC ns ψ b)) (nlKeyS mC ns ψ b σ))
    (hidx : ∀ c, c < (nlDbS mC DB ns b).N →
      (nlDbS mC DB ns b).idx (nlψS envC ns ψ b) (nlKeyS mC ns ψ b σ) c
        = (nlDbS mC DB ns b).idx (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b) c)
    {Y : Nat → V}
    (hY : InTupleSpace ((nlDbS mC DB ns b).w (nlψS envC ns ψ b)) (nlDbS mC DB ns b).N
      ((nlDbS mC DB ns b).idx (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b)) Y)
    (hty : NodeKeyPlacedS mC.M ψ (ns.getD (b'' - 1) default)
      (kidValS mC ctx DB ns ψ xs b b'' σ Y)) :
    AdmValS mC ctx DB nP ns ψ xs (nlOwnS mC DB ctx ns par) b''
      (addOwn G b (nlDbS mC DB ns b).N
        ((nlDbS mC DB ns b).idx (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b)) Y)
      (kidValS mC ctx DB ns ψ xs b b'' σ Y) := by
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
      nlValS mC ctx ns ψ xs b'' l = nlValS mC ctx ns ψ xs b l ∧
      nlArity ctx ns b'' l = nlArity ctx ns b l ∧
      nlOwnS mC DB ctx ns par b'' l = nlOwnS mC DB ctx ns par b l := by
    intro l hl
    by_cases hl0 : l < ctx.hiAt 0
    · refine ⟨?_, ?_, ?_⟩
      · unfold nlValS
        rw [nodeValS_below _ _ _ (ns.getD (b'' - 1) default).occ _ hl0,
          nodeValS_below _ _ _ (ns.getD (b - 1) default).occ _ hl0]
      · unfold nlArity; rw [ite_eq_left hl0, ite_eq_left hl0]
      · rw [nlOwnS_member hl0, nlOwnS_member hl0]
    · rcases hanc _ hu with ha | ha
      · obtain ⟨i, rfl⟩ : ∃ i, l = ctx.hiAt 0 + i := ⟨l - ctx.hiAt 0, by omega⟩
        have hi : i < (ns.getD (b - 1) default).anc.length := by
          simp only [NestCtx.hiAt] at hl; omega
        refine ⟨?_, ?_, ?_⟩
        · unfold nlValS nodeValS replVal
          rw [hokid, nestHoleImg_append _ _ hl, ha]
        · unfold nlArity
          rw [ite_eq_right hl0, ite_eq_right hl0, Nat.add_sub_cancel_left, hokid,
            kid_occ_reverse_getD hi, ha]
        · exact nlOwnS_kid_anc hp hlt hokid ha hi
      · rw [ha] at hl; exact absurd hl hl0
  refine ⟨fun l hl => ?_, hty, fun l hl is hlen y hy => ?_⟩
  · -- off the kid's holes: the parameters, or above the kid's stack
    unfold kidValS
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
        have := hy; unfold kidValS at this; rwa [ite_eq_left h1] at this
      have hlb : nlHole ctx ns b l := ⟨hl.1, Nat.lt_of_lt_of_le h1 hancO⟩
      obtain ⟨hown, hno⟩ := hσ.hole l hlb is (by rw [← hA]; exact hlen) y hy'
      refine ⟨fun o c ho => Or.inl (hown o c ?_), fun hn => ?_⟩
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
      have hy' : y ∈ˢ appList ((nlDbS mC DB ns b).holeVal (nlψS envC ns ψ b)
          (nlKeyS mC ns ψ b σ) Y ((nlDbS mC DB ns b).names.idxOf
            ((ns.getD (b'' - 1) default).occ.reverse.getD (l - ctx.hiAt 0) default).key.cname))
          is := by
        have := hy; unfold kidValS at this; rwa [ite_eq_right h1, ite_eq_left hl2] at this
      obtain ⟨hmm, hfacts⟩ := hH hlive b'' h0'' hb'' hk G σ hσ hfit hidx Y hY l (by omega) hl2
      obtain ⟨hiff, htv, hnofit⟩ := hfacts is hlen
      have hOw : nlOwnS mC DB ctx ns par b'' l = (b, (nlDbS mC DB ns b).names.idxOf
          ((ns.getD (b'' - 1) default).occ.reverse.getD (l - ctx.hiAt 0) default).key.cname) := by
        obtain ⟨i, rfl⟩ : ∃ i, l = ctx.hiAt 0 + i := ⟨l - ctx.hiAt 0, by omega⟩
        rw [Nat.add_sub_cancel_left]
        exact nlOwnS_kid_grp hp hlt (by simp only [NestCtx.hiAt] at h1; omega)
      refine ⟨fun o c ho => Or.inr ?_, fun hn => ?_⟩
      · obtain ⟨h1', -, -, -, h5', h6', -⟩ := ho
        rw [hOw] at h1'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1'
        refine ⟨rfl, h5', ptAt_mkTower_mem h6', ?_⟩
        rw [LfpDatumS.holeVal_app (hiff.mpr h6')] at hy'
        exact hy'
      · by_cases hf : FitsS ((nlDbS mC DB ns b).ids ((nlDbS mC DB ns b).names.idxOf
            ((ns.getD (b'' - 1) default).occ.reverse.getD (l - ctx.hiAt 0) default).key.cname)
            (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b)) is
        · exact absurd ⟨b, _, hOw, Nat.lt_succ_of_le hb, hdp, hlive, hmm, hf, htv hf⟩ hn
        · rw [← hnofit hf]; exact hy'

end Kid

/-! ## The landing -/

/-- **THE DERIVED-NODE ARM** (`GenNodeLandDerS`, see the module docstring): from the reading of
the derived nodes' walked fields at the calls (`GenWalkDerS`), at the owner map of the node
list's parent pointers, the nodes' group holes as their kids see them (`NodeGrpHolesS`), the
kids' stacks (`hokid`, `PosNodeOk`'s kid clause) and the class tie's premises. -/
theorem genNodeLandDerS_of {envC : Env} {mC : EnvModelS V envC} {g : ClassGen}
    {rd : ClassRead} {K : Nat} {DB : LfpDatumS V} {Dc : Nat → LfpDatumS V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal} {ctx : NestCtx} {p : BlockShape} {formerTys : List Expr}
    {ns : List PosTree} {par : Nat → Nat} {ψ : Name → Nat} {xs : List V} {ex : List Name}
    (hcov : LfpCover mC ex) (hF : NodeListFactsS mC ctx ns)
    (hcls : ∀ c, c < K → (g.cls.getD (genClsOf rd c) default).member = none →
      TgtOutClsS mC (g.cls.getD (genClsOf rd c) default) (Dc c) (mc c) (cvc c))
    (hsel : ∀ c, c < K → (g.cls.getD (genClsOf rd c) default).member = none →
      Dc c = lfpSel mC DB (g.cls.getD (genClsOf rd c) default).ind)
    (hfrT : NodeFrameTieS envC mC ctx p formerTys (genClsS mC.M ψ g rd DB Dc mc cvc)
      (fun c => g.cls.getD (genClsOf rd c) default) ns ψ xs K)
    (hPP : ParentPtrsS ns par) (hanc : ∀ t ∈ ns, t.anc = t.occ ∨ t.anc = [])
    (hokid : ∀ t ∈ ns, ∀ k ∈ t.kids,
      k.occ = (ConLeche.grpNews t.key.lvls t.key.ds (ctx.hiAt t.anc.length) t.grp).reverse
        ++ t.anc)
    (hH : ∀ b, 0 < b → b ≤ ns.length →
      NodeGrpHolesS mC ctx DB g.nP ns ψ xs (nlOwnS mC DB ctx ns par) b)
    (hW : GenWalkDerS mC g rd K DB Dc mc cvc ctx p formerTys ns (nlOwnS mC DB ctx ns par) par ψ
      xs) :
    GenNodeLandDerS mC g rd K DB Dc mc cvc ctx p formerTys ns (nlOwnS mC DB ctx ns par) ψ xs := by
  intro c b hc hb0 hR t j fs ht hf q hq bs hbs hlq hIs
  have hbl : b ≤ ns.length := by
    obtain ⟨-, ⟨-, h⟩ | ⟨-, h, -⟩⟩ := hR
    · omega
    · exact h
  obtain ⟨b', hqt, hR', hcase⟩ := hW c b hc hb0 hR t j fs ht hf q hq bs hbs hlq hIs
  refine ⟨b', hR', fun G ρ hA Y hY hfY => ?_⟩
  obtain ⟨σ, hσ, rfl, hfit, hidx⟩ := hA.2.2 (Nat.pos_iff_ne_zero.mp hb0)
  have htie := nlRelS_tie (memTgt := fun c =>
    ((g.cls.getD (genClsOf rd c) default).member).getD 0) (G := fun _ _ => True) hcov hF hcls hsel
    hfrT hqt hR'
  have hD' : (genClsS mC.M ψ g rd DB Dc mc cvc).D q.t = nlDbS mC DB ns b' := htie.1
  have hψ' : (genClsS mC.M ψ g rd DB Dc mc cvc).ψ q.t = nlψS envC ns ψ b' := htie.2.1
  have hfr' : (genClsS mC.M ψ g rd DB Dc mc cvc).ps q.t xs = nlFrS mC ctx g.nP ns ψ xs b' :=
    htie.2.2
  rcases hcase with ⟨rfl, hV⟩ | ⟨l, hl, hlen, hown, hV⟩ | ⟨h0', hb', hp, hlt, hk, hV⟩
  · exact Or.inl ⟨rfl, hV G σ hσ hfit hidx Y hY hfY⟩
  · refine Or.inr (Or.inl ?_)
    have hG := (hσ.hole l hl (q.is bs) hlen (q.x bs) (hV G σ hσ hfit hidx Y hY hfY)).1 _ _ hown
    show G b' _ (ptAt ((genClsS mC.M ψ g rd DB Dc mc cvc).u q.t) _) _
    rw [TgtClsS.u, hD', hψ']
    exact hG
  · obtain ⟨hty, hfitK, hidxK, hmemK⟩ := hV G σ hσ hfit hidx Y hY hfY
    have hlive' : nlLiveS mC ctx DB g.nP ns ψ xs b' := by
      have h := hlq.2
      unfold nlLiveS
      rw [← hD', ← hψ', ← hfr']
      exact h
    have hu := getD_mem_of_lt hb0 hbl
    refine Or.inr (Or.inr ⟨nlDp_par_lt hb0 hbl h0' hb' hk, Nat.lt_succ_of_le hb', _,
      ⟨hlive', fun h => absurd h (Nat.pos_iff_ne_zero.mp h0'), fun _ => ⟨_,
        admValS_kid hPP hanc hb0 hbl h0' hb' hk hp hlt (hokid _ hu _ hk) hA.1 (hH b hb0 hbl)
          hσ hfit hidx hY hty, rfl, hfitK, hidxK⟩⟩, hmemK⟩)

end ConLeche.Model
