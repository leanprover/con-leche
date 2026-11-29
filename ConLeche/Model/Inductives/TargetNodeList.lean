module

public import ConLeche.Model.Inductives.TargetNodePresS
public import ConLeche.Model.Inductives.TargetNodeTie
import ConLeche.Verify.Inductives.ClassMatchRun
import ConLeche.Verify.Inductives.PosAnn

public section

/-!
# The node presentation over a NODE LIST, on values

`TgtNodePresS` (`TargetNodePresS.lean`) asks, per node, a recorded clause, a level assignment,
a true frame and a depth, and a class → node relation along which the class data are the
node's.  This module fixes that STATIC part from a list `ns` of positivity nodes (`PosTree`), at
the target classes `C := tgtClsOf M ψ DB nP memTgt Mj Dc mc cvc G` and a prefix spine `xs`:

* node `0` is the block itself — its datum `DB`, the level assignment `ψ`, the prefix's first
  `nP` values; every MEMBER class is related to it;
* node `b + 1` is `ns[b]` — the block `lfpSel` selects for its key's container, the key's levels
  (`nodeψS`), the key's parameters at the true valuation (`nodeFrS`); an OUTSIDE class is
  related to it when its major matches the node's key read back (`NodeMajor`), its frame then
  the node's by the match's defeq soundness (`NodeFrameTieS`, a premise);
* a node is live where its true frame fits its block's parameters (`nlLiveS`);
* the relation carries the class's liveness;
* a node's depth is the list's height bound minus its tree's height (node `0` the root).

`tgtNodePresS_of_list` builds the presentation from the static facts (the class tie,
`tgtNodeTieS`, at every related pair — its node premises `NodeListFactsS`) and the DYNAMIC part
as a premise stated at the list's data (`TgtNodeDynS`: the admissible frames with
`hAdm`/`top`/`trans`, and the calls `hcall`).  It covers every live class once every live
OUTSIDE class's major matches some node's key read back (`NodeListCoverS`).

The admissible frames (`nodeAdmS`, the old `nodeAdm`/`AdmVal` on values) at an OWNER MAP `own`
(node, hole level ↦ owner node, component; the old `holeOwner` along parent pointers, supplied by
the node list): node `0` at its true frame only; a derived node at its key read at an admissible
valuation of its frame stack (`AdmValS`: the true valuation off the holes, every hole's elements,
at index lists of the hole's arity `nlArity`, satisfying the visit's hypotheses at the hole's
DESIGNATED owner `own b l` where it owns the hole — a shallower live node whose true carrier is
the hole's true value there, `HoleOwnS` — and below the true value where it does not), where the
key fits the block with the true index sets.  One designated owner, not every node whose true
carrier happens to equal the hole's value: two uninhabited members have equal (empty) carriers,
and a visit's hole tuple holds its own elements at the hole's member only.  `hAdm` and `top`
hold by construction (`admValS_true`); `trans` at a derived node is its frame's monotonicity
below the true valuation at the holes' arities (`NodeMonoAS`, a premise of
`tgtNodeDynS_of_calls`), an admissible valuation lying below the true one once the hypotheses'
elements are true (`AdmValS.below`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory ConLeche.SetTheory
open ConLeche.SetTheory.Tower (FitsS ptAt mkTower ptAt_mkTower_mem)
open ConLeche (Env Expr Name Level NestCtx NestHole NestKey PosTree TargetMajor ConstantVal
  BlockShape ρ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## The list's data -/

section Data

variable {envC : Env} (mC : EnvModelS V envC) (ctx : NestCtx) (DB : LfpDatumS V) (nP : Nat)
  (ns : List PosTree) (ψ : Name → Nat) (xs : List V)

/-- Node `b`'s recorded clause: the block at `0`, the selected block of `ns[b - 1]`'s
container above. -/
@[expose] noncomputable def nlDbS (b : Nat) : LfpDatumS V :=
  if b = 0 then DB else lfpSel mC DB (ns.getD (b - 1) default).key.cname

/-- Node `b`'s level assignment. -/
@[expose] def nlψS (envC : Env) (ns : List PosTree) (ψ : Name → Nat) (b : Nat) : Name → Nat :=
  if b = 0 then ψ else nodeψS envC ψ (ns.getD (b - 1) default)

/-- Node `b`'s TRUE frame at the prefix spine `xs`. -/
@[expose] noncomputable def nlFrS (b : Nat) : List V :=
  if b = 0 then xs.take nP else nodeFrS mC.M ψ ctx (ns.getD (b - 1) default) xs

/-- Node `b` is live: its true frame fits its recorded block's parameters. -/
@[expose] def nlLiveS (b : Nat) : Prop :=
  FitsS ((nlDbS mC DB ns b).params (nlψS envC ns ψ b)) (nlFrS mC ctx nP ns ψ xs b)

/-- A strict bound of every depth: the list's greatest height, plus two. -/
@[expose] def nlDd (ns : List PosTree) : Nat := (ns.map (·.height)).foldr max 0 + 2

/-- Node `b`'s depth (`0` the root): the bound minus its tree's height. -/
@[expose] def nlDp (ns : List PosTree) (b : Nat) : Nat :=
  if b = 0 then 0 else nlDd ns - (ns.getD (b - 1) default).height

end Data

theorem le_foldr_max {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => exact absurd h (List.not_mem_nil)
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem nlDp_lt (ns : List PosTree) (b : Nat) : nlDp ns b < nlDd ns := by
  unfold nlDp
  split
  · unfold nlDd; omega
  · have := PosTree.height_pos (ns.getD (b - 1) default)
    unfold nlDd; omega

theorem getD_mem_of_lt {ns : List PosTree} {b : Nat} (h0 : 0 < b) (hb : b ≤ ns.length) :
    ns.getD (b - 1) default ∈ ns := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact List.getElem_mem _

/-! ## The relation and the static premises -/

section Rel

variable (envC : Env) (mC : EnvModelS V envC) (ctx : NestCtx) (p : BlockShape)
  (formerTys : List Expr) (C : TgtClsS V) (Mj : Nat → TargetMajor) (ns : List PosTree)
  (ψ : Name → Nat) (xs : List V)

/-- **The class → node relation**: the class is live at the prefix spine, and either a member
class at node `0` or an outside class whose major matches node `b`'s key read back. -/
@[expose] def nlRelS (c b : Nat) : Prop :=
  C.Live xs c ∧
    (((Mj c).member.isSome = true ∧ b = 0) ∨
      (0 < b ∧ b ≤ ns.length ∧ NodeMajor envC p formerTys ctx (Mj c) (ns.getD (b - 1) default)))

/-- **The frame half of the class tie at a node list** (the class match's defeq soundness,
`param_read_eq`, along the family's parameter telescope): a live outside class matching a listed
node's key read back reads its parameters at the prefix as the read-back key's. -/
@[expose] def NodeFrameTieS (K : Nat) : Prop :=
  ∀ c, c < K → ∀ t ∈ ns, NodeMajor envC p formerTys ctx (Mj c) t → C.Live xs c →
    (Mj c).ds.map (eval mC.M ψ (prefixVal xs) ρ₀)
      = (t.key.ds.map (nodeRb ctx t.occ)).map (eval mC.M ψ (prefixVal xs) ρ₀)

/-- **Coverage in `NodeMajor` form** (`outsideClass_reachedNode`'s shape): every live outside
class's major matches some listed node's key read back. -/
@[expose] def NodeListCoverS (K : Nat) : Prop :=
  ∀ c, c < K → (Mj c).member = none → C.Live xs c →
    ∃ t ∈ ns, NodeMajor envC p formerTys ctx (Mj c) t

end Rel

/-- **The node facts the class tie reads** (`tgtNodeTieS`'s node premises), at every node of
the list. -/
structure NodeListFactsS {envC : Env} (mC : EnvModelS V envC) (ctx : NestCtx)
    (ns : List PosTree) : Prop where
  /-- the key's container and every group member lie in one recorded block -/
  blk : ∀ t ∈ ns, ∀ n ∈ t.grp.map (·.1),
    ∃ D ∈ mC.lfpBlocks, t.key.cname ∈ D.names ∧ n ∈ D.names
  /-- the group's level parameters are the container's -/
  lps : ∀ t ∈ ns, ∀ n ∈ t.grp.map (·.1), lpsOf envC t.key.cname = lpsOf envC n
  /-- the canonical parameters are scoped -/
  par : ∀ x ∈ ctx.params, ConLeche.ScB ctx.nP x
  /-- the stacks are progressively scoped -/
  sc : ∀ t ∈ ns, ConLeche.ProgScB ctx t.occ

/-- **The node facts from coverage** (`NodeListFactsS.blk`): a listed node's container is a
covered stored inductive whose `all` holds the node's group, so one recorded block holds both
(`LfpCover.cover`, `lfp_names_all`); the other fields are the model-free node facts. -/
theorem nodeListFactsS_of {envC : Env} {mC : EnvModelS V envC} {ctx : NestCtx}
    {ns : List PosTree} {ex : List Name} (hcov : LfpCover mC ex)
    (hkey : ∀ t ∈ ns, ∃ cv caps, envC.find? t.key.cname = some (.indInfo cv caps) ∧
      t.key.cname ∉ ex ∧ t.key.cname ≠ ConLeche.quotName ∧
      ∀ n ∈ t.grp.map (·.1), n ∈ caps.all)
    (hlps : ∀ t ∈ ns, ∀ n ∈ t.grp.map (·.1), lpsOf envC t.key.cname = lpsOf envC n)
    (hpar : ∀ x ∈ ctx.params, ConLeche.ScB ctx.nP x)
    (hsc : ∀ t ∈ ns, ConLeche.ProgScB ctx t.occ) : NodeListFactsS mC ctx ns where
  blk t ht n hn := by
    obtain ⟨cv, caps, hf, hex, hq, hall⟩ := hkey t ht
    obtain ⟨D, hD, hmem⟩ := lfp_cover_mem hcov hf hex hq
    refine ⟨D, hD, hmem, ?_⟩
    rw [lfp_names_all hcov hD hmem hf]
    exact hall n hn
  lps := hlps
  par := hpar
  sc := hsc

/-! ## A clause's own `trans` -/

/-- **`trans` at the TRUE frame itself** (node `0`, whose only admissible frame is its true
one): the clause's `fitsMono` along `Y ≤ carrier`. -/
theorem lfpS_trans_self {M : Name → List Nat → V} {D : LfpDatumS V} (hcl : LfpClauseS M D)
    {ψ : Name → Nat} {ps : List V} (hp : FitsS (D.params ψ) ps) {Y : Nat → V}
    (hY : InTupleSpace (D.w ψ) D.N (D.idx ψ ps) Y)
    (hle : TupleLe D.N (D.idx ψ ps) Y (D.carrier ψ ps)) {t : V} {c j : Nat} {fs : List V}
    (hc : c < D.N) (hf : D.HFits ψ ps Y t c j fs) :
    D.HFits ψ ps (D.carrier ψ ps) t c j fs :=
  hcl.fitsMono ψ ps hp Y _ hY (lfpTuple_mem _ _ _ _) hle c hc t j fs hf

/-! ## The dynamic part, and the presentation -/

section Build

variable {envC : Env} {mC : EnvModelS V envC} {ctx : NestCtx} {p : BlockShape}
  {formerTys : List Expr} {ψ : Name → Nat} {DB : LfpDatumS V} {nP : Nat} {memTgt : Nat → Nat}
  {Mj : Nat → TargetMajor} {Dc : Nat → LfpDatumS V} {mc : Nat → Nat} {cvc : Nat → ConstantVal}
  {G : Nat → List V → Prop} {K : Nat} {ns : List PosTree} {xs : List V}

/-- **The presentation's DYNAMIC part over a node list** at the call relation `call` — the
admissible frames, their three kit facts, and the calls — stated at the list's data (the
fields of `TgtNodePresS` that the static part does not fix). -/
structure TgtNodeDynS {envC : Env} (mC : EnvModelS V envC) (ctx : NestCtx) (p : BlockShape)
    (formerTys : List Expr) (C : TgtClsS V) (Mj : Nat → TargetMajor) (DB : LfpDatumS V)
    (nP K : Nat) (ns : List PosTree) (ψ : Name → Nat) (xs : List V)
    (call : Nat → Nat → List V → V → Prop) where
  Adm : Nat → (Nat → Nat → V → V → Prop) → List V → Prop
  hAdm : ∀ b, b < ns.length + 1 → ∀ G ρ, Adm b G ρ → nlLiveS mC ctx DB nP ns ψ xs b ∧
    FitsS ((nlDbS mC DB ns b).params (nlψS envC ns ψ b)) ρ ∧
      ∀ c, c < (nlDbS mC DB ns b).N → (nlDbS mC DB ns b).idx (nlψS envC ns ψ b) ρ c
        = (nlDbS mC DB ns b).idx (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b) c
  top : ∀ b, b < ns.length + 1 → nlLiveS mC ctx DB nP ns ψ xs b → ∀ G, (∀ b' c t y,
      b' < ns.length + 1 → nlDp ns b' < nlDp ns b → c < (nlDbS mC DB ns b').N →
      nlLiveS mC ctx DB nP ns ψ xs b' →
      t ∈ˢ (nlDbS mC DB ns b').idx (nlψS envC ns ψ b') (nlFrS mC ctx nP ns ψ xs b') c →
      y ∈ˢ app ((nlDbS mC DB ns b').carrier (nlψS envC ns ψ b')
        (nlFrS mC ctx nP ns ψ xs b') c) t → G b' c t y) →
    Adm b G (nlFrS mC ctx nP ns ψ xs b)
  trans : ∀ b, b < ns.length + 1 → ∀ G,
    (∀ b' c t y, G b' c t y →
      y ∈ˢ app ((lfpSClauseS (nlDbS mC DB ns b') (nlψS envC ns ψ b')
        (pinIdxS (nlDbS mC DB ns b') (nlψS envC ns ψ b') (nlFrS mC ctx nP ns ψ xs b')
          (nlLiveS mC ctx DB nP ns ψ xs b'))).carrier (nlFrS mC ctx nP ns ψ xs b') c) t) →
    ∀ ρ, Adm b G ρ → ∀ Y,
    InTupleSpace ((nlDbS mC DB ns b).w (nlψS envC ns ψ b)) (nlDbS mC DB ns b).N
      ((nlDbS mC DB ns b).idx (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b)) Y →
    TupleLe (nlDbS mC DB ns b).N
      ((nlDbS mC DB ns b).idx (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b)) Y
      ((nlDbS mC DB ns b).carrier (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b)) →
    ∀ t c j fs, c < (nlDbS mC DB ns b).N →
      (nlDbS mC DB ns b).HFits (nlψS envC ns ψ b) ρ Y t c j fs →
      (nlDbS mC DB ns b).HFits (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b)
        ((nlDbS mC DB ns b).carrier (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b)) t c j fs
  hcall : ∀ c b, c < K → nlRelS envC ctx p formerTys C Mj ns xs c b → ∀ t j fs,
    t ∈ˢ (nlDbS mC DB ns b).idx (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b) (C.m c) →
    (nlDbS mC DB ns b).HFits (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b)
      ((nlDbS mC DB ns b).carrier (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b)) t
      (C.m c) j fs →
    ∀ c' t' y, c' < K → t' ∈ˢ C.Is xs c' → y ∈ˢ app (C.Cr xs c') t' →
      call c j fs (tagged c' t' y) →
      ∃ b', nlRelS envC ctx p formerTys C Mj ns xs c' b' ∧
        NodeLands (ns.length + 1) (nlDbS mC DB ns) (nlψS envC ns ψ)
          (nlFrS mC ctx nP ns ψ xs) (nlDp ns) Adm b (C.m c) t j fs b' (C.m c') t' y

/-! ### The admissible frames -/

/-- Every node's block is recorded. -/
theorem nlDbS_mem {envC : Env} {mC : EnvModelS V envC} {DB : LfpDatumS V} (hDB : DB ∈ mC.lfpBlocks)
    (ns : List PosTree) (b : Nat) : nlDbS mC DB ns b ∈ mC.lfpBlocks := by
  unfold nlDbS
  split
  · exact hDB
  · exact lfpSel_mem_blocks hDB _

section Adm

variable {envC : Env} (mC : EnvModelS V envC) (ctx : NestCtx) (DB : LfpDatumS V) (nP : Nat)
  (ns : List PosTree) (ψ : Name → Nat) (xs : List V)

/-- **Node `b`'s true valuation** (`b ≠ 0`): its frame stack's read-back valuation at the
prefix (`nodeValS`: the parameters the prefix's values, every hole its image's value). -/
@[expose] noncomputable def nlValS (b : Nat) : Nat → V :=
  nodeValS mC.M ψ ctx (ns.getD (b - 1) default).occ xs

/-- **Node `b`'s hole levels**: the member holes and its frame stack's holes. -/
@[expose] def nlHole (b l : Nat) : Prop :=
  ctx.nP ≤ l ∧ l < ctx.hiAt (ns.getD (b - 1) default).occ.length

/-- **Node `b`'s frame at a valuation**: its key's parameters read there. -/
@[expose] noncomputable def nlKeyS (b : Nat) (σ : Nat → V) : List V :=
  (ns.getD (b - 1) default).key.ds.map (eval mC.M ψ σ ρ₀)

theorem nlKeyS_val {b : Nat} (hb : b ≠ 0) :
    nlKeyS mC ns ψ b (nlValS mC ctx ns ψ xs b) = nlFrS mC ctx nP ns ψ xs b := by
  simp only [nlKeyS, nlValS, nlFrS, hb, ite_false, nodeFrS]

/-- **Node `b`'s hole arities**: a member hole's index count (`ctx.nIdxs`), a frame hole's
(`NestHole.nIdx` of its stack entry) — the list lengths `HoleQS` admits. -/
@[expose] def nlArity (ctx : NestCtx) (ns : List PosTree) (b l : Nat) : Nat :=
  if l < ctx.hiAt 0 then ctx.nIdxs.getD (l - ctx.nP) 0
  else ((ns.getD (b - 1) default).occ.reverse.getD (l - ctx.hiAt 0) default).nIdx

/-- **A node's key leaves are placed at a valuation** (in the model `M`): every leaf's value
lies in its graded type. -/
@[expose] def NodeKeyPlacedS (M : Name → List Nat → V) (ψ : Name → Nat) (t : PosTree)
    (σ : Nat → V) : Prop :=
  ∀ x ∈ t.key.ds, FvarsOk M ψ σ x

/-- **The DESIGNATED owner `o` of hole level `l` of node `b`, at component `c` and the index list
`is`** (the old design's `holeOwner`, one owner OCCURRENCE per hole: the owner map `own` names
it): `o` is a live node shallower than `b` whose true carrier's component `c`, at the tuple of
the fitting `is`, is the hole's true value applied to `is` (a member hole: node `0`; a frame
hole: the node whose group introduced it). -/
@[expose] def HoleOwnS (own : Nat → Nat → Nat × Nat) (b l o c : Nat) (is : List V) : Prop :=
  own b l = (o, c) ∧
  o < ns.length + 1 ∧ nlDp ns o < nlDp ns b ∧ nlLiveS mC ctx DB nP ns ψ xs o ∧
    c < (nlDbS mC DB ns o).N ∧
    FitsS ((nlDbS mC DB ns o).ids c (nlψS envC ns ψ o) (nlFrS mC ctx nP ns ψ xs o)) is ∧
    appList (nlValS mC ctx ns ψ xs b l) is =
      SetTheory.app ((nlDbS mC DB ns o).carrier (nlψS envC ns ψ o) (nlFrS mC ctx nP ns ψ xs o) c)
        (ptAt ((nlDbS mC DB ns o).u c (nlψS envC ns ψ o)) (mkTower is))

/-- **An admissible valuation of node `b`'s frame stack** at the visit's hypotheses `G` and the
owner map `own` (the old `AdmVal`, on values): the true valuation off the holes; at every hole
level and index list of the hole's arity (`nlArity`), every element of the hole's value is one
`G` holds of at the hole's designated owner there, and, where the designated owner does not own
the hole there (`HoleOwnS` fails), an element of the true value. -/
structure AdmValS (own : Nat → Nat → Nat × Nat) (b : Nat) (G : Nat → Nat → V → V → Prop)
    (σ : Nat → V) : Prop where
  agree : ∀ l, ¬ nlHole ctx ns b l → σ l = nlValS mC ctx ns ψ xs b l
  /-- the key's leaves placed (its hole values in their hole types: the old `AdmVal.sat`) -/
  ty : NodeKeyPlacedS mC.M ψ (ns.getD (b - 1) default) σ
  hole : ∀ l, nlHole ctx ns b l → ∀ (is : List V), is.length = nlArity ctx ns b l → ∀ (y : V),
    y ∈ˢ appList (σ l) is →
    (∀ o c, HoleOwnS mC ctx DB nP ns ψ xs own b l o c is →
      G o c (ptAt ((nlDbS mC DB ns o).u c (nlψS envC ns ψ o)) (mkTower is)) y) ∧
    ((¬ ∃ o c, HoleOwnS mC ctx DB nP ns ψ xs own b l o c is) →
      y ∈ˢ appList (nlValS mC ctx ns ψ xs b l) is)

/-- **The admissible frames of node `b`** at the owner map `own` (the old `nodeAdm`, on values):
only at a live node; node `0` at its true frame only; a derived node at its key's parameters read
at an admissible valuation of its frame stack (`AdmValS`), where they fit the node's block with
the true frame's index sets. -/
@[expose] def nodeAdmS (own : Nat → Nat → Nat × Nat) (b : Nat) (G : Nat → Nat → V → V → Prop)
    (ρ : List V) : Prop :=
  nlLiveS mC ctx DB nP ns ψ xs b ∧ (b = 0 → ρ = nlFrS mC ctx nP ns ψ xs 0) ∧
    (b ≠ 0 → ∃ σ, AdmValS mC ctx DB nP ns ψ xs own b G σ ∧ ρ = nlKeyS mC ns ψ b σ ∧
      FitsS ((nlDbS mC DB ns b).params (nlψS envC ns ψ b)) ρ ∧
      ∀ c, c < (nlDbS mC DB ns b).N → (nlDbS mC DB ns b).idx (nlψS envC ns ψ b) ρ c
        = (nlDbS mC DB ns b).idx (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b) c)

/-- **A derived node's frame is monotone below its true valuation** (the node's positivity at
its instantiation; what accessibility proves of the node's frame derivation): at a valuation
agreeing with the true one off the holes, whose hole values lie below the true ones, where the
key fits the block with the true index sets, a fit at holes below the true carrier is a fit at
the true frame and carrier.  (Every-list form; the admissible frames' `trans` reads the
arity form `NodeMonoAS`.) -/
@[expose] def NodeMonoS (b : Nat) : Prop :=
  ∀ σ : Nat → V, (∀ l, ¬ nlHole ctx ns b l → σ l = nlValS mC ctx ns ψ xs b l) →
    (∀ l, nlHole ctx ns b l → ∀ is : List V,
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

/-- **`NodeMonoS` at the holes' arities** (the form the admissible frames' `trans` reads): the
hole values below the true ones only at index lists of the hole's arity (`nlArity`, the lengths
the accessibility's admissible items `HoleQS` have).  An admissible valuation from a visit's hole
tuple (the landing's deeper arm) is below the true one only there: at a shorter list a hole value
is a graph over the remaining indices, not a subset of the true one. -/
@[expose] def NodeMonoAS (b : Nat) : Prop :=
  ∀ σ : Nat → V, (∀ l, ¬ nlHole ctx ns b l → σ l = nlValS mC ctx ns ψ xs b l) →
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

/-- **`NodeMonoAS` at the valuations placing the key's leaves** (the form the admissible frames'
`trans` reads, an admissible valuation being typed, `AdmValS.ty`): the walk's monotonicity reads
the key at its frames, so it reaches only typed ones (`NodeMonoRun.lean`). -/
@[expose] def NodeMonoTyS (b : Nat) : Prop :=
  ∀ σ : Nat → V, NodeKeyPlacedS mC.M ψ (ns.getD (b - 1) default) σ →
    (∀ l, ¬ nlHole ctx ns b l → σ l = nlValS mC ctx ns ψ xs b l) →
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

end Adm

section AdmFacts

variable {envC : Env} {mC : EnvModelS V envC} {ctx : NestCtx} {DB : LfpDatumS V} {nP : Nat}
  {ns : List PosTree} {ψ : Name → Nat} {xs : List V}

/-- **An admissible valuation lies below the true one where `G`'s elements are true**: every
hole value, applied to any index list, is below the true value. -/
theorem AdmValS.below {own : Nat → Nat → Nat × Nat} {b : Nat} {G : Nat → Nat → V → V → Prop}
    {σ : Nat → V} (hσ : AdmValS mC ctx DB nP ns ψ xs own b G σ)
    (hG : ∀ b' c t y, G b' c t y →
      y ∈ˢ app ((lfpSClauseS (nlDbS mC DB ns b') (nlψS envC ns ψ b')
        (pinIdxS (nlDbS mC DB ns b') (nlψS envC ns ψ b') (nlFrS mC ctx nP ns ψ xs b')
          (nlLiveS mC ctx DB nP ns ψ xs b'))).carrier (nlFrS mC ctx nP ns ψ xs b') c) t)
    {l : Nat} (hl : nlHole ctx ns b l) (is : List V) (hlen : is.length = nlArity ctx ns b l) :
    appList (σ l) is ⊆ˢ appList (nlValS mC ctx ns ψ xs b l) is := by
  intro y hy
  obtain ⟨hown, hno⟩ := hσ.hole l hl is hlen y hy
  by_cases hex : ∃ o c, HoleOwnS mC ctx DB nP ns ψ xs own b l o c is
  · obtain ⟨o, c, ho⟩ := hex
    have h := hG _ _ _ _ (hown o c ho)
    rw [pinIdxS_of ho.2.2.2.1, lfpSClauseS_carrier rfl] at h
    rw [ho.2.2.2.2.2.2]; exact h
  · exact hno hex

/-- **The true valuation is admissible** once the shallower live nodes' true elements satisfy
`G` (every owner is shallower). -/
theorem admValS_true {own : Nat → Nat → Nat × Nat} {b : Nat} {G : Nat → Nat → V → V → Prop}
    (hG : ∀ b' c t y, b' < ns.length + 1 → nlDp ns b' < nlDp ns b →
      c < (nlDbS mC DB ns b').N → nlLiveS mC ctx DB nP ns ψ xs b' →
      t ∈ˢ (nlDbS mC DB ns b').idx (nlψS envC ns ψ b') (nlFrS mC ctx nP ns ψ xs b') c →
      y ∈ˢ app ((nlDbS mC DB ns b').carrier (nlψS envC ns ψ b')
        (nlFrS mC ctx nP ns ψ xs b') c) t → G b' c t y)
    (hty : NodeKeyPlacedS mC.M ψ (ns.getD (b - 1) default) (nlValS mC ctx ns ψ xs b)) :
    AdmValS mC ctx DB nP ns ψ xs own b G (nlValS mC ctx ns ψ xs b) where
  agree _ _ := rfl
  ty := hty
  hole l _ is _ y hy := by
    refine ⟨fun o c ho => hG o c _ y ho.2.1 ho.2.2.1 ho.2.2.2.2.1 ho.2.2.2.1
      (ptAt_mkTower_mem ho.2.2.2.2.2.1) ?_, fun _ => hy⟩
    rw [← ho.2.2.2.2.2.2]; exact hy

end AdmFacts

/-- **The dynamic part from the calls**, at the admissible frames `nodeAdmS` of an owner map
`own`: `hAdm` and `top` by the admissibility's own clauses and the true valuation's
(`admValS_true`); `trans` at node `0` by the clause's `fitsMono` (`lfpS_trans_self`), at a
derived node by its monotonicity at the typed valuations (`NodeMonoTyS`) below the true valuation
(`AdmValS.below`), the true valuation placing the live derived nodes' keys (`htv`). -/
@[expose] def tgtNodeDynS_of_calls {envC : Env} {mC : EnvModelS V envC} {ctx : NestCtx}
    {p : BlockShape} {formerTys : List Expr} {C : TgtClsS V} {Mj : Nat → TargetMajor}
    {DB : LfpDatumS V} {nP K : Nat} {ns : List PosTree} {ψ : Name → Nat} {xs : List V}
    {call : Nat → Nat → List V → V → Prop} (own : Nat → Nat → Nat × Nat)
    (hDB : DB ∈ mC.lfpBlocks)
    (hmono : ∀ b, 0 < b → b < ns.length + 1 → nlLiveS mC ctx DB nP ns ψ xs b →
      NodeMonoTyS mC ctx DB nP ns ψ xs b)
    (htv : ∀ b, 0 < b → b < ns.length + 1 → nlLiveS mC ctx DB nP ns ψ xs b →
      NodeKeyPlacedS mC.M ψ (ns.getD (b - 1) default) (nlValS mC ctx ns ψ xs b))
    (hcall : ∀ c b, c < K → nlRelS envC ctx p formerTys C Mj ns xs c b → ∀ t j fs,
      t ∈ˢ (nlDbS mC DB ns b).idx (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b) (C.m c) →
      (nlDbS mC DB ns b).HFits (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b)
        ((nlDbS mC DB ns b).carrier (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b)) t
        (C.m c) j fs →
      ∀ c' t' y, c' < K → t' ∈ˢ C.Is xs c' → y ∈ˢ app (C.Cr xs c') t' →
        call c j fs (tagged c' t' y) →
        ∃ b', nlRelS envC ctx p formerTys C Mj ns xs c' b' ∧
          NodeLands (ns.length + 1) (nlDbS mC DB ns) (nlψS envC ns ψ)
            (nlFrS mC ctx nP ns ψ xs) (nlDp ns) (nodeAdmS mC ctx DB nP ns ψ xs own) b (C.m c) t j
            fs b' (C.m c') t' y) :
    TgtNodeDynS mC ctx p formerTys C Mj DB nP K ns ψ xs call where
  Adm := nodeAdmS mC ctx DB nP ns ψ xs own
  hAdm := fun b _ G ρ h => by
    by_cases hb : b = 0
    · subst hb; rw [h.2.1 rfl]; exact ⟨h.1, h.1, fun _ _ => rfl⟩
    · obtain ⟨_, -, rfl, hf, hi⟩ := h.2.2 hb
      exact ⟨h.1, hf, hi⟩
  top := fun b hbn hl G hG => by
    refine ⟨hl, fun hb => by subst hb; rfl, fun hb => ⟨_,
      admValS_true hG (htv b (Nat.pos_of_ne_zero hb) hbn hl), ?_, ?_, fun _ _ => ?_⟩⟩
    · exact (nlKeyS_val mC ctx nP ns ψ xs hb).symm
    · exact hl
    · rfl
  trans := fun b hbn G hG ρ hA Y hY hle t c j fs hc hf => by
    by_cases hb : b = 0
    · rw [hA.2.1 hb] at hf; subst hb
      exact lfpS_trans_self (mC.lfp_ok _ (nlDbS_mem hDB ns 0)).1 hA.1 hY hle hc hf
    · obtain ⟨σ, hσ, rfl, hfit, hidx⟩ := hA.2.2 hb
      exact hmono b (Nat.pos_of_ne_zero hb) hbn hA.1 σ hσ.ty hσ.agree
        (fun l hl is hlen => hσ.below hG hl is hlen) hfit hidx Y hY hle t c j fs hc hf
  hcall := hcall

/-- **The class tie at a related pair** (member arm: the block itself; outside arm:
`tgtNodeTieS`). -/
theorem nlRelS_tie {ex : List Name} (hcov : LfpCover mC ex) (hF : NodeListFactsS mC ctx ns)
    (hcls : ∀ c, c < K → (Mj c).member = none → TgtOutClsS mC (Mj c) (Dc c) (mc c) (cvc c))
    (hsel : ∀ c, c < K → (Mj c).member = none → Dc c = lfpSel mC DB (Mj c).ind)
    (hfrT : NodeFrameTieS envC mC ctx p formerTys (tgtClsOf mC.M ψ DB nP memTgt Mj Dc mc cvc G) Mj
      ns ψ xs K)
    {c b : Nat} (hc : c < K)
    (hR : nlRelS envC ctx p formerTys (tgtClsOf mC.M ψ DB nP memTgt Mj Dc mc cvc G) Mj ns xs c b) :
    (tgtClsOf mC.M ψ DB nP memTgt Mj Dc mc cvc G).D c = nlDbS mC DB ns b ∧
      (tgtClsOf mC.M ψ DB nP memTgt Mj Dc mc cvc G).ψ c = nlψS envC ns ψ b ∧
      (tgtClsOf mC.M ψ DB nP memTgt Mj Dc mc cvc G).ps c xs = nlFrS mC ctx nP ns ψ xs b := by
  obtain ⟨hl, ⟨hm, rfl⟩ | ⟨h0, hbl, hNM⟩⟩ := hR
  · obtain ⟨h1, h2, -, h4⟩ := tgtClsOf_mem (M := mC.M) (ψ := ψ) (DB := DB) (nP := nP)
      (memTgt := memTgt) (Dc := Dc) (mc := mc) (cvc := cvc) (G := G) hm
    refine ⟨?_, ?_, ?_⟩
    · rw [h1]; simp [nlDbS]
    · rw [h2]; simp [nlψS]
    · rw [h4]; simp [nlFrS]
  · have hb0 : b ≠ 0 := by omega
    simp only [nlDbS, nlψS, nlFrS, hb0, ite_false]
    have ht := getD_mem_of_lt h0 hbl
    have hMo : (Mj c).member = none := hNM.1
    obtain ⟨D, hD, h1, h2⟩ := hF.blk _ ht _ hNM.2.1
    have hlps := hF.lps _ ht _ hNM.2.1
    have hlv := (ConLeche.targetClassMatch_true hNM.2.2).1
    exact tgtNodeTieS hcov hMo (hcls c hc hMo) (hsel c hc hMo) hlv
      (hfrT c hc _ ht hNM hl) ⟨D, hD, h1, h2⟩ hlps hF.par (hF.sc _ ht)

/-- **THE NODE PRESENTATION OVER A NODE LIST**, on values: its static part proved, its dynamic
part (`TgtNodeDynS`) and the frame tie (`NodeFrameTieS`) the premises; it covers every live
class once `NodeListCoverS` holds. -/
theorem tgtNodePresS_of_list {ex : List Name} (hcov : LfpCover mC ex)
    (hDB : DB ∈ mC.lfpBlocks) (hF : NodeListFactsS mC ctx ns)
    (hok : (tgtClsOf mC.M ψ DB nP memTgt Mj Dc mc cvc G).Ok mC.M K)
    (hcls : ∀ c, c < K → (Mj c).member = none → TgtOutClsS mC (Mj c) (Dc c) (mc c) (cvc c))
    (hsel : ∀ c, c < K → (Mj c).member = none → Dc c = lfpSel mC DB (Mj c).ind)
    {call : Nat → Nat → List V → V → Prop}
    (Dy : TgtNodeDynS mC ctx p formerTys (tgtClsOf mC.M ψ DB nP memTgt Mj Dc mc cvc G) Mj DB nP K
      ns ψ xs call)
    (hfrT : NodeFrameTieS envC mC ctx p formerTys (tgtClsOf mC.M ψ DB nP memTgt Mj Dc mc cvc G) Mj
      ns ψ xs K)
    (hcover : NodeListCoverS envC ctx p formerTys (tgtClsOf mC.M ψ DB nP memTgt Mj Dc mc cvc G) Mj ns
      xs K) :
    ∃ P : TgtNodePresS (tgtClsOf mC.M ψ DB nP memTgt Mj Dc mc cvc G) mC.M K xs call,
      TgtNodeHex P := by
  have htie := fun (c b : Nat) (hc : c < K) hR =>
    nlRelS_tie (memTgt := memTgt) (G := G) hcov hF hcls hsel hfrT (c := c) (b := b) hc hR
  have hmemB : ∀ b, nlDbS mC DB ns b ∈ mC.lfpBlocks := by
    intro b
    unfold nlDbS
    split
    · exact hDB
    · exact lfpSel_mem_blocks hDB _
  refine ⟨{
    nC := ns.length + 1
    Db := nlDbS mC DB ns
    ψb := nlψS envC ns ψ
    frb := nlFrS mC ctx nP ns ψ xs
    live := nlLiveS mC ctx DB nP ns ψ xs
    dp := nlDp ns
    Dd := nlDd ns
    hD := fun b _ => nlDp_lt ns b
    Adm := Dy.Adm
    hcl := fun b _ => (mC.lfp_ok _ (hmemB b)).1
    hAdm := Dy.hAdm
    top := Dy.top
    trans := Dy.trans
    Rel := nlRelS envC ctx p formerTys (tgtClsOf mC.M ψ DB nP memTgt Mj Dc mc cvc G) Mj ns xs
    mOf := fun c _ => (tgtClsOf mC.M ψ DB nP memTgt Mj Dc mc cvc G).m c
    hb := fun c b _ hR => by
      obtain ⟨-, ⟨-, rfl⟩ | ⟨-, hbl, -⟩⟩ := hR
      · omega
      · omega
    hm := fun c b hc hR => by
      rw [← (htie c b hc hR).1]
      exact hok.lt_N hc
    hDb := fun c b hc hR => (htie c b hc hR).1
    hψb := fun c b hc hR => (htie c b hc hR).2.1
    hfr := fun c b hc hR => (htie c b hc hR).2.2
    hmc := fun _ _ _ _ => rfl
    hG := fun _ _ _ hR => hR.1
    hlive := fun c b hc hR => by
      obtain ⟨hD, hψ', hfr⟩ := htie c b hc hR
      have h := hR.1.2
      unfold nlLiveS
      rw [← hD, ← hψ', ← hfr]
      exact h
    hnCt := fun c b hc hR t j fs hf => by
      have h := hf.1
      rw [← (htie c b hc hR).1] at h
      exact h
    hcall := fun c b hc hR t j fs ht hf c' t' y hc' ht' hy hcl =>
      Dy.hcall c b hc hR t j fs ht hf c' t' y hc' ht' hy hcl }, ?_⟩
  intro c hc hl
  by_cases hm : (Mj c).member.isSome = true
  · exact ⟨0, hl, Or.inl ⟨hm, rfl⟩⟩
  · have hMo : (Mj c).member = none := by
      cases h : (Mj c).member with
      | none => rfl
      | some _ => rw [h] at hm; exact absurd rfl hm
    obtain ⟨t, ht, hNM⟩ := hcover c hc hMo hl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
    refine ⟨i + 1, hl, Or.inr ⟨by omega, by omega, ?_⟩⟩
    rw [Nat.add_sub_cancel, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some]
    exact hNM

end Build

end ConLeche.Model
