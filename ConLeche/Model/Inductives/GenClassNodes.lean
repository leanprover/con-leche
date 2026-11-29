module

public import ConLeche.Model.Inductives.GenRecAssembly
public import ConLeche.Model.Inductives.TargetNodePresS
public import ConLeche.Model.Inductives.TargetNodeList

public section

/-!
# The class induction at the generated calls, at outside classes (lane GENREC-B2)

The old `genClassInd` proved the class induction at the GENERATED calls (`GenClassInd` over
`genCallT`) through the target check's node route: the node presentation over the positivity
derivation's node list (`TgtNodePres`), the calls landing at the admissible frames
(`genNodeCalls`, over `TargetNodeCalls.nestedNodeCalls`), the frame tie (`genNodeFrameTie`,
`GenFrameTie.lean`), the outside classes' key fit (`GenOutKeyFit.lean`) and counts
(`GenOutFacts.lean`).  That route reads the old model throughout and is not ported (task
NOTERM): at a block with OUTSIDE classes the induction is a premise of the stage, stated here
on values (`GenClassIndS`).  At a block whose classes are all members it is proved from the
clause's carrier induction (`TgtClsS.classInd_single`, `GenClsSem.lean`).

`GenClassIndS` is famKit's `hind` (`GenFamS.Good`'s last conjunct) at every level assignment
`ψ` and every prefix spine fitting the generated prefix: the induction over the majors of the
run's classes (`genClsS`, at the constructors' model `Mc`) along the family's generated calls
(`GenFamS.call` of `genFamOf`, i.e. `genCallS` of `genIhdS`).

`genClassIndS_of_pres` reduces it to a NODE PRESENTATION per level assignment and fitting prefix
(`GenNodePresS`: a `TgtNodePresS` of the run's classes and generated calls covering every live
class, `TgtNodeHex`), through Target's `classInd_of_pres`.  What produces a presentation is the
old node route, not yet on values (the Pos/Cont node semantics it reads — `PosDerivNodes`,
`PosDerivTie`, the frames' monotonicity — has no value port; the accessibility route replaced
it for the lfp clauses only):

* the STATIC part (old `TargetNodeList.tgtNodePres_of_list`): node `0` the block's datum at `ψ`
  and the prefix's first `nP` values, node `b + 1` the positivity walk's `b`-th node (`PosTree`)
  at the recorded block holding its key's container, the key's levels and its parameters read
  back at the prefix (`nodeRb`); the class → node relation (member classes at node `0`, an
  outside class at a node whose key its major matches, `NodeMajor`); the class tie (`tgtNodeTie`)
  and the frame tie (`NodeFrameTie`: the class match's defeq soundness);
* the DYNAMIC part (old `TargetNodeDynOf`): the admissible frames `nodeAdmS` with `hAdm`, `top`
  by construction and `trans` from the derived nodes' monotonicity (`NodeMonoTyS`);
* the CALLS (old `GenNodeCalls.genNodeCalls`, `TargetNodeCalls`): every generated call lands
  (`NodeLands`) at a node related to its callee's class — K.53′ node agreement at the node's
  own table entry, the walk side's `callWalkSyn`/`fieldCall_core`.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Expr Name ConstantVal ClassGen ClassRead NestCtx PosTree BlockShape TargetMajor ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-- **The class induction at the generated calls, on values** — the premise the old node route
(`genClassInd`) discharged: at every level assignment `ψ` and every prefix spine `xs` fitting
the generated prefix `g.pre` (read in `Mc` at `ψ`), the run's classes satisfy famKit's
induction along the generated family's calls. -/
@[expose] def GenClassIndS (Mc : Name → List Nat → V) (g : ClassGen) (rd : ClassRead) (K : Nat)
    (tys : Nat → Expr) (DB : LfpDatumS V) (Dc : Nat → LfpDatumS V) (mc : Nat → Nat)
    (cvc : Nat → ConstantVal) (hC : ∀ ψ, (genClsS Mc ψ g rd DB Dc mc cvc).Ok Mc K) : Prop :=
  ∀ (ψ : Name → Nat) (xs : List V), FitsS (openTele Mc ψ ρ₀ σ₀ 0 g.pre) xs →
    (genClsS Mc ψ g rd DB Dc mc cvc).ClassInd K
      ((genFamOf Mc g rd K tys ψ (genClsS Mc ψ g rd DB Dc mc cvc) (hC ψ)).call xs) xs

/-- **A node presentation of the run's classes at every fitting prefix** (see the module
docstring): the premise the node route discharges. -/
@[expose] def GenNodePresS (Mc : Name → List Nat → V) (g : ClassGen) (rd : ClassRead) (K : Nat)
    (tys : Nat → Expr) (DB : LfpDatumS V) (Dc : Nat → LfpDatumS V) (mc : Nat → Nat)
    (cvc : Nat → ConstantVal) (hC : ∀ ψ, (genClsS Mc ψ g rd DB Dc mc cvc).Ok Mc K) : Prop :=
  ∀ (ψ : Name → Nat) (xs : List V), FitsS (openTele Mc ψ ρ₀ σ₀ 0 g.pre) xs →
    ∃ P : TgtNodePresS (genClsS Mc ψ g rd DB Dc mc cvc) Mc K xs
      ((genFamOf Mc g rd K tys ψ (genClsS Mc ψ g rd DB Dc mc cvc) (hC ψ)).call xs),
      TgtNodeHex P

/-- **The class induction at the generated calls from node presentations** (`genClassInd` on
values: `classInd_of_pres` at every fitting prefix). -/
theorem genClassIndS_of_pres {Mc : Name → List Nat → V} {g : ClassGen} {rd : ClassRead} {K : Nat}
    {tys : Nat → Expr} {DB : LfpDatumS V} {Dc : Nat → LfpDatumS V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal} {hC : ∀ ψ, (genClsS Mc ψ g rd DB Dc mc cvc).Ok Mc K}
    (h : GenNodePresS Mc g rd K tys DB Dc mc cvc hC) :
    GenClassIndS Mc g rd K tys DB Dc mc cvc hC := fun ψ xs hxs => by
  obtain ⟨P, hex⟩ := h ψ xs hxs
  exact classInd_of_pres P hex

/-- **The generated stage's node lists** (the static premise of `genNodePresS_of_list`): at every
level assignment and fitting prefix, a positivity context `ctx`, the block shape and formers the
class match reads, and a node list `ns` with its node facts, its DYNAMIC part at the generated
calls (`TgtNodeDynS`: admissible frames, `hAdm`/`top`/`trans`, the calls landing), the frame tie
(`NodeFrameTieS`: the class match's defeq soundness) and the coverage of the live outside classes
(`NodeListCoverS`). -/
@[expose] def GenNodeListS {envC : Env} (mC : EnvModelS V envC) (g : ClassGen) (rd : ClassRead)
    (K : Nat) (tys : Nat → Expr) (DB : LfpDatumS V) (Dc : Nat → LfpDatumS V) (mc : Nat → Nat)
    (cvc : Nat → ConstantVal) (hC : ∀ ψ, (genClsS mC.M ψ g rd DB Dc mc cvc).Ok mC.M K) : Prop :=
  ∀ (ψ : Name → Nat) (xs : List V), FitsS (openTele mC.M ψ ρ₀ σ₀ 0 g.pre) xs →
    ∃ (ctx : NestCtx) (p : BlockShape) (formerTys : List Expr) (ns : List PosTree),
      NodeListFactsS mC ctx ns ∧
      Nonempty (TgtNodeDynS mC ctx p formerTys (genClsS mC.M ψ g rd DB Dc mc cvc)
        (fun c => g.cls.getD (genClsOf rd c) default) DB g.nP K ns ψ xs
        ((genFamOf mC.M g rd K tys ψ (genClsS mC.M ψ g rd DB Dc mc cvc) (hC ψ)).call xs)) ∧
      NodeFrameTieS envC mC ctx p formerTys (genClsS mC.M ψ g rd DB Dc mc cvc)
        (fun c => g.cls.getD (genClsOf rd c) default) ns ψ xs K ∧
      NodeListCoverS envC ctx p formerTys (genClsS mC.M ψ g rd DB Dc mc cvc)
        (fun c => g.cls.getD (genClsOf rd c) default) ns xs K

/-- **The generated calls' landing at a node list** (`TgtNodeDynS.hcall` at the admissible
frames `nodeAdmS` of an owner map `own`): every generated call of a decoding at a related (class, node) pair lands
(`NodeLands`) at a node related to the callee's class (the old `TargetNodeCalls`, `GenNodeCalls`,
`TargetCall*`). -/
@[expose] def GenNodeCallsS {envC : Env} (mC : EnvModelS V envC) (g : ClassGen) (rd : ClassRead)
    (K : Nat) (tys : Nat → Expr) (DB : LfpDatumS V) (Dc : Nat → LfpDatumS V) (mc : Nat → Nat)
    (cvc : Nat → ConstantVal) (hC : ∀ ψ, (genClsS mC.M ψ g rd DB Dc mc cvc).Ok mC.M K)
    (ctx : NestCtx) (p : BlockShape) (formerTys : List Expr) (ns : List PosTree)
    (own : Nat → Nat → Nat × Nat) (ψ : Name → Nat) (xs : List V) : Prop :=
  ∀ c b, c < K → nlRelS envC ctx p formerTys (genClsS mC.M ψ g rd DB Dc mc cvc)
      (fun c => g.cls.getD (genClsOf rd c) default) ns xs c b → ∀ t j fs,
    t ∈ˢ (nlDbS mC DB ns b).idx (nlψS envC ns ψ b) (nlFrS mC ctx g.nP ns ψ xs b)
      ((genClsS mC.M ψ g rd DB Dc mc cvc).m c) →
    (nlDbS mC DB ns b).HFits (nlψS envC ns ψ b) (nlFrS mC ctx g.nP ns ψ xs b)
      ((nlDbS mC DB ns b).carrier (nlψS envC ns ψ b) (nlFrS mC ctx g.nP ns ψ xs b)) t
      ((genClsS mC.M ψ g rd DB Dc mc cvc).m c) j fs →
    ∀ c' t' y, c' < K → t' ∈ˢ (genClsS mC.M ψ g rd DB Dc mc cvc).Is xs c' →
      y ∈ˢ app ((genClsS mC.M ψ g rd DB Dc mc cvc).Cr xs c') t' →
      (genFamOf mC.M g rd K tys ψ (genClsS mC.M ψ g rd DB Dc mc cvc) (hC ψ)).call xs c j fs
        (ConLeche.SetTheory.tagged c' t' y) →
      ∃ b', nlRelS envC ctx p formerTys (genClsS mC.M ψ g rd DB Dc mc cvc)
          (fun c => g.cls.getD (genClsOf rd c) default) ns xs c' b' ∧
        NodeLands (ns.length + 1) (nlDbS mC DB ns) (nlψS envC ns ψ)
          (nlFrS mC ctx g.nP ns ψ xs) (nlDp ns) (nodeAdmS mC ctx DB g.nP ns ψ xs own) b
          ((genClsS mC.M ψ g rd DB Dc mc cvc).m c) t j fs b'
          ((genClsS mC.M ψ g rd DB Dc mc cvc).m c') t' y

/-- **The node lists from the calls' landing and the nodes' monotonicity**: `GenNodeListS` with
its dynamic part at the admissible frames `nodeAdmS` (`tgtNodeDynS_of_calls`). -/
theorem genNodeListS_of_calls {envC : Env} {mC : EnvModelS V envC} {g : ClassGen}
    {rd : ClassRead} {K : Nat} {tys : Nat → Expr} {DB : LfpDatumS V} {Dc : Nat → LfpDatumS V}
    {mc : Nat → Nat} {cvc : Nat → ConstantVal}
    {hC : ∀ ψ, (genClsS mC.M ψ g rd DB Dc mc cvc).Ok mC.M K} (hDB : DB ∈ mC.lfpBlocks)
    (h : ∀ (ψ : Name → Nat) (xs : List V), FitsS (openTele mC.M ψ ρ₀ σ₀ 0 g.pre) xs →
      ∃ (ctx : NestCtx) (p : BlockShape) (formerTys : List Expr) (ns : List PosTree)
        (own : Nat → Nat → Nat × Nat),
        NodeListFactsS mC ctx ns ∧
        (∀ b, 0 < b → b < ns.length + 1 → nlLiveS mC ctx DB g.nP ns ψ xs b →
          NodeMonoTyS mC ctx DB g.nP ns ψ xs b) ∧
        (∀ b, 0 < b → b < ns.length + 1 → nlLiveS mC ctx DB g.nP ns ψ xs b →
          NodeKeyPlacedS mC.M ψ (ns.getD (b - 1) default) (nlValS mC ctx ns ψ xs b)) ∧
        GenNodeCallsS mC g rd K tys DB Dc mc cvc hC ctx p formerTys ns own ψ xs ∧
        NodeFrameTieS envC mC ctx p formerTys (genClsS mC.M ψ g rd DB Dc mc cvc)
          (fun c => g.cls.getD (genClsOf rd c) default) ns ψ xs K ∧
        NodeListCoverS envC ctx p formerTys (genClsS mC.M ψ g rd DB Dc mc cvc)
          (fun c => g.cls.getD (genClsOf rd c) default) ns xs K) :
    GenNodeListS mC g rd K tys DB Dc mc cvc hC := fun ψ xs hxs => by
  obtain ⟨ctx, p, formerTys, ns, own, hF, hmono, htv, hcall, hfrT, hcover⟩ := h ψ xs hxs
  exact ⟨ctx, p, formerTys, ns, hF, ⟨tgtNodeDynS_of_calls own hDB hmono htv hcall⟩, hfrT, hcover⟩

/-- **The node presentations from the node lists** (`tgtNodePres_of_list` at the generated
stage): the static part (`tgtNodePresS_of_list`: the block at node `0`, the listed nodes at their
selected blocks, the class tie `tgtNodeTieS`) from coverage, the block's record, the outside
classes' records at their canonically selected blocks, and the node lists. -/
theorem genNodePresS_of_list {envC : Env} {mC : EnvModelS V envC} {g : ClassGen}
    {rd : ClassRead} {K : Nat} {tys : Nat → Expr} {DB : LfpDatumS V} {Dc : Nat → LfpDatumS V}
    {mc : Nat → Nat} {cvc : Nat → ConstantVal}
    {hC : ∀ ψ, (genClsS mC.M ψ g rd DB Dc mc cvc).Ok mC.M K} {ex : List Name}
    (hcov : LfpCover mC ex) (hDB : DB ∈ mC.lfpBlocks)
    (hcls : ∀ c, c < K → (g.cls.getD (genClsOf rd c) default).member = none →
      TgtOutClsS mC (g.cls.getD (genClsOf rd c) default) (Dc c) (mc c) (cvc c))
    (hsel : ∀ c, c < K → (g.cls.getD (genClsOf rd c) default).member = none →
      Dc c = lfpSel mC DB (g.cls.getD (genClsOf rd c) default).ind)
    (hL : GenNodeListS mC g rd K tys DB Dc mc cvc hC) :
    GenNodePresS mC.M g rd K tys DB Dc mc cvc hC := fun ψ xs hxs => by
  obtain ⟨ctx, p, formerTys, ns, hF, ⟨Dy⟩, hfrT, hcover⟩ := hL ψ xs hxs
  exact tgtNodePresS_of_list hcov hDB hF (hC ψ) hcls hsel Dy hfrT hcover

/-- **The class induction at the generated calls from the node lists.** -/
theorem genClassIndS_of_list {envC : Env} {mC : EnvModelS V envC} {g : ClassGen}
    {rd : ClassRead} {K : Nat} {tys : Nat → Expr} {DB : LfpDatumS V} {Dc : Nat → LfpDatumS V}
    {mc : Nat → Nat} {cvc : Nat → ConstantVal}
    {hC : ∀ ψ, (genClsS mC.M ψ g rd DB Dc mc cvc).Ok mC.M K} {ex : List Name}
    (hcov : LfpCover mC ex) (hDB : DB ∈ mC.lfpBlocks)
    (hcls : ∀ c, c < K → (g.cls.getD (genClsOf rd c) default).member = none →
      TgtOutClsS mC (g.cls.getD (genClsOf rd c) default) (Dc c) (mc c) (cvc c))
    (hsel : ∀ c, c < K → (g.cls.getD (genClsOf rd c) default).member = none →
      Dc c = lfpSel mC DB (g.cls.getD (genClsOf rd c) default).ind)
    (hL : GenNodeListS mC g rd K tys DB Dc mc cvc hC) :
    GenClassIndS mC.M g rd K tys DB Dc mc cvc hC :=
  genClassIndS_of_pres (genNodePresS_of_list hcov hDB hcls hsel hL)

/-! ## The landing at the walk's fields -/

/-- **The walk's fields land** (the positivity walk's soundness at a node list, the block
install's: `checkBlockPositivity_derivM`'s recorded normal forms read at the admissible frames):
at a related (class, node) pair and a decoding at the true carrier, every generated `ih` of the
decoding — its applied field `q.x bs` along a fit of its telescope, at the tuple of its index
arguments — lands (`NodeLands`) at SOME node related to the `ih`'s callee class.  It is the old
`nestedNodeCalls`' walk half (`TargetNodeCalls`, `TargetCall*`, `TargetNodeDynOf`'s landings)
with the generated call unwrapped (`genCallS`, `tagged_inj`). -/
@[expose] def GenNodeFieldLandS {envC : Env} (mC : EnvModelS V envC) (g : ClassGen)
    (rd : ClassRead) (K : Nat) (DB : LfpDatumS V) (Dc : Nat → LfpDatumS V) (mc : Nat → Nat)
    (cvc : Nat → ConstantVal) (ctx : NestCtx) (p : BlockShape) (formerTys : List Expr)
    (ns : List PosTree) (own : Nat → Nat → Nat × Nat) (ψ : Name → Nat) (xs : List V) : Prop :=
  ∀ c b, c < K → nlRelS envC ctx p formerTys (genClsS mC.M ψ g rd DB Dc mc cvc)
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
      ∃ b', nlRelS envC ctx p formerTys (genClsS mC.M ψ g rd DB Dc mc cvc)
          (fun c => g.cls.getD (genClsOf rd c) default) ns xs q.t b' ∧
        NodeLands (ns.length + 1) (nlDbS mC DB ns) (nlψS envC ns ψ)
          (nlFrS mC ctx g.nP ns ψ xs) (nlDp ns) (nodeAdmS mC ctx DB g.nP ns ψ xs own) b
          ((genClsS mC.M ψ g rd DB Dc mc cvc).m c) t j fs b'
          ((genClsS mC.M ψ g rd DB Dc mc cvc).m q.t)
          ((genClsS mC.M ψ g rd DB Dc mc cvc).tupOf q.t (q.is bs)) (q.x bs)

/-- **Every live class is related to a node** of a covering list: a member class to node `0`, a
live outside class to the node whose key its major matches. -/
theorem nlRelS_exists {envC : Env} {ctx : NestCtx} {p : BlockShape} {formerTys : List Expr}
    {C : TgtClsS V} {Mj : Nat → TargetMajor} {ns : List PosTree} {xs : List V} {K : Nat}
    (hcover : NodeListCoverS envC ctx p formerTys C Mj ns xs K) {c : Nat} (hc : c < K)
    (hl : C.Live xs c) : ∃ b, nlRelS envC ctx p formerTys C Mj ns xs c b := by
  cases hm : (Mj c).member with
  | some _ => exact ⟨0, hl, Or.inl ⟨by rw [hm]; rfl, rfl⟩⟩
  | none =>
    obtain ⟨t, ht, hNM⟩ := hcover c hc hm hl
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ht
    have hil : i < ns.length := (List.getElem?_eq_some_iff.mp hi).1
    refine ⟨i + 1, hl, Or.inr ⟨Nat.succ_pos _, hil, ?_⟩⟩
    rw [Nat.add_sub_cancel, List.getD_eq_getElem?_getD, hi, Option.getD_some]
    exact hNM

/-- **The generated calls' landing from the walk's fields** (`GenNodeCallsS`): a generated call
is an `ih`'s applied field at its index tuple (`genCallS`, `tagged_inj`); its callee class is
live (the target is a major of it), where the walk's fields land. -/
theorem genNodeCallsS_of_fields {envC : Env} {mC : EnvModelS V envC} {g : ClassGen}
    {rd : ClassRead} {K : Nat} {tys : Nat → Expr} {DB : LfpDatumS V} {Dc : Nat → LfpDatumS V}
    {mc : Nat → Nat} {cvc : Nat → ConstantVal}
    {hC : ∀ ψ, (genClsS mC.M ψ g rd DB Dc mc cvc).Ok mC.M K} {ctx : NestCtx} {p : BlockShape}
    {formerTys : List Expr} {ns : List PosTree} {own : Nat → Nat → Nat × Nat} {ψ : Name → Nat}
    {xs : List V} (hF : GenNodeFieldLandS mC g rd K DB Dc mc cvc ctx p formerTys ns own ψ xs) :
    GenNodeCallsS mC g rd K tys DB Dc mc cvc hC ctx p formerTys ns own ψ xs := by
  intro c b hc hR t j fs ht hf c' t' y hc' ht' _ hcall
  obtain ⟨q, hq, bs, hbs, hv⟩ := hcall
  obtain ⟨rfl, rfl, rfl⟩ := ConLeche.SetTheory.tagged_inj hv
  exact hF c b hc hR t j fs ht hf q hq bs hbs (TgtClsS.live_of_mem_Is ht') ht'

end ConLeche.Model
