module

public import ConLeche.Model.Inductives.GenNodeLandRoot
public import ConLeche.Model.Inductives.GenWalkNestS
public import ConLeche.Model.Inductives.GenWalkOutRun
public import ConLeche.Model.Inductives.GenNodeForest
public import ConLeche.Model.Inductives.ContFrameReadS
import ConLeche.Model.Inductives.NodeMonoRun
import ConLeche.Model.Inductives.BlockOffS
import ConLeche.Model.Inductives.ContCoverS
import ConLeche.Verify.Inductives.HoleImg

public section

/-!
# The walk's container fields at the root, on values (task NOTERM, Gen bulk X3)

`genWalkDomOutS_of` — `GenWalkDomOutS` (`GenNodeLandRoot.lean`): at a member class's decoding at
the true carrier and an `ih` whose callee class is an outside class, the `ih`'s field is a
container field of the member constructor; its node (a root of the constructor's derivation,
listed by `GenMemberForestsS`) matches the callee class (`GenWalkSynOutS`), and at every hole
tuple `Y` the decoding's fields fit at:

* the field's value lies in the field's domain, read at the crest's frame of `Y`
  (`rootFieldNest_read`): `piTele` of the walked domains of the walked container instance
  `C.{us} (ds ++ is)` — the generator's `ih` telescope and indices, moved (`walkPieces_readL`);
* the instance is graded there, so its parameters fit the container's block and it is the
  carrier's component at the index tuple (`contLeafS`); the parameters read below the member
  holes, where the crest's frame is the root valuation of `Y` (`rootValS`); at the true carrier
  this is the node's true frame (`htrue`), so the node is live;
* the index sets at the root valuation are the true frame's (N2, `FrameAtS.n2_idx`), so the
  carrier is the pinned clause's (`lfpTuple_congr_Is`); the callee class's data are the node's
  (its record `TgtOutClsS`, its selection `hsel`, the match's level equivalence).

The node-level bridges between the formers' dummy model `m₁` (where the walk reads) and the
constructors' model `mC` (where the node list lives) are a premise per listed node
(`NodeBridgeS`, the premises of `nodeMonoTyS_of_walk` gathered), as are the members' true
values (`htrue`, `NodeTrueValS`'s form) and the true valuation's key placement at the live
nodes (`htv`, `GenNodeListBlkS`'s form).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche.SetTheory (InTupleSpace TupleLe)
open ConLeche.SetTheory.Tower (TeleS FitsS teleNth ptAt mkTower)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal NestFieldKind NestCtx PosD PosTree
  PosNodeOk pureOps ρ₀ σ₀ BlockShape TargetMajor ClassGen ClassCtor ClassRead GenRecRun NestState
  mkFEnv closeTelescope openPisAtFvars ErasedEqs)

universe w

variable {V : Type w} [SetTheory V]

/-- **The bridges at a listed node** between the walk's model `m₁` and the node list's model
`mC` (the premises of `nodeMonoTyS_of_walk`, gathered): the node's block is recorded in `m₁`,
holds its group's head, has the key's level and parameter counts, the key's parameters are
scoped at the node's frame stack, the block's level assignment at the key's levels is the
node's, the key's parameters read alike in the two models, and the key's placement is the same
in both. -/
structure NodeBridgeS {env₁ envC : Env} (m₁ : EnvModelS V env₁) (mC : EnvModelS V envC)
    (ctx : NestCtx) (DB : LfpDatumS V) (ns : List PosTree) (ψ : Name → Nat) (b : Nat) : Prop where
  hD : nlDbS mC DB ns b ∈ m₁.lfpBlocks
  head : ∃ mm, mm < (nlDbS mC DB ns b).k ∧
    (nlDbS mC DB ns b).member mm = ((ns.getD (b - 1) default).grp.headD default).1
  hul : (ns.getD (b - 1) default).key.lvls.length = (nlDbS mC DB ns b).lps.length
  hlenP : (ns.getD (b - 1) default).key.ds.length = (nlDbS mC DB ns b).nP
  key : KeyArgsOkS (ns.getD (b - 1) default).key.ds (ctx.hiAt (ns.getD (b - 1) default).anc.length)
  hψ : keyLvS (nlDbS mC DB ns b) ψ (ns.getD (b - 1) default).key.lvls = nlψS envC ns ψ b
  hkp : ∀ σ, keyValsS m₁.M ψ (ns.getD (b - 1) default).key.ds σ = nlKeyS mC ns ψ b σ
  hann : ∀ σ, NodeKeyPlacedS mC.M ψ (ns.getD (b - 1) default) σ ↔
    NodeKeyPlacedS m₁.M ψ (ns.getD (b - 1) default) σ

/-- The crest's frame at a hole tuple agrees with the root valuation below the member holes. -/
theorem blockFrame_rootValS {envC : Env} {mC : EnvModelS V envC} {p : BlockShape} {env₁ : Env}
    {d : BlockDataS V} {ns : List PosTree} {ψ : Name → Nat} {xs : List V} {nP : Nat}
    (hnP : d.nP = p.nP) (hk : d.k = p.k) (hnPn : nP = p.nP) {b : Nat}
    (hocc : (ns.getD (b - 1) default).occ = []) (Y : Nat → V) (pre : List V) (D : Nat)
    (as : List V) (hD : p.nP + p.k ≤ D) :
    ∀ l, l < p.nP + p.k →
      setFs (blockFrame d.nP d.k (xs.take nP) (d.toLfp.holes ψ (xs.take nP) Y) pre) D as l =
        rootValS (rootCtx p env₁) d.toLfp ψ (xs.take nP) Y
          (nlValS mC (rootCtx p env₁) ns ψ xs b) l := by
  intro l hl
  rw [setFs_lt as (by omega)]
  unfold blockFrame rootValS
  by_cases h1 : l < p.nP
  · rw [ite_eq_left (by rw [hnP]; exact h1), ite_eq_right (by rw [rootCtx_nP]; omega)]
    unfold nlValS nodeValS replVal
    rw [hocc, ConLeche.nestHoleImg_lt_nP (by rw [rootCtx_nP]; exact h1)]
    simp only [prefixVal]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt
      (by omega)]
  · rw [ite_eq_right (by rw [hnP]; exact h1), ite_eq_left (by rw [hnP, hk]; exact hl),
      ite_eq_left ⟨by rw [rootCtx_nP]; omega, by rw [rootCtx_hiAt]; exact hl⟩, hnP, rootCtx_nP,
      LfpDatumS.holes_getD (show l - p.nP < d.toLfp.k by
        show l - p.nP < d.k; rw [hk]; omega)]

end ConLeche.Model
