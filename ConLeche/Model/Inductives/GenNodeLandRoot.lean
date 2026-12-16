module

public import ConLeche.Model.Inductives.GenWalkBlkRun
import ConLeche.Model.Inductives.GenSplitRun
import ConLeche.Model.Inductives.GenDeclRun
import ConLeche.Model.Inductives.GenRunRowsMF
import ConLeche.Model.Inductives.TargetNodeOwn

public section

/-!
# The walk's fields land at node `0`'s own group (task NOTERM, Gen bulk W10)

The first arm of `GenNodeFieldLand` (`GenClassNodes.lean`): a member class's decoding at the
block itself (node `0`, whose only admissible frame is its true one), at a generated `ih` whose
callee class is a member too, lands at node `0` in the visit's hole tuple `Y` (`NodeLands`'s
own-group disjunct, `b' = b = 0`).  It is the plain-block reading at one call:

* `genNodeLand_rootOwn` — from the walked-field row at the member classes' own-group calls
  (`GenWalkDomMem`, `GenWalkBlkRun.lean`), the rule's run facts (`GenRuleRun`: the declared
  fields open, the callee in the family) and the member classes' field counts: the `ih`'s
  applied field is the decoding's field applied (`genIhdS_x`), which lies in the callee's hole
  at `Y` over the `ih` telescope (`appList_mem`, `holeVal_app`);
* `GenNodeFieldLandRest` — what is left of `GenNodeFieldLand`: the calls at a derived node, and
  the calls of node `0` whose callee class is an outside class (a container field);
* `GenNodeLandRootOut`, `GenNodeLandDer` — the rest's two arms (node `0`'s container calls; a
  derived node's calls), `genNodeFieldLandRestS_of`, at the admissible frames of an owner map
  `own` (one designated owner per hole, `TargetNodeOwn.lean`);
* `genNodeLandRootOutS_of` — the container arm at node `0` (the deeper disjunct: the root
  valuation of the visit's tuple, `rootVal`, is admissible at the field's root entry,
  `admValS_root`) from the walk's container fields at the root (`GenWalkDomOut`), the owner
  map's member clause and the members' true values;
* `genNodeFieldLandS_of_rest` — `GenNodeFieldLand` from the own-group arm and the rest;
* `genNodeFieldLandS_run` — the same at the block situation of `GenOpen`, the own-group arm's
  premises discharged from the run (`genWalkDomMemS_of`, `genWalkSynS_run`,
  `genRuleRunS_of_run`, `genRun_nF_member`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche.SetTheory (InTupleSpace TupleLe)
open ConLeche.SetTheory.Tower (TeleS FitsS teleNth ptAt mkTower ptAt_mkTower_mem)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal NestFieldKind NestCtx PosTree pureOps
  ClassCtor ρ₀ σ₀ BlockShape TargetMajor ClassGen ClassRead GenRecRun NestState mkFEnv)

universe w

variable {V : Type w} [SetTheory V]

section Root

variable {envC : Env} (mC : EnvModel V envC) (ctx : NestCtx) (DB : LfpDatum V) (nP : Nat)
  (ns : List PosTree) (ψ : Name → Nat) (xs : List V)

theorem nlDbS_zero : nlDb mC DB ns 0 = DB := by simp [nlDb]

theorem nlψS_zero : nlψ envC ns ψ 0 = ψ := by simp [nlψ]

theorem nlFrS_zero : nlFr mC ctx nP ns ψ xs 0 = xs.take nP := by simp [nlFr]

end Root

/-- **A member class's call at node `0` to a member class lands in the visit's tuple** (the
own-group arm at the root, see the module docstring). -/
theorem genNodeLand_rootOwn {envC : Env} {mC : EnvModel V envC} {g : ClassGen}
    {rd : ClassRead} {K : Nat} {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal} {ctx : NestCtx} {p : BlockShape} {formerTys : List Expr}
    {ns : List PosTree} {own : Nat → Nat → Nat × Nat} {ψ : Name → Nat} {xs : List V}
    (hC : (genCls mC.M ψ g rd DB Dc mc cvc).Ok mC.M K)
    (hxs : FitsS (openTele mC.M ψ ρ₀ σ₀ 0 g.pre) xs)
    (hW : GenWalkDomMem mC g rd K DB Dc mc cvc)
    (hrun : ∀ c, c < K → ∀ j, j < (genCls mC.M ψ g rd DB Dc mc cvc).nCt c →
      GenRuleRun g rd K c j)
    (hnF : ∀ c, c < K → (g.cls.getD (genClsOf rd c) default).member.isSome = true →
      ∀ j, j < (genCls mC.M ψ g rd DB Dc mc cvc).nCt c →
        (genCtorAt g rd c j).nF = DB.nF ((genCls mC.M ψ g rd DB Dc mc cvc).m c) j)
    {c : Nat} (hc : c < K)
    (hR : nlRel envC ctx p formerTys (genCls mC.M ψ g rd DB Dc mc cvc)
      (fun c => g.cls.getD (genClsOf rd c) default) ns xs c 0)
    {t : V} {j : Nat} {fs : List V}
    (ht : t ∈ˢ (nlDb mC DB ns 0).idx (nlψ envC ns ψ 0) (nlFr mC ctx g.nP ns ψ xs 0)
      ((genCls mC.M ψ g rd DB Dc mc cvc).m c))
    {q : GenIh V} (hq : q ∈ genIhd mC.M ψ g rd xs c j fs) {bs : List V}
    (hbs : FitsS q.tele bs) (hlq : (genCls mC.M ψ g rd DB Dc mc cvc).Live xs q.t)
    (hmq : (g.cls.getD (genClsOf rd q.t) default).member.isSome = true) :
    nlRel envC ctx p formerTys (genCls mC.M ψ g rd DB Dc mc cvc)
        (fun c => g.cls.getD (genClsOf rd c) default) ns xs q.t 0 ∧
      NodeLands (ns.length + 1) (nlDb mC DB ns) (nlψ envC ns ψ)
        (nlFr mC ctx g.nP ns ψ xs) (nlDp ns) (nodeAdm mC ctx DB g.nP ns ψ xs own) 0
        ((genCls mC.M ψ g rd DB Dc mc cvc).m c) t j fs 0
        ((genCls mC.M ψ g rd DB Dc mc cvc).m q.t)
        ((genCls mC.M ψ g rd DB Dc mc cvc).tupOf q.t (q.is bs)) (q.x bs) := by
  obtain ⟨hl, hRb⟩ := hR
  have hcm : (g.cls.getD (genClsOf rd c) default).member.isSome = true := by
    rcases hRb with ⟨hm, -⟩ | ⟨h0, -⟩
    · exact hm
    · exact absurd h0 (Nat.lt_irrefl 0)
  refine ⟨⟨hlq, Or.inl ⟨hmq, rfl⟩⟩, fun G ρ hA Y hY hfY => Or.inl ⟨rfl, ?_⟩⟩
  rw [hA.2.1 rfl] at hfY
  rw [nlDbS_zero, nlψS_zero, nlFrS_zero] at hY hfY ht
  obtain ⟨hDc, hψc, -, -⟩ := genClsS_member (M := mC.M) (ψ := ψ) (DB := DB) (Dc := Dc)
    (mc := mc) (cvc := cvc) hcm
  obtain ⟨hDq, hψq, -, -⟩ := genClsS_member (M := mC.M) (ψ := ψ) (DB := DB) (Dc := Dc)
    (mc := mc) (cvc := cvc) hmq
  have hj : j < (genCls mC.M ψ g rd DB Dc mc cvc).nCt c := by
    show j < ((genCls mC.M ψ g rd DB Dc mc cvc).D c).nctors _; rw [hDc]; exact hfY.1
  have Rr := hrun c hc j hj
  obtain ⟨l, hql⟩ := List.mem_iff_getElem?.mp hq
  have hql' := hql
  unfold genIhd at hql'
  rw [List.getElem?_map] at hql'
  cases hr : (genCtorAt g rd c j).recs[l]? with
  | none => rw [hr] at hql'; exact nomatch hql'
  | some r =>
    rw [hr, Option.map_some, Option.some.injEq] at hql'
    have hrm : r ∈ (genCtorAt g rd c j).recs := List.mem_of_getElem? hr
    obtain ⟨-, hqK⟩ := Rr.callee r hrm
    have hqt : q.t = genRecIdx rd r.2.1 := by rw [← hql']
    have hqtK : q.t < K := hqt ▸ hqK
    obtain ⟨hids, hdom⟩ := hW ψ xs hxs Y hY c hc hcm hl t ht j fs hfY l r q hr hql
      (fun _ => hmq)
    obtain ⟨fvs, res, hop⟩ := Rr.open_
    have hxl : xs.length = g.pre.length := by simpa using hxs.length_eq
    have hfl : fs.length = (genCtorAt g rd c j).nF := by
      rw [hfY.2.1.length_eq, hnF c hc hcm j hj]
    have hi : r.1 < DB.nF ((genCls mC.M ψ g rd DB Dc mc cvc).m c) j := by
      rw [← hnF c hc hcm j hj]; exact ClassCtor.recs_lt hrm
    have hfi : fs.getD r.1 empty ∈ˢ piTele q.tele (fun bs => appList ((DB.holes ψ
        (xs.take g.nP) Y).getD ((genCls mC.M ψ g rd DB Dc mc cvc).m q.t) empty) (q.is bs))
        q.tele_def (ConLeche.SetTheory.Tower.DefListFun.of_defList fun _ _ _ _ hL => by fo_def) := by
      rw [← hdom]; exact hfY.2.1.getD_mem hi empty
    have hx := genIhdS_x rfl hop hxl hfl hr hql bs hbs.length_eq
    have hmk : (genCls mC.M ψ g rd DB Dc mc cvc).m q.t < DB.k := by
      have := hC.mem q.t hqtK; rw [hDq] at this; exact this
    have hmem := appList_mem _ hfi hbs
    have hhole : (DB.holes ψ (xs.take g.nP) Y).getD ((genCls mC.M ψ g rd DB Dc mc cvc).m q.t)
        empty = DB.holeVal ψ (xs.take g.nP) Y ((genCls mC.M ψ g rd DB Dc mc cvc).m q.t) := by
      rw [LfpDatum.holes, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hmk, Option.map_some, Option.getD_some]
    rw [hhole, LfpDatum.holeVal_app (hids bs hbs), ← hx] at hmem
    have htup : (genCls mC.M ψ g rd DB Dc mc cvc).tupOf q.t (q.is bs)
        = ptAt (DB.u ((genCls mC.M ψ g rd DB Dc mc cvc).m q.t) ψ) (mkTower (q.is bs)) := by
      rw [TgtCls.tupOf, TgtCls.u, hDq, hψq]
    rw [htup]; exact hmem

/-- **What is left of the walk's fields' landing** after the own-group arm at node `0`
(`GenNodeFieldLand` at the calls of a derived node, and at node `0`'s calls whose callee class
is an outside class). -/
@[expose] def GenNodeFieldLandRest {envC : Env} (mC : EnvModel V envC) (g : ClassGen)
    (rd : ClassRead) (K : Nat) (DB : LfpDatum V) (Dc : Nat → LfpDatum V) (mc : Nat → Nat)
    (cvc : Nat → ConstantVal) (ctx : NestCtx) (p : BlockShape) (formerTys : List Expr)
    (ns : List PosTree) (own : Nat → Nat → Nat × Nat) (ψ : Name → Nat) (xs : List V) : Prop :=
  ∀ c b, c < K → nlRel envC ctx p formerTys (genCls mC.M ψ g rd DB Dc mc cvc)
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
      (b = 0 → (g.cls.getD (genClsOf rd q.t) default).member = none) →
      ∃ b', nlRel envC ctx p formerTys (genCls mC.M ψ g rd DB Dc mc cvc)
          (fun c => g.cls.getD (genClsOf rd c) default) ns xs q.t b' ∧
        ∀ bs, FitsS q.tele bs →
          (genCls mC.M ψ g rd DB Dc mc cvc).tupOf q.t (q.is bs) ∈ˢ
            (genCls mC.M ψ g rd DB Dc mc cvc).Is xs q.t →
          NodeLands (ns.length + 1) (nlDb mC DB ns) (nlψ envC ns ψ)
            (nlFr mC ctx g.nP ns ψ xs) (nlDp ns) (nodeAdm mC ctx DB g.nP ns ψ xs own) b
            ((genCls mC.M ψ g rd DB Dc mc cvc).m c) t j fs b'
            ((genCls mC.M ψ g rd DB Dc mc cvc).m q.t)
            ((genCls mC.M ψ g rd DB Dc mc cvc).tupOf q.t (q.is bs)) (q.x bs)

/-- **The container arm at node `0`**: a member class's call whose callee class is an outside
class (a nested field of a member constructor) lands at a node related to the callee class. -/
@[expose] def GenNodeLandRootOut {envC : Env} (mC : EnvModel V envC) (g : ClassGen)
    (rd : ClassRead) (K : Nat) (DB : LfpDatum V) (Dc : Nat → LfpDatum V) (mc : Nat → Nat)
    (cvc : Nat → ConstantVal) (ctx : NestCtx) (p : BlockShape) (formerTys : List Expr)
    (ns : List PosTree) (own : Nat → Nat → Nat × Nat) (ψ : Name → Nat) (xs : List V) : Prop :=
  ∀ c, c < K → nlRel envC ctx p formerTys (genCls mC.M ψ g rd DB Dc mc cvc)
      (fun c => g.cls.getD (genClsOf rd c) default) ns xs c 0 → ∀ t j fs,
    t ∈ˢ (nlDb mC DB ns 0).idx (nlψ envC ns ψ 0) (nlFr mC ctx g.nP ns ψ xs 0)
      ((genCls mC.M ψ g rd DB Dc mc cvc).m c) →
    (nlDb mC DB ns 0).HFits (nlψ envC ns ψ 0) (nlFr mC ctx g.nP ns ψ xs 0)
      ((nlDb mC DB ns 0).carrier (nlψ envC ns ψ 0) (nlFr mC ctx g.nP ns ψ xs 0)) t
      ((genCls mC.M ψ g rd DB Dc mc cvc).m c) j fs →
    ∀ q ∈ genIhd mC.M ψ g rd xs c j fs, q.t < K → (∃ bs, FitsS q.tele bs) →
      (genCls mC.M ψ g rd DB Dc mc cvc).Live xs q.t →
      (g.cls.getD (genClsOf rd q.t) default).member = none →
      ∃ b', nlRel envC ctx p formerTys (genCls mC.M ψ g rd DB Dc mc cvc)
          (fun c => g.cls.getD (genClsOf rd c) default) ns xs q.t b' ∧
        ∀ bs, FitsS q.tele bs →
          NodeLands (ns.length + 1) (nlDb mC DB ns) (nlψ envC ns ψ)
            (nlFr mC ctx g.nP ns ψ xs) (nlDp ns) (nodeAdm mC ctx DB g.nP ns ψ xs own) 0
            ((genCls mC.M ψ g rd DB Dc mc cvc).m c) t j fs b'
            ((genCls mC.M ψ g rd DB Dc mc cvc).m q.t)
            ((genCls mC.M ψ g rd DB Dc mc cvc).tupOf q.t (q.is bs)) (q.x bs)

/-! ## The container arm at node `0` -/

/-- **A root node's valuation at a visit's hole tuple `Y`**: the member holes (`[nP, hiAt 0)`)
the block's holes at `Y` (`LfpDatum.holeVal`), every other level as `v` (the node's true
valuation): the frame a member constructor's container field is read at. -/
@[expose] noncomputable def rootVal (ctx : NestCtx) (DB : LfpDatum V) (ψ : Name → Nat)
    (ps : List V) (Y : Nat → V) (v : Nat → V) : Nat → V :=
  fun l => if ctx.nP ≤ l ∧ l < ctx.hiAt 0 then DB.holeVal ψ ps Y (l - ctx.nP) else v l

/-- **The walk's container fields at the root, on values** (the positivity walk's soundness at a
member constructor's container field, `GenWalkDomMem`'s outside counterpart): at a member
class's decoding at the true carrier and an `ih` whose callee class is an outside one, a listed
ROOT entry `b'` (its stack empty: a root of the member constructor's derivation,
`GenMemberForests`) matches the callee class, is live, and at every hole tuple `Y` the
decoding's fields fit at, the key read at the root valuation of `Y` (`rootVal`) fits the
entry's block with the true index sets, and the `ih`'s applied field lies in the entry's carrier
there at the callee's index tuple. -/
@[expose] def GenWalkDomOut {envC : Env} (mC : EnvModel V envC) (g : ClassGen)
    (rd : ClassRead) (K : Nat) (DB : LfpDatum V) (Dc : Nat → LfpDatum V) (mc : Nat → Nat)
    (cvc : Nat → ConstantVal) (ctx : NestCtx) (p : BlockShape) (formerTys : List Expr)
    (ns : List PosTree) (ψ : Name → Nat) (xs : List V) : Prop :=
  ∀ c, c < K → (g.cls.getD (genClsOf rd c) default).member.isSome = true →
    (genCls mC.M ψ g rd DB Dc mc cvc).Live xs c →
  ∀ t, t ∈ˢ DB.idx ψ (xs.take g.nP) ((genCls mC.M ψ g rd DB Dc mc cvc).m c) →
  ∀ j fs, DB.HFits ψ (xs.take g.nP) (DB.carrier ψ (xs.take g.nP)) t
      ((genCls mC.M ψ g rd DB Dc mc cvc).m c) j fs →
  ∀ q ∈ genIhd mC.M ψ g rd xs c j fs, (∃ bs, FitsS q.tele bs) →
    (genCls mC.M ψ g rd DB Dc mc cvc).Live xs q.t →
    (g.cls.getD (genClsOf rd q.t) default).member = none →
    ∃ b', 0 < b' ∧ b' ≤ ns.length ∧ (ns.getD (b' - 1) default).occ = [] ∧
      NodeMajor envC p formerTys ctx (g.cls.getD (genClsOf rd q.t) default)
        (ns.getD (b' - 1) default) ∧
      nlLive mC ctx DB g.nP ns ψ xs b' ∧
      ∀ bs, FitsS q.tele bs →
        ∀ Y, InTupleSpace (DB.w ψ) DB.N (DB.idx ψ (xs.take g.nP)) Y →
          DB.HFits ψ (xs.take g.nP) Y t ((genCls mC.M ψ g rd DB Dc mc cvc).m c) j fs →
          NodeKeyPlaced mC.M ψ (ns.getD (b' - 1) default)
              (rootVal ctx DB ψ (xs.take g.nP) Y (nlVal mC ctx ns ψ xs b')) ∧
            FitsS ((nlDb mC DB ns b').params (nlψ envC ns ψ b'))
              (nlKey mC ns ψ b' (rootVal ctx DB ψ (xs.take g.nP) Y (nlVal mC ctx ns ψ xs b'))) ∧
            (∀ c', c' < (nlDb mC DB ns b').N →
              (nlDb mC DB ns b').idx (nlψ envC ns ψ b')
                  (nlKey mC ns ψ b' (rootVal ctx DB ψ (xs.take g.nP) Y (nlVal mC ctx ns ψ xs b')))
                  c'
                = (nlDb mC DB ns b').idx (nlψ envC ns ψ b') (nlFr mC ctx g.nP ns ψ xs b') c') ∧
            q.x bs ∈ˢ app ((lfpSClause (nlDb mC DB ns b') (nlψ envC ns ψ b')
                ((nlDb mC DB ns b').idx (nlψ envC ns ψ b') (nlFr mC ctx g.nP ns ψ xs b'))).carrier
                (frOf (nlDb mC DB ns b').nP
                  (nlKey mC ns ψ b' (rootVal ctx DB ψ (xs.take g.nP) Y (nlVal mC ctx ns ψ xs b'))))
                ((genCls mC.M ψ g rd DB Dc mc cvc).m q.t))
              ((genCls mC.M ψ g rd DB Dc mc cvc).tupOf q.t (q.is bs))

/-- A family of the tuple space never takes the point at a fitting index list. -/
theorem holeBody_ne_pt {DB : LfpDatum V} {ψ : Name → Nat} {ps : List V} {X : Nat → V}
    (hX : InTupleSpace (DB.w ψ) DB.N (DB.idx ψ ps) X) {m : Nat} (hm : m < DB.N) :
    ∀ vs, FitsS (DB.ids m ψ ps) vs → app (X m) (ptAt (DB.u m ψ) (mkTower vs)) ≠ pt :=
  fun _ hvs => IsTy.ne_pt (IsTy_of_mem_strictU (famSpace_app (hX m hm) (ptAt_mkTower_mem hvs)))

/-- **A root valuation of a visit's hole tuple is admissible at the root's kid** (`AdmVal` at
an entry with an empty stack, the visit's hypotheses extended by node `0`'s tuple `Y`): every
member hole's designated owner is node `0` at the member (`hown`), whose tuple holds the hole's
elements at a fitting index list, and off a fit the hole's value is the true one's (both
abstractions over the member's index telescope, `appList_lamTele_nofit`). -/
theorem admValS_root {envC : Env} {mC : EnvModel V envC} {ctx : NestCtx} {DB : LfpDatum V}
    {nP : Nat} {ns : List PosTree} {own : Nat → Nat → Nat × Nat} {ψ : Name → Nat} {xs : List V}
    {b' : Nat} (h0 : 0 < b') (hb : b' ≤ ns.length) (hocc : (ns.getD (b' - 1) default).occ = [])
    (hown : ∀ b l, l < ctx.hiAt 0 → own b l = (0, l - ctx.nP))
    (htrue : ∀ m, m < ctx.names.length →
      nodeVal mC.M ψ ctx [] xs (ctx.nP + m) = DB.holeVal ψ (xs.take nP) (DB.carrier ψ (xs.take nP)) m)
    (hnI : ∀ m, m < ctx.names.length → ctx.nIdxs.getD m 0 = DB.nIdx m)
    (hkN : ctx.names.length ≤ DB.N)
    (hl0 : nlLive mC ctx DB nP ns ψ xs 0)
    {G : V} {Y : Nat → V}
    (hY : InTupleSpace (DB.w ψ) DB.N (DB.idx ψ (xs.take nP)) Y)
    (hty : NodeKeyPlaced mC.M ψ (ns.getD (b' - 1) default)
      (rootVal ctx DB ψ (xs.take nP) Y (nlVal mC ctx ns ψ xs b'))) :
    AdmVal mC ctx DB nP ns ψ xs own b'
      (addOwn G 0 DB.N (DB.idx ψ (xs.take nP)) Y)
      (rootVal ctx DB ψ (xs.take nP) Y (nlVal mC ctx ns ψ xs b')) where
  agree l hl := by
    unfold rootVal
    rw [ite_eq_right]
    intro h
    exact hl ⟨h.1, by rw [hocc]; exact h.2⟩
  ty := hty
  hole l hl is hlen y hy := by
    have hl' : ctx.nP ≤ l ∧ l < ctx.hiAt 0 := by
      have := hl.2; rw [hocc] at this; exact ⟨hl.1, this⟩
    obtain ⟨m, rfl⟩ : ∃ m, l = ctx.nP + m := ⟨l - ctx.nP, by omega⟩
    have hm : m < ctx.names.length := by have := hl'.2; simp only [NestCtx.hiAt] at this; omega
    have hmN : m < DB.N := Nat.lt_of_lt_of_le hm hkN
    have hsub : ctx.nP + m - ctx.nP = m := by omega
    have hσ : rootVal ctx DB ψ (xs.take nP) Y (nlVal mC ctx ns ψ xs b') (ctx.nP + m)
        = DB.holeVal ψ (xs.take nP) Y m := by
      unfold rootVal; rw [ite_eq_left hl', hsub]
    have hv : nlVal mC ctx ns ψ xs b' (ctx.nP + m)
        = DB.holeVal ψ (xs.take nP) (DB.carrier ψ (xs.take nP)) m := by
      unfold nlVal; rw [hocc]; exact htrue m hm
    have hlen' : is.length = DB.nIdx m := by
      rw [hlen]; unfold nlArity; rw [ite_eq_left hl'.2, hsub]; exact hnI m hm
    have hwn : (ctx.nP + m) < ctx.hiAt 0 := hl'.2
    rw [hσ] at hy
    rw [hv]
    by_cases hfit : FitsS (DB.ids m ψ (xs.take nP)) is
    · rw [LfpDatum.holeVal_app hfit] at hy
      refine ⟨fun o c ho => ?_, fun hno => absurd ⟨0, m, ?_⟩ hno⟩
      · obtain ⟨ho1, -⟩ := ho
        rw [hown b' _ hwn, hsub] at ho1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj ho1
        rw [nlDbS_zero, nlψS_zero]
        exact mem_addOwn_nenc.mpr (Or.inr ⟨rfl, hmN, ptAt_mkTower_mem hfit, hy⟩)
      · refine ⟨by rw [hown b' _ hwn, hsub], Nat.succ_pos _, nlDp_zero_lt h0 hb, hl0, ?_, ?_, ?_⟩
        · rw [nlDbS_zero]; exact hmN
        · rw [nlDbS_zero, nlψS_zero, nlFrS_zero]; exact hfit
        · rw [nlDbS_zero, nlψS_zero, nlFrS_zero, hv, LfpDatum.holeVal_app hfit]
    · refine ⟨fun o c ho => ?_, fun _ => ?_⟩
      · obtain ⟨ho1, -, -, -, -, hof, -⟩ := ho
        rw [hown b' _ hwn, hsub] at ho1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj ho1
        rw [nlDbS_zero, nlψS_zero, nlFrS_zero] at hof
        exact absurd hof hfit
      · have hC : InTupleSpace (DB.w ψ) DB.N (DB.idx ψ (xs.take nP))
            (DB.carrier ψ (xs.take nP)) := lfpTuple_mem _ _ _ _
        unfold LfpDatum.holeVal at hy ⊢
        rw [appList_lamTele_nofit _ (holeBody_ne_pt hC hmN)
          (holeBody_ne_pt hY hmN) hlen' hfit]
        exact hy

/-- **THE CONTAINER ARM AT NODE `0`** (`GenNodeLandRootOut`): from the walk's container fields
at the root (`GenWalkDomOut`: the listed root entry, its liveness, the key's fit and the field
in its carrier at the root valuation of the visit's tuple), the owner map's member clause
(`hown`), the members' true values (`htrue`: the hole's true value is the block's carrier as a
family over the member's indices) and arities.  The deeper arm of `NodeLands`: the root entry is
deeper than node `0`, admissible at the root valuation of `Y` with node `0`'s tuple added
(`admValS_root`). -/
theorem genNodeLandRootOutS_of {envC : Env} {mC : EnvModel V envC} {g : ClassGen}
    {rd : ClassRead} {K : Nat} {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal} {ctx : NestCtx} {p : BlockShape} {formerTys : List Expr}
    {ns : List PosTree} {own : Nat → Nat → Nat × Nat} {ψ : Name → Nat} {xs : List V}
    (hown : ∀ b l, l < ctx.hiAt 0 → own b l = (0, l - ctx.nP))
    (htrue : ∀ m, m < ctx.names.length →
      nodeVal mC.M ψ ctx [] xs (ctx.nP + m)
        = DB.holeVal ψ (xs.take g.nP) (DB.carrier ψ (xs.take g.nP)) m)
    (hnI : ∀ m, m < ctx.names.length → ctx.nIdxs.getD m 0 = DB.nIdx m)
    (hkN : ctx.names.length ≤ DB.N)
    (hW : GenWalkDomOut mC g rd K DB Dc mc cvc ctx p formerTys ns ψ xs) :
    GenNodeLandRootOut mC g rd K DB Dc mc cvc ctx p formerTys ns own ψ xs := by
  intro c hc hR t j fs ht hf q hq _ hex hlq hmq
  obtain ⟨hl, hRb⟩ := hR
  have hcm : (g.cls.getD (genClsOf rd c) default).member.isSome = true := by
    rcases hRb with ⟨hm, -⟩ | ⟨h0, -⟩
    · exact hm
    · exact absurd h0 (Nat.lt_irrefl 0)
  rw [nlDbS_zero, nlψS_zero, nlFrS_zero] at ht hf
  obtain ⟨b', h0, hb, hocc, hNM, hlive, hY⟩ := hW c hc hcm hl t ht j fs hf q hq hex hlq hmq
  refine ⟨b', ⟨hlq, Or.inr ⟨h0, hb, hNM⟩⟩, fun bs hbs G ρ hA Y hYs hfY => Or.inr (Or.inr ?_)⟩
  rw [hA.2.1 rfl] at hfY
  rw [nlDbS_zero, nlψS_zero, nlFrS_zero] at hYs hfY
  obtain ⟨hty, hfit, hidx, hx⟩ := hY bs hbs Y hYs hfY
  refine ⟨nlDp_zero_lt h0 hb, by omega,
    nlKey mC ns ψ b' (rootVal ctx DB ψ (xs.take g.nP) Y (nlVal mC ctx ns ψ xs b')),
    ⟨hlive, fun h => absurd h (Nat.pos_iff_ne_zero.mp h0), fun _ => ⟨_, ?_, rfl, hfit, hidx⟩⟩, hx⟩
  rw [nlDbS_zero, nlψS_zero, nlFrS_zero]
  exact admValS_root h0 hb hocc hown htrue hnI hkN hA.1 hYs hty

/-- **The derived-node arm**: every call of a decoding at a derived node `b > 0` (an outside
class's) lands at a node related to the callee class — the own group (`b' = b`), an enclosing
owner (`G`) or a kid (deeper). -/
@[expose] def GenNodeLandDer {envC : Env} (mC : EnvModel V envC) (g : ClassGen)
    (rd : ClassRead) (K : Nat) (DB : LfpDatum V) (Dc : Nat → LfpDatum V) (mc : Nat → Nat)
    (cvc : Nat → ConstantVal) (ctx : NestCtx) (p : BlockShape) (formerTys : List Expr)
    (ns : List PosTree) (own : Nat → Nat → Nat × Nat) (ψ : Name → Nat) (xs : List V) : Prop :=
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
      ∃ b', nlRel envC ctx p formerTys (genCls mC.M ψ g rd DB Dc mc cvc)
          (fun c => g.cls.getD (genClsOf rd c) default) ns xs q.t b' ∧
        ∀ bs, FitsS q.tele bs →
          (genCls mC.M ψ g rd DB Dc mc cvc).tupOf q.t (q.is bs) ∈ˢ
            (genCls mC.M ψ g rd DB Dc mc cvc).Is xs q.t →
          NodeLands (ns.length + 1) (nlDb mC DB ns) (nlψ envC ns ψ)
            (nlFr mC ctx g.nP ns ψ xs) (nlDp ns) (nodeAdm mC ctx DB g.nP ns ψ xs own) b
            ((genCls mC.M ψ g rd DB Dc mc cvc).m c) t j fs b'
            ((genCls mC.M ψ g rd DB Dc mc cvc).m q.t)
            ((genCls mC.M ψ g rd DB Dc mc cvc).tupOf q.t (q.is bs)) (q.x bs)

/-- **The rest from its two arms.** -/
theorem genNodeFieldLandRestS_of {envC : Env} {mC : EnvModel V envC} {g : ClassGen}
    {rd : ClassRead} {K : Nat} {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal} {ctx : NestCtx} {p : BlockShape} {formerTys : List Expr}
    {ns : List PosTree} {own : Nat → Nat → Nat × Nat} {ψ : Name → Nat} {xs : List V}
    (h0 : GenNodeLandRootOut mC g rd K DB Dc mc cvc ctx p formerTys ns own ψ xs)
    (hd : GenNodeLandDer mC g rd K DB Dc mc cvc ctx p formerTys ns own ψ xs) :
    GenNodeFieldLandRest mC g rd K DB Dc mc cvc ctx p formerTys ns own ψ xs := by
  intro c b hc hR t j fs ht hf q hq hqt ⟨bs₀, hbs₀, hIs₀⟩ hlq hout
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · obtain ⟨b', hR', hL⟩ := h0 c hc hR t j fs ht hf q hq hqt ⟨bs₀, hbs₀⟩ hlq (hout rfl)
    exact ⟨b', hR', fun bs hbs _ => hL bs hbs⟩
  · exact hd c b hc hb hR t j fs ht hf q hq hqt ⟨bs₀, hbs₀, hIs₀⟩ hlq

/-- **The walk's fields land, from the own-group arm at node `0` and the rest.** -/
theorem genNodeFieldLandS_of_rest {envC : Env} {mC : EnvModel V envC} {g : ClassGen}
    {rd : ClassRead} {K : Nat} {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal} {ctx : NestCtx} {p : BlockShape} {formerTys : List Expr}
    {ns : List PosTree} {own : Nat → Nat → Nat × Nat} {ψ : Name → Nat} {xs : List V}
    (hC : (genCls mC.M ψ g rd DB Dc mc cvc).Ok mC.M K)
    (hxs : FitsS (openTele mC.M ψ ρ₀ σ₀ 0 g.pre) xs)
    (hW : GenWalkDomMem mC g rd K DB Dc mc cvc)
    (hrun : ∀ c, c < K → ∀ j, j < (genCls mC.M ψ g rd DB Dc mc cvc).nCt c →
      GenRuleRun g rd K c j)
    (hnF : ∀ c, c < K → (g.cls.getD (genClsOf rd c) default).member.isSome = true →
      ∀ j, j < (genCls mC.M ψ g rd DB Dc mc cvc).nCt c →
        (genCtorAt g rd c j).nF = DB.nF ((genCls mC.M ψ g rd DB Dc mc cvc).m c) j)
    (hrest : GenNodeFieldLandRest mC g rd K DB Dc mc cvc ctx p formerTys ns own ψ xs) :
    GenNodeFieldLand mC g rd K DB Dc mc cvc ctx p formerTys ns own ψ xs := by
  intro c b hc hR t j fs ht hf q hq hqt ⟨bs₀, hbs₀, hIs₀⟩
  have hlq : (genCls mC.M ψ g rd DB Dc mc cvc).Live xs q.t := TgtCls.live_of_mem_Is hIs₀
  by_cases hown : b = 0 ∧ (g.cls.getD (genClsOf rd q.t) default).member.isSome = true
  · obtain ⟨rfl, hmq⟩ := hown
    refine ⟨0, (genNodeLand_rootOwn (own := own) hC hxs hW hrun hnF hc hR ht hq hbs₀ hlq hmq).1,
      fun bs hbs _ => ?_⟩
    exact (genNodeLand_rootOwn (own := own) hC hxs hW hrun hnF hc hR ht hq hbs hlq hmq).2
  · refine hrest c b hc hR t j fs ht hf q hq hqt ⟨bs₀, hbs₀, hIs₀⟩ hlq fun hb => ?_
    cases hm : (g.cls.getD (genClsOf rd q.t) default).member with
    | none => rfl
    | some _ => exact absurd ⟨hb, by rw [hm]; rfl⟩ hown

/-- **The walk's fields land at the block situation of `GenOpen`, from the rest**: the
own-group arm's premises from the run. -/
theorem genNodeFieldLandS_run {env env₁ : Env} {p p₁ : BlockShape} {isRec : Bool}
    {sortsss : List (List (List Level))} {kinds : List (List (List NestFieldKind))}
    {nfs : List (List Expr)} {pos : NestState} {isorts : List (List Level)}
    {nb : Bool} {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
    (m : EnvModel V env) (hoff : OffBase env m.M) (hcov : LfpCover m []) (hN : NatFacts env)
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    (hClps : ∀ c ∈ p.allCtors, c.1.levelParams = p.lps)
    (hresM : ∀ ms ∈ p.members, ConLeche.reservedBasisNames.contains ms.cvT.name = false)
    (hnd : p.memberNames.Nodup)
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss)
    (hPos : ConLeche.PositivityRun (pureOps .verified) env₁ env₁.find? p₁ kinds nfs pos)
    (mC : EnvModel V (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁))
    (hagC : AgreeOn env m.M mC.M)
    (R : GenRecRun .verified (mkFEnv env₁) env₁
      (mkFEnv (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) p₁ nb pos block out)
    {Dc : Nat → LfpDatum V} {mc : Nat → Nat} {cvc : Nat → ConstantVal}
    (hC : ∀ ψ, (genCls mC.M ψ R.g R.rd (BlockData.ofRun m.M p₁ isorts).toLfp Dc mc
      cvc).Ok mC.M out.length)
    (hg : ConLeche.ClassGenScoped R.g)
    (L : GenBlockLink mC R.g R.rd out.length (BlockData.ofRun m.M p₁ isorts).toLfp)
    (O : GenOutLink mC R.g R.rd out.length (BlockData.ofRun m.M p₁ isorts).toLfp Dc mc cvc)
    (hM : GenMemCtors (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) R.g R.rd out.length
      (BlockData.ofRun m.M p₁ isorts).toLfp)
    (hmaj : GenMajNames R.g) {ctx : NestCtx} {pB : BlockShape} {formerTys : List Expr}
    {ns : List PosTree} {own : Nat → Nat → Nat × Nat} {ψ : Name → Nat} {xs : List V}
    (hxs : FitsS (openTele mC.M ψ ρ₀ σ₀ 0 R.g.pre) xs)
    (hrest : GenNodeFieldLandRest mC R.g R.rd out.length (BlockData.ofRun m.M p₁ isorts).toLfp
      Dc mc cvc ctx pB formerTys ns own ψ xs) :
    GenNodeFieldLand mC R.g R.rd out.length (BlockData.ofRun m.M p₁ isorts).toLfp Dc mc cvc
      ctx pB formerTys ns own ψ xs := by
  have hnd' := genCtorNamesS_of R hmaj
  have hW := genWalkDomMemS_of (isorts := isorts) m hoff hcov hInd hAt hlps hClps hresM hnd
    hCtors hPos mC hagC R
    (genWalkSynS_run m hoff hcov hN hInd hAt hlps hClps hresM hnd hCtors hPos mC R) Dc mc cvc
  exact genNodeFieldLandS_of_rest (hC ψ) hxs hW
    (fun c hc j hj => genRuleRunS_of_run R hnd' hc (genRun_nCtS R mC hM O ψ c hc j hj)
      (genRun_idxLen R mC.wf hg hnd' c hc j (genRun_nCtS R mC hM O ψ c hc j hj)))
    (fun c hc hcm j hj => genRun_nF_member R mC L hM O ψ hc hcm hj) hrest

end ConLeche.Model
