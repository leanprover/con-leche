module

public import ConLeche.Model.Inductives.GenRecAssembly
public import ConLeche.Model.Inductives.TargetNodePres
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
on values (`GenClassInd`).  At a block whose classes are all members it is proved from the
clause's carrier induction (`TgtCls.classInd_single`, `GenClsSem.lean`).

`GenClassInd` is famKit's `hind` (`GenFam.Good`'s last conjunct) at every level assignment
`ψ` and every prefix spine fitting the generated prefix: the induction over the majors of the
run's classes (`genCls`, at the constructors' model `Mc`) along the family's generated calls
(`GenFam.call` of `genFamOf`, i.e. `genCall` of `genIhd`).

`genClassIndS_of_pres` reduces it to a NODE PRESENTATION per level assignment and fitting prefix
(`GenNodePres`: a `TgtNodePres` of the run's classes and generated calls covering every live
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
* the DYNAMIC part (old `TargetNodeDynOf`): the admissible frames `nodeAdm` with `hAdm`, `top`
  by construction and `trans` from the derived nodes' monotonicity (`NodeMonoTy`);
* the CALLS (old `GenNodeCalls.genNodeCalls`, `TargetNodeCalls`): every generated call lands
  (`NodeLands`) at a node related to its callee's class — K.53′ node agreement at the node's
  own table entry, the walk side's `callWalkSyn`/`fieldCall_core`.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche.SetTheory (nenc nenc_inj tagged_inj sfst ssnd sigmaPairs mem_sigmaPairs
  image mem_image)
open ConLeche (Env Expr Name ConstantVal ClassGen ClassRead NestCtx PosTree BlockShape TargetMajor ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

private noncomputable def finUnionS : Nat → (Nat → V) → V
  | 0, _ => empty
  | n + 1, f => binUnion (finUnionS n f) (f n)

private theorem mem_finUnionS {n : Nat} {f : Nat → V} {u : V} :
    u ∈ˢ finUnionS n f ↔ ∃ i, i < n ∧ u ∈ˢ f i := by
  induction n with
  | zero => exact ⟨fun h => absurd h (not_mem_empty u), fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    unfold finUnionS
    rw [mem_binUnion, ih]
    constructor
    · rintro (⟨i, hi, hmem⟩ | hmem)
      · exact ⟨i, Nat.lt_succ_of_lt hi, hmem⟩
      · exact ⟨n, Nat.lt_succ_self n, hmem⟩
    · rintro ⟨i, hi, hmem⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact Or.inl ⟨i, hlt, hmem⟩
      · exact Or.inr hmem

private noncomputable def nencSet (b m : Nat) (Is Cr : V) : V :=
  image (fun p => nenc b m (sfst p) (ssnd p)) (sigmaPairs Is (fun t => app Cr t))
    (by fo_def)

private theorem mem_nencSet {b m : Nat} {Is Cr u : V} :
    u ∈ˢ nencSet b m Is Cr ↔ ∃ t y, t ∈ˢ Is ∧ y ∈ˢ app Cr t ∧ u = nenc b m t y := by
  unfold nencSet
  rw [mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨t, ht, y, hy, rfl⟩ := mem_sigmaPairs.mp hp
    exact ⟨t, y, ht, hy, by simp [sfst_kpair, ssnd_kpair]⟩
  · rintro ⟨t, y, ht, hy, rfl⟩
    exact ⟨kpair t y, mem_sigmaPairs.mpr ⟨t, ht, y, hy, rfl⟩, by simp [sfst_kpair, ssnd_kpair]⟩

private theorem hasSep_ihPiece (C : TgtCls V) (xs : List V) (b' : Nat) (q : GenIh V) (S : V) :
    HasSep S fun u => ∃ bs, FitsS q.tele bs ∧ C.tupOf q.t (q.is bs) ∈ˢ C.Is xs q.t ∧
      u = nenc b' (C.m q.t) (C.tupOf q.t (q.is bs)) (q.x bs) := by
  refine hasSep_of_defPred ?_
  refine ConLeche.SetTheory.Tower.DefRel.exists_fitsS_and
    (ConLeche.SetTheory.Tower.DefTeleS.genIh_tele q) fun m E L hE hL => ?_
  have h1 : DefRel m fun w => C.tupOf q.t (q.is (L w)) ∈ˢ C.Is xs q.t :=
    DefRel.mem_apply (DefFun.tgtCls_tupOf_apply C q.t (DefList.genIh_is q hL)) (DefFun.const _)
  have h2 : DefRel m fun w => E w 0 = nenc b' (C.m q.t) (C.tupOf q.t (q.is (L w))) (q.x (L w)) :=
    DefRel.eq_apply (hE 0) (DefFun.nenc_apply b' (C.m q.t)
      (DefFun.tgtCls_tupOf_apply C q.t (DefList.genIh_is q hL)) (DefFun.genIh_x q hL))
  exact h1.and h2

/-- **The class induction at the generated calls, on values** — the premise the old node route
(`genClassInd`) discharged: at every level assignment `ψ` and every prefix spine `xs` fitting
the generated prefix `g.pre` (read in `Mc` at `ψ`), the run's classes satisfy famKit's
induction along the generated family's calls. -/
@[expose] def GenClassInd (Mc : Name → List Nat → V) (g : ClassGen) (rd : ClassRead) (K : Nat)
    (tys : Nat → Expr) (DB : LfpDatum V) (Dc : Nat → LfpDatum V) (mc : Nat → Nat)
    (cvc : Nat → ConstantVal) (hC : ∀ ψ, (genCls Mc ψ g rd DB Dc mc cvc).Ok Mc K)
    (hCdef : ∀ ψ, (genCls Mc ψ g rd DB Dc mc cvc).Def g.pre.length K) : Prop :=
  ∀ (ψ : Name → Nat) (xs : List V), FitsS (openTele Mc ψ ρ₀ σ₀ 0 g.pre) xs →
    (genCls Mc ψ g rd DB Dc mc cvc).ClassInd K
      ((genFamOf Mc g rd K tys ψ (genCls Mc ψ g rd DB Dc mc cvc) (hC ψ) (hCdef ψ)).call xs) xs

/-- **A node presentation of the run's classes at every fitting prefix** (see the module
docstring): the premise the node route discharges. -/
@[expose] def GenNodePres (Mc : Name → List Nat → V) (g : ClassGen) (rd : ClassRead) (K : Nat)
    (tys : Nat → Expr) (DB : LfpDatum V) (Dc : Nat → LfpDatum V) (mc : Nat → Nat)
    (cvc : Nat → ConstantVal) (hC : ∀ ψ, (genCls Mc ψ g rd DB Dc mc cvc).Ok Mc K)
    (hCdef : ∀ ψ, (genCls Mc ψ g rd DB Dc mc cvc).Def g.pre.length K) : Prop :=
  ∀ (ψ : Name → Nat) (xs : List V), FitsS (openTele Mc ψ ρ₀ σ₀ 0 g.pre) xs →
    ∃ P : TgtNodePres (genCls Mc ψ g rd DB Dc mc cvc) Mc K xs
      ((genFamOf Mc g rd K tys ψ (genCls Mc ψ g rd DB Dc mc cvc) (hC ψ) (hCdef ψ)).call xs),
      TgtNodeHex P

/-- **The class induction at the generated calls from node presentations** (`genClassInd` on
values: `classInd_of_pres` at every fitting prefix). -/
theorem genClassIndS_of_pres {Mc : Name → List Nat → V} {g : ClassGen} {rd : ClassRead} {K : Nat}
    {tys : Nat → Expr} {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal} {hC : ∀ ψ, (genCls Mc ψ g rd DB Dc mc cvc).Ok Mc K}
    {hCdef : ∀ ψ, (genCls Mc ψ g rd DB Dc mc cvc).Def g.pre.length K}
    (h : GenNodePres Mc g rd K tys DB Dc mc cvc hC hCdef) :
    GenClassInd Mc g rd K tys DB Dc mc cvc hC hCdef := fun ψ xs hxs => by
  obtain ⟨P, hex⟩ := h ψ xs hxs
  exact classInd_of_pres P hex

/-- **The generated stage's node lists** (the static premise of `genNodePresS_of_list`): at every
level assignment and fitting prefix, a positivity context `ctx`, the block shape and formers the
class match reads, and a node list `ns` with its node facts, its DYNAMIC part at the generated
calls (`TgtNodeDyn`: admissible frames, `hAdm`/`top`/`trans`, the calls landing), the frame tie
(`NodeFrameTie`: the class match's defeq soundness) and the coverage of the live outside classes
(`NodeListCover`). -/
@[expose] def GenNodeList {envC : Env} (mC : EnvModel V envC) (g : ClassGen) (rd : ClassRead)
    (K : Nat) (tys : Nat → Expr) (DB : LfpDatum V) (Dc : Nat → LfpDatum V) (mc : Nat → Nat)
    (cvc : Nat → ConstantVal) (hC : ∀ ψ, (genCls mC.M ψ g rd DB Dc mc cvc).Ok mC.M K)
    (hCdef : ∀ ψ, (genCls mC.M ψ g rd DB Dc mc cvc).Def g.pre.length K) : Prop :=
  ∀ (ψ : Name → Nat) (xs : List V), FitsS (openTele mC.M ψ ρ₀ σ₀ 0 g.pre) xs →
    ∃ (ctx : NestCtx) (p : BlockShape) (formerTys : List Expr) (ns : List PosTree),
      NodeListFacts mC ctx ns ∧
      Nonempty (TgtNodeDyn mC ctx p formerTys (genCls mC.M ψ g rd DB Dc mc cvc)
        (fun c => g.cls.getD (genClsOf rd c) default) DB g.nP K ns ψ xs
        ((genFamOf mC.M g rd K tys ψ (genCls mC.M ψ g rd DB Dc mc cvc) (hC ψ) (hCdef ψ)).call xs)) ∧
      NodeFrameTie envC mC ctx p formerTys (genCls mC.M ψ g rd DB Dc mc cvc)
        (fun c => g.cls.getD (genClsOf rd c) default) ns ψ xs K ∧
      NodeListCover envC ctx p formerTys (genCls mC.M ψ g rd DB Dc mc cvc)
        (fun c => g.cls.getD (genClsOf rd c) default) ns xs K

/-- **The generated calls' landing at a node list** (the hoisted per-`ih` form): at a related
`(class, node)` pair and a decoding at the true carrier, every generated `ih` whose callee is in
the family and has some fitting call into the callee's class lands (`NodeLands`) at ONE node `b'`
related to its callee class across all fits of its telescope. -/
@[expose] def GenNodeCalls {envC : Env} (mC : EnvModel V envC) (g : ClassGen) (rd : ClassRead)
    (K : Nat) (tys : Nat → Expr) (DB : LfpDatum V) (Dc : Nat → LfpDatum V) (mc : Nat → Nat)
    (cvc : Nat → ConstantVal) (hC : ∀ ψ, (genCls mC.M ψ g rd DB Dc mc cvc).Ok mC.M K)
    (hCdef : ∀ ψ, (genCls mC.M ψ g rd DB Dc mc cvc).Def g.pre.length K)
    (ctx : NestCtx) (p : BlockShape) (formerTys : List Expr) (ns : List PosTree)
    (own : Nat → Nat → Nat × Nat) (ψ : Name → Nat) (xs : List V) : Prop :=
  let _ := tys; let _ := hC; let _ := hCdef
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

/-- **The node lists from the calls' landing and the nodes' monotonicity**: `GenNodeList` with
its dynamic part at the admissible frames `nodeAdm` (`tgtNodeDynS_of_calls`), constructing the
node predecessor set `pred` from the hoisted per-`ih` landings via `finUnionS` and `sep` over
`nencSet`. -/
theorem genNodeListS_of_calls {envC : Env} {mC : EnvModel V envC} {g : ClassGen}
    {rd : ClassRead} {K : Nat} {tys : Nat → Expr} {DB : LfpDatum V} {Dc : Nat → LfpDatum V}
    {mc : Nat → Nat} {cvc : Nat → ConstantVal}
    {hC : ∀ ψ, (genCls mC.M ψ g rd DB Dc mc cvc).Ok mC.M K}
    {hCdef : ∀ ψ, (genCls mC.M ψ g rd DB Dc mc cvc).Def g.pre.length K}
    {ex : List Name} (hcov : LfpCover mC ex) (hDB : DB ∈ mC.lfpBlocks)
    (hcls : ∀ c, c < K → (g.cls.getD (genClsOf rd c) default).member = none →
      TgtOutCls mC (g.cls.getD (genClsOf rd c) default) (Dc c) (mc c) (cvc c))
    (hsel : ∀ c, c < K → (g.cls.getD (genClsOf rd c) default).member = none →
      Dc c = lfpSel mC DB (g.cls.getD (genClsOf rd c) default).ind)
    (h : ∀ (ψ : Name → Nat) (xs : List V), FitsS (openTele mC.M ψ ρ₀ σ₀ 0 g.pre) xs →
      ∃ (ctx : NestCtx) (p : BlockShape) (formerTys : List Expr) (ns : List PosTree)
        (own : Nat → Nat → Nat × Nat),
        NodeListFacts mC ctx ns ∧
        (∀ b, 0 < b → b < ns.length + 1 → nlLive mC ctx DB g.nP ns ψ xs b →
          NodeMonoTy mC ctx DB g.nP ns ψ xs b) ∧
        (∀ b, 0 < b → b < ns.length + 1 → nlLive mC ctx DB g.nP ns ψ xs b →
          NodeKeyPlaced mC.M ψ (ns.getD (b - 1) default) (nlVal mC ctx ns ψ xs b)) ∧
        GenNodeCalls mC g rd K tys DB Dc mc cvc hC hCdef ctx p formerTys ns own ψ xs ∧
        NodeFrameTie envC mC ctx p formerTys (genCls mC.M ψ g rd DB Dc mc cvc)
          (fun c => g.cls.getD (genClsOf rd c) default) ns ψ xs K ∧
        NodeListCover envC ctx p formerTys (genCls mC.M ψ g rd DB Dc mc cvc)
          (fun c => g.cls.getD (genClsOf rd c) default) ns xs K) :
    GenNodeList mC g rd K tys DB Dc mc cvc hC hCdef := fun ψ xs hxs => by
  classical
  obtain ⟨ctx, p, formerTys, ns, own, hF, hmono, htv, hcalls, hfrT, hcover⟩ := h ψ xs hxs
  let C := genCls mC.M ψ g rd DB Dc mc cvc
  let Mj := fun c => g.cls.getD (genClsOf rd c) default
  let pred : ConLeche.SetTheory.NDec V → V := fun e =>
    finUnionS K fun c =>
      finUnionS (genIhd mC.M ψ g rd xs c e.j e.fs).length fun l =>
        if hcond : ∃ (hc : c < K) (hl : l < (genIhd mC.M ψ g rd xs c e.j e.fs).length),
            nlRel envC ctx p formerTys C Mj ns xs c e.cls ∧
            C.m c = e.c ∧
            e.t ∈ˢ (nlDb mC DB ns e.cls).idx (nlψ envC ns ψ e.cls)
              (nlFr mC ctx g.nP ns ψ xs e.cls) (C.m c) ∧
            (nlDb mC DB ns e.cls).HFits (nlψ envC ns ψ e.cls)
              (nlFr mC ctx g.nP ns ψ xs e.cls)
              ((nlDb mC DB ns e.cls).carrier (nlψ envC ns ψ e.cls)
                (nlFr mC ctx g.nP ns ψ xs e.cls))
              e.t (C.m c) e.j e.fs ∧
            let q := (genIhd mC.M ψ g rd xs c e.j e.fs)[l]'hl
            q.t < K ∧ (∃ bs, FitsS q.tele bs ∧ C.tupOf q.t (q.is bs) ∈ˢ C.Is xs q.t) then
          let hc := hcond.1
          let hl := hcond.2.1
          let hR := hcond.2.2.1
          let ht := hcond.2.2.2.2.1
          let hf := hcond.2.2.2.2.2.1
          let q := (genIhd mC.M ψ g rd xs c e.j e.fs)[l]'hl
          let hqt := hcond.2.2.2.2.2.2.1
          let hex := hcond.2.2.2.2.2.2.2
          let b' := Classical.choose (hcalls c e.cls hc hR e.t e.j e.fs ht hf q
            (List.getElem_mem hl) hqt hex)
          sep (nencSet b' (C.m q.t) (C.Is xs q.t) (C.Cr xs q.t))
            (fun u => ∃ bs, FitsS q.tele bs ∧ C.tupOf q.t (q.is bs) ∈ˢ C.Is xs q.t ∧
              u = nenc b' (C.m q.t) (C.tupOf q.t (q.is bs)) (q.x bs))
            (hasSep_ihPiece C xs b' q _)
        else empty
  have hpred : ∀ b, b < ns.length + 1 → ∀ c t j fs, ∀ u, u ∈ˢ pred ⟨b, c, t, j, fs⟩ →
      ∃ b' m' t' y, b' < ns.length + 1 ∧ m' < (nlDb mC DB ns b').N ∧
        nlLive mC ctx DB g.nP ns ψ xs b' ∧
        t' ∈ˢ (nlDb mC DB ns b').idx (nlψ envC ns ψ b') (nlFr mC ctx g.nP ns ψ xs b') m' ∧
        u = nenc b' m' t' y ∧
        NodeLands (ns.length + 1) (nlDb mC DB ns) (nlψ envC ns ψ)
          (nlFr mC ctx g.nP ns ψ xs) (nlDp ns) (nodeAdm mC ctx DB g.nP ns ψ xs own) b c t j fs b' m' t' y := by
    intro b _ m_e t j fs u hu
    dsimp only [pred] at hu
    obtain ⟨c, -, hu1⟩ := mem_finUnionS.mp hu
    obtain ⟨l, -, hu2⟩ := mem_finUnionS.mp hu1
    split at hu2
    · rename_i hcond
      obtain ⟨hc, hl, hR, hm_eq, ht, hf, hqt, hex⟩ := hcond
      let q := (genIhd mC.M ψ g rd xs c j fs)[l]'hl
      let b' := Classical.choose (hcalls c b hc hR t j fs ht hf q (List.getElem_mem hl) hqt hex)
      obtain ⟨hR', hL⟩ := Classical.choose_spec
        (hcalls c b hc hR t j fs ht hf q (List.getElem_mem hl) hqt hex)
      obtain ⟨hun, bs, hbs, htis, hueq⟩ := mem_sep.mp hu2
      obtain ⟨t₀, y₀, ht₀, -, hne⟩ := mem_nencSet.mp hun
      obtain ⟨_, _, rfl, rfl⟩ := nenc_inj (hne.symm.trans hueq)
      have hb' : b' < ns.length + 1 := by
        obtain ⟨-, ⟨-, h0⟩ | ⟨-, hbl, -⟩⟩ := hR'
        · dsimp only [b']; rw [h0]; exact Nat.zero_lt_succ _
        · omega
      have htie := nlRelS_tie
        (memTgt := fun c => ((g.cls.getD (genClsOf rd c) default).member).getD 0)
        (G := fun _ _ => True) hcov hF hcls hsel hfrT hqt hR'
      have hmN : C.m q.t < (nlDb mC DB ns b').N := by
        rw [← htie.1]; exact (hC ψ).lt_N hqt
      have hlive' : nlLive mC ctx DB g.nP ns ψ xs b' := by
        unfold nlLive
        rw [← htie.1, ← htie.2.1, ← htie.2.2]
        exact hR'.1.2
      have ht' : C.tupOf q.t (q.is bs) ∈ˢ
          (nlDb mC DB ns b').idx (nlψ envC ns ψ b') (nlFr mC ctx g.nP ns ψ xs b') (C.m q.t) := by
        have ht₀' : C.tupOf q.t (q.is bs) ∈ˢ
            ((C.D q.t).idx (C.ψ q.t) (C.ps q.t xs) (C.m q.t)) := by
          rw [← TgtCls.Is_of hR'.1]; exact ht₀
        dsimp only [C, genCls, b', q] at htie ht₀' ⊢
        rw [← htie.1, ← htie.2.1, ← htie.2.2]
        exact ht₀'
      refine ⟨b', C.m q.t, C.tupOf q.t (q.is bs), q.x bs, hb', hmN, hlive', ht', hueq, ?_⟩
      rw [← hm_eq]
      exact hL bs hbs htis
    · exact absurd hu2 (not_mem_empty u)
  have hcall_dyn : ∀ c b, c < K → nlRel envC ctx p formerTys C Mj ns xs c b → ∀ t j fs,
      t ∈ˢ (nlDb mC DB ns b).idx (nlψ envC ns ψ b) (nlFr mC ctx g.nP ns ψ xs b) (C.m c) →
      (nlDb mC DB ns b).HFits (nlψ envC ns ψ b) (nlFr mC ctx g.nP ns ψ xs b)
        ((nlDb mC DB ns b).carrier (nlψ envC ns ψ b) (nlFr mC ctx g.nP ns ψ xs b)) t
        (C.m c) j fs →
      ∀ c' t' y, c' < K → t' ∈ˢ C.Is xs c' → y ∈ˢ app (C.Cr xs c') t' →
        ((genFamOf mC.M g rd K tys ψ C (hC ψ) (hCdef ψ)).call xs) c j fs (tagged c' t' y) →
        ∃ b', nlRel envC ctx p formerTys C Mj ns xs c' b' ∧
          nenc b' (C.m c') t' y ∈ˢ pred ⟨b, C.m c, t, j, fs⟩ := by
    intro c b hc hR t j fs ht hf c' t' y hc' ht' hy hcall_v
    obtain ⟨q, hq, bs, hbs, htag⟩ := hcall_v
    obtain ⟨rfl, rfl, rfl⟩ := tagged_inj htag
    obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hq
    have hcond : ∃ (hc : c < K) (hl : l < (genIhd mC.M ψ g rd xs c j fs).length),
        nlRel envC ctx p formerTys C Mj ns xs c b ∧
        C.m c = C.m c ∧
        t ∈ˢ (nlDb mC DB ns b).idx (nlψ envC ns ψ b) (nlFr mC ctx g.nP ns ψ xs b) (C.m c) ∧
        (nlDb mC DB ns b).HFits (nlψ envC ns ψ b) (nlFr mC ctx g.nP ns ψ xs b)
          ((nlDb mC DB ns b).carrier (nlψ envC ns ψ b) (nlFr mC ctx g.nP ns ψ xs b))
          t (C.m c) j fs ∧
        let q := (genIhd mC.M ψ g rd xs c j fs)[l]'hl
        q.t < K ∧ (∃ bs, FitsS q.tele bs ∧ C.tupOf q.t (q.is bs) ∈ˢ C.Is xs q.t) :=
      ⟨hc, hl, hR, rfl, ht, hf, hc', bs, hbs, ht'⟩
    let b' := Classical.choose (hcalls c b hc hR t j fs ht hf _ (List.getElem_mem hl) hc' ⟨bs, hbs, ht'⟩)
    obtain ⟨hR', -⟩ := Classical.choose_spec
      (hcalls c b hc hR t j fs ht hf _ (List.getElem_mem hl) hc' ⟨bs, hbs, ht'⟩)
    refine ⟨b', hR', mem_finUnionS.mpr ⟨c, hc, mem_finUnionS.mpr ⟨l, hl, ?_⟩⟩⟩
    dsimp only [pred]
    rw [dite_eq_left hcond]
    exact mem_sep.mpr ⟨mem_nencSet.mpr ⟨_, _, ht', hy, rfl⟩, bs, hbs, ht', rfl⟩
  have hcall_sep : ∀ c, c < K → ∀ j, j < C.nCt c →
      ∀ fs, fs.length = C.nF c j →
      HasSep (ConLeche.SetTheory.unionSet K (C.Is xs) (C.Cr xs))
        ((genFamOf mC.M g rd K tys ψ C (hC ψ) (hCdef ψ)).call xs c j fs) := by
    intro c hc j hj fs hfs
    have hdef := (genFamOf mC.M g rd K tys ψ C (hC ψ) (hCdef ψ)).hcall_def_at xs hc hj
    refine hasSep_of_defPred ?_
    have hfn : List.ofFn (fun i : Fin ((genFamOf mC.M g rd K tys ψ C
        (hC ψ) (hCdef ψ)).C.nF c j) => fs[i.val]'(hfs.symm ▸ i.isLt)) = fs :=
      List.ext_getElem (by simp [hfs]; rfl) fun i _ _ => by simp
    refine (hdef.comp (T := fun v : Fin 1 → V =>
        ((fun i : Fin ((genFamOf mC.M g rd K tys ψ C
            (hC ψ) (hCdef ψ)).C.nF c j) => fs[i.val]'(hfs.symm ▸ i.isLt)), v 0))
      (fun idx => by fo_def)).congr fun v => ?_
    dsimp only; rw [hfn]
  exact ⟨ctx, p, formerTys, ns, hF,
    ⟨tgtNodeDynS_of_calls own hDB hmono htv pred hpred hcall_dyn hcall_sep⟩, hfrT, hcover⟩

/-- **The node presentations from the node lists** (`tgtNodePres_of_list` at the generated
stage): the static part (`tgtNodePresS_of_list`: the block at node `0`, the listed nodes at their
selected blocks, the class tie `tgtNodeTie`) from coverage, the block's record, the outside
classes' records at their canonically selected blocks, and the node lists. -/
theorem genNodePresS_of_list {envC : Env} {mC : EnvModel V envC} {g : ClassGen}
    {rd : ClassRead} {K : Nat} {tys : Nat → Expr} {DB : LfpDatum V} {Dc : Nat → LfpDatum V}
    {mc : Nat → Nat} {cvc : Nat → ConstantVal}
    {hC : ∀ ψ, (genCls mC.M ψ g rd DB Dc mc cvc).Ok mC.M K}
    {hCdef : ∀ ψ, (genCls mC.M ψ g rd DB Dc mc cvc).Def g.pre.length K}
    {ex : List Name}
    (hcov : LfpCover mC ex) (hDB : DB ∈ mC.lfpBlocks)
    (hcls : ∀ c, c < K → (g.cls.getD (genClsOf rd c) default).member = none →
      TgtOutCls mC (g.cls.getD (genClsOf rd c) default) (Dc c) (mc c) (cvc c))
    (hsel : ∀ c, c < K → (g.cls.getD (genClsOf rd c) default).member = none →
      Dc c = lfpSel mC DB (g.cls.getD (genClsOf rd c) default).ind)
    (hL : GenNodeList mC g rd K tys DB Dc mc cvc hC hCdef) :
    GenNodePres mC.M g rd K tys DB Dc mc cvc hC hCdef := fun ψ xs hxs => by
  obtain ⟨ctx, p, formerTys, ns, hF, ⟨Dy⟩, hfrT, hcover⟩ := hL ψ xs hxs
  exact tgtNodePresS_of_list hcov hDB hF (hC ψ) hcls hsel Dy hfrT hcover

/-- **The class induction at the generated calls from the node lists.** -/
theorem genClassIndS_of_list {envC : Env} {mC : EnvModel V envC} {g : ClassGen}
    {rd : ClassRead} {K : Nat} {tys : Nat → Expr} {DB : LfpDatum V} {Dc : Nat → LfpDatum V}
    {mc : Nat → Nat} {cvc : Nat → ConstantVal}
    {hC : ∀ ψ, (genCls mC.M ψ g rd DB Dc mc cvc).Ok mC.M K}
    {hCdef : ∀ ψ, (genCls mC.M ψ g rd DB Dc mc cvc).Def g.pre.length K}
    {ex : List Name}
    (hcov : LfpCover mC ex) (hDB : DB ∈ mC.lfpBlocks)
    (hcls : ∀ c, c < K → (g.cls.getD (genClsOf rd c) default).member = none →
      TgtOutCls mC (g.cls.getD (genClsOf rd c) default) (Dc c) (mc c) (cvc c))
    (hsel : ∀ c, c < K → (g.cls.getD (genClsOf rd c) default).member = none →
      Dc c = lfpSel mC DB (g.cls.getD (genClsOf rd c) default).ind)
    (hL : GenNodeList mC g rd K tys DB Dc mc cvc hC hCdef) :
    GenClassInd mC.M g rd K tys DB Dc mc cvc hC hCdef :=
  genClassIndS_of_pres (genNodePresS_of_list hcov hDB hcls hsel hL)

/-! ## The landing at the walk's fields -/

/-- **The walk's fields land** (the positivity walk's soundness at a node list, the block
install's: `checkBlockPositivity_derivM`'s recorded normal forms read at the admissible frames):
at a related (class, node) pair and a decoding at the true carrier, every generated `ih` of the
decoding — its applied field `q.x bs` along a fit of its telescope, at the tuple of its index
arguments — lands (`NodeLands`) at SOME node related to the `ih`'s callee class.  It is the old
`nestedNodeCalls`' walk half (`TargetNodeCalls`, `TargetCall*`, `TargetNodeDynOf`'s landings)
with the generated call unwrapped (`genCall`, `tagged_inj`). -/
@[expose] def GenNodeFieldLand {envC : Env} (mC : EnvModel V envC) (g : ClassGen)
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

/-- **Every live class is related to a node** of a covering list: a member class to node `0`, a
live outside class to the node whose key its major matches. -/
theorem nlRelS_exists {envC : Env} {ctx : NestCtx} {p : BlockShape} {formerTys : List Expr}
    {C : TgtCls V} {Mj : Nat → TargetMajor} {ns : List PosTree} {xs : List V} {K : Nat}
    (hcover : NodeListCover envC ctx p formerTys C Mj ns xs K) {c : Nat} (hc : c < K)
    (hl : C.Live xs c) : ∃ b, nlRel envC ctx p formerTys C Mj ns xs c b := by
  cases hm : (Mj c).member with
  | some _ => exact ⟨0, hl, Or.inl ⟨by rw [hm]; rfl, rfl⟩⟩
  | none =>
    obtain ⟨t, ht, hNM⟩ := hcover c hc hm hl
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ht
    have hil : i < ns.length := (List.getElem?_eq_some_iff.mp hi).1
    refine ⟨i + 1, hl, Or.inr ⟨Nat.succ_pos _, hil, ?_⟩⟩
    rw [Nat.add_sub_cancel, List.getD_eq_getElem?_getD, hi, Option.getD_some]
    exact hNM

/-- **The generated calls' landing from the walk's fields** (`GenNodeCalls`): in the hoisted
per-`ih` form, identical to `GenNodeFieldLand`. -/
theorem genNodeCallsS_of_fields {envC : Env} {mC : EnvModel V envC} {g : ClassGen}
    {rd : ClassRead} {K : Nat} {tys : Nat → Expr} {DB : LfpDatum V} {Dc : Nat → LfpDatum V}
    {mc : Nat → Nat} {cvc : Nat → ConstantVal}
    {hC : ∀ ψ, (genCls mC.M ψ g rd DB Dc mc cvc).Ok mC.M K}
    {hCdef : ∀ ψ, (genCls mC.M ψ g rd DB Dc mc cvc).Def g.pre.length K}
    {ctx : NestCtx} {p : BlockShape}
    {formerTys : List Expr} {ns : List PosTree} {own : Nat → Nat → Nat × Nat} {ψ : Name → Nat}
    {xs : List V} (hF : GenNodeFieldLand mC g rd K DB Dc mc cvc ctx p formerTys ns own ψ xs) :
    GenNodeCalls mC g rd K tys DB Dc mc cvc hC hCdef ctx p formerTys ns own ψ xs :=
  hF

end ConLeche.Model
