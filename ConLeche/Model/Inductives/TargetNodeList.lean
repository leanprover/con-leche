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
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory ConLeche.SetTheory
open ConLeche.SetTheory.Tower (FitsS)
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

/-! ### The canonical admissible frames -/

/-- **The canonical admissible frames**: a frame of node `b` is admissible at the hypotheses `G`
when the node is live, the frame fits its block's parameters with the true frame's index sets,
and — wherever `G`'s values lie in the deeper nodes' true carriers — a hole fit at the frame below
the true carrier is a fit at the true frame and carrier.  The monotonicity the old route proved of
its dynamic frames (`posD_mono`, accessibility) is thereby the admissibility itself: `hAdm`,
`top` and `trans` hold by construction, and the content moves to the calls' landing
(`TgtNodeDynS.hcall`, `NodeLands`'s deeper-node arm). -/
@[expose] def canonAdmS {envC : Env} (mC : EnvModelS V envC) (ctx : NestCtx) (DB : LfpDatumS V)
    (nP : Nat) (ns : List PosTree) (ψ : Name → Nat) (xs : List V) (b : Nat)
    (G : Nat → Nat → V → V → Prop) (ρ : List V) : Prop :=
  nlLiveS mC ctx DB nP ns ψ xs b ∧
  FitsS ((nlDbS mC DB ns b).params (nlψS envC ns ψ b)) ρ ∧
  (∀ c, c < (nlDbS mC DB ns b).N → (nlDbS mC DB ns b).idx (nlψS envC ns ψ b) ρ c
    = (nlDbS mC DB ns b).idx (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b) c) ∧
  ((∀ b' c t y, G b' c t y →
      y ∈ˢ app ((lfpSClauseS (nlDbS mC DB ns b') (nlψS envC ns ψ b')
        (pinIdxS (nlDbS mC DB ns b') (nlψS envC ns ψ b') (nlFrS mC ctx nP ns ψ xs b')
          (nlLiveS mC ctx DB nP ns ψ xs b'))).carrier (nlFrS mC ctx nP ns ψ xs b') c) t) →
    ∀ Y,
    InTupleSpace ((nlDbS mC DB ns b).w (nlψS envC ns ψ b)) (nlDbS mC DB ns b).N
      ((nlDbS mC DB ns b).idx (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b)) Y →
    TupleLe (nlDbS mC DB ns b).N
      ((nlDbS mC DB ns b).idx (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b)) Y
      ((nlDbS mC DB ns b).carrier (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b)) →
    ∀ t c j fs, c < (nlDbS mC DB ns b).N →
      (nlDbS mC DB ns b).HFits (nlψS envC ns ψ b) ρ Y t c j fs →
      (nlDbS mC DB ns b).HFits (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b)
        ((nlDbS mC DB ns b).carrier (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b)) t c j fs)

/-- Every node's block is recorded. -/
theorem nlDbS_mem {envC : Env} {mC : EnvModelS V envC} {DB : LfpDatumS V} (hDB : DB ∈ mC.lfpBlocks)
    (ns : List PosTree) (b : Nat) : nlDbS mC DB ns b ∈ mC.lfpBlocks := by
  unfold nlDbS
  split
  · exact hDB
  · exact lfpSel_mem_blocks hDB _

/-- **The dynamic part from the calls alone**, at the canonical admissible frames: `hAdm`, `top`
and `trans` by construction (`top` by the clause's `fitsMono`, `lfpS_trans_self`). -/
@[expose] def tgtNodeDynS_of_calls {envC : Env} {mC : EnvModelS V envC} {ctx : NestCtx}
    {p : BlockShape} {formerTys : List Expr} {C : TgtClsS V} {Mj : Nat → TargetMajor}
    {DB : LfpDatumS V} {nP K : Nat} {ns : List PosTree} {ψ : Name → Nat} {xs : List V}
    {call : Nat → Nat → List V → V → Prop} (hDB : DB ∈ mC.lfpBlocks)
    (hcall : ∀ c b, c < K → nlRelS envC ctx p formerTys C Mj ns xs c b → ∀ t j fs,
      t ∈ˢ (nlDbS mC DB ns b).idx (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b) (C.m c) →
      (nlDbS mC DB ns b).HFits (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b)
        ((nlDbS mC DB ns b).carrier (nlψS envC ns ψ b) (nlFrS mC ctx nP ns ψ xs b)) t
        (C.m c) j fs →
      ∀ c' t' y, c' < K → t' ∈ˢ C.Is xs c' → y ∈ˢ app (C.Cr xs c') t' →
        call c j fs (tagged c' t' y) →
        ∃ b', nlRelS envC ctx p formerTys C Mj ns xs c' b' ∧
          NodeLands (ns.length + 1) (nlDbS mC DB ns) (nlψS envC ns ψ)
            (nlFrS mC ctx nP ns ψ xs) (nlDp ns) (canonAdmS mC ctx DB nP ns ψ xs) b (C.m c) t j fs
            b' (C.m c') t' y) :
    TgtNodeDynS mC ctx p formerTys C Mj DB nP K ns ψ xs call where
  Adm := canonAdmS mC ctx DB nP ns ψ xs
  hAdm := fun _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩
  top := fun b _ hl _ _ => ⟨hl, hl, fun _ _ => rfl, fun _ _ hY hle _ _ _ _ hc hf =>
    lfpS_trans_self (mC.lfp_ok _ (nlDbS_mem hDB ns b)).1 hl hY hle hc hf⟩
  trans := fun _ _ _ hG _ hA Y hY hle t c j fs hc hf => hA.2.2.2 hG Y hY hle t c j fs hc hf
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
