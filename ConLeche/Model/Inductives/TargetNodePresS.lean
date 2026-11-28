module

public import ConLeche.SetModel.NestRecCls
public import ConLeche.Model.Inductives.TargetNestKitS
public import ConLeche.Model.Inductives.TargetClassesS

public section

/-!
# The class induction from a NODE PRESENTATION, on values (task NOTERM, wave B, L5 Target)

`TargetNodePres.lean` over the value classes (`TgtClsS`, `TargetClassesS.lean`) and the value
clauses (`lfpNestKitS`, `TargetNestKitS.lean`): the class induction `TgtClsS.ClassInd` (famKit's
`hind`) is the node kit's induction over node majors (`NestNodeInd.ind_recNodesOn`) along a
class→node relation at which the classes' data are the nodes' and the calls land at related
nodes.  A presentation's nodes are `nC` recorded clauses `Db b` at level assignments `ψb b`,
TRUE parameter lists `frb b`, depths `dp b` and admissible frames `Adm` (with `hcl`, `hAdm`,
`trans`, `top`); the class tie (`hDb`/`hψb`/`hfr`/`hmc`/`hG`) is the classes' `TgtClsS` data at
a related pair; the calls (`hcall`) land (`NodeLands`) at a node related to the callee's class.

* `TgtNodePresS`, `TgtNodePresS.kit`, `TgtNodePresS.empty`;
* `TgtNodeHex` — every live class is related to a node;
* `classInd_of_pres` — `ClassInd` from a presentation and its tie.

What produces a presentation (the node list of the positivity walk, its admissible frames, the
calls' landing: `TargetNode{List,Adm,Dyn,DynOf,Cover,Sem,Tie,Calls}`, `TargetCall*`) is the node
route; it is not ported here.
-/

namespace ConLeche.Model
open ConLeche.SetModel SetTheory ConLeche.SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Name)

universe w

variable {V : Type w} [SetTheory V]

/-- **A call target lands at node `b'`** from node `b`'s decoding
`(m, t, j, fs)`: at every admissible visit `(G, ρ)` of `b` and every hole
tuple `Y` the fields fit at, the target `y` (component `m'`, index `t'`)
is in `Y` (`b' = b`, the own group), satisfies `G` (an enclosing node),
or lies in a deeper node's class at an admissible frame of it, the
caller's tuple added to the hypotheses. -/
@[expose] def NodeLands (nC : Nat) (Db : Nat → LfpDatumS V) (ψb : Nat → Name → Nat)
    (frb : Nat → List V) (dp : Nat → Nat)
    (Adm : Nat → (Nat → Nat → V → V → Prop) → List V → Prop)
    (b m : Nat) (t : V) (j : Nat) (fs : List V) (b' m' : Nat) (t' y : V) : Prop :=
  ∀ G ρ, Adm b G ρ → ∀ Y,
    InTupleSpace ((Db b).w (ψb b)) (Db b).N ((Db b).idx (ψb b) (frb b)) Y →
    (Db b).HFits (ψb b) ρ Y t m j fs →
    (b' = b ∧ y ∈ˢ app (Y m') t') ∨ G b' m' t' y ∨
      (dp b < dp b' ∧ b' < nC ∧ ∃ ρ', Adm b' (addOwn G b (Db b).N ((Db b).idx (ψb b) (frb b)) Y) ρ' ∧
        y ∈ˢ app ((lfpSClauseS (Db b') (ψb b') ((Db b').idx (ψb b') (frb b'))).carrier
          ρ' m') t')

section Pres

variable (C : TgtClsS V) (M : Name → List Nat → V) (K : Nat) (xs : List V)
  (call : Nat → Nat → List V → V → Prop)

/-- **A presentation of the recursor classes' nodes** at the prefix spine
`xs` (see the module docstring). -/
structure TgtNodePresS where
  nC : Nat
  Db : Nat → LfpDatumS V
  ψb : Nat → Name → Nat
  frb : Nat → List V
  /-- the live nodes: their index sets are their clause's at the true frame
  (`pinIdxS`), the others' empty -/
  live : Nat → Prop
  dp : Nat → Nat
  Dd : Nat
  hD : ∀ b, b < nC → dp b < Dd
  Adm : Nat → (Nat → Nat → V → V → Prop) → List V → Prop
  hcl : ∀ b, b < nC → LfpClauseS M (Db b)
  hAdm : ∀ b, b < nC → ∀ G ρ, Adm b G ρ → live b ∧
    FitsS ((Db b).params (ψb b)) ρ ∧
      ∀ c, c < (Db b).N → (Db b).idx (ψb b) ρ c = (Db b).idx (ψb b) (frb b) c
  top : ∀ b, b < nC → live b → ∀ G, (∀ b' c t y, b' < nC → dp b' < dp b → c < (Db b').N →
      live b' → t ∈ˢ (Db b').idx (ψb b') (frb b') c →
      y ∈ˢ app ((Db b').carrier (ψb b') (frb b') c) t → G b' c t y) →
    Adm b G (frb b)
  /-- **the tie to the true frame** (positivity at the instantiation):
  at an admissible frame whose hypotheses hold of true elements, a spine
  fitting at holes below the true carrier fits at the true frame -/
  trans : ∀ b, b < nC → ∀ G,
    (∀ b' c t y, G b' c t y →
      y ∈ˢ app ((lfpSClauseS (Db b') (ψb b') (pinIdxS (Db b') (ψb b') (frb b') (live b'))).carrier
        (frb b') c) t) →
    ∀ ρ, Adm b G ρ → ∀ Y,
    InTupleSpace ((Db b).w (ψb b)) (Db b).N ((Db b).idx (ψb b) (frb b)) Y →
    TupleLe (Db b).N ((Db b).idx (ψb b) (frb b)) Y ((Db b).carrier (ψb b) (frb b)) →
    ∀ t c j fs, c < (Db b).N → (Db b).HFits (ψb b) ρ Y t c j fs →
      (Db b).HFits (ψb b) (frb b) ((Db b).carrier (ψb b) (frb b)) t c j fs
  /-- the class → node relation -/
  Rel : Nat → Nat → Prop
  mOf : Nat → Nat → Nat
  hb : ∀ c b, c < K → Rel c b → b < nC
  hm : ∀ c b, c < K → Rel c b → mOf c b < (Db b).N
  /-- the class tie: at a related pair the class's data are the node's -/
  hDb : ∀ c b, c < K → Rel c b → C.D c = Db b
  hψb : ∀ c b, c < K → Rel c b → C.ψ c = ψb b
  hfr : ∀ c b, c < K → Rel c b →
    C.ps c xs = frb b
  hmc : ∀ c b, c < K → Rel c b → C.m c = mOf c b
  hG : ∀ c b, c < K → Rel c b →
    C.Live xs c
  hlive : ∀ c b, c < K → Rel c b → live b
  hnCt : ∀ c b, c < K → Rel c b → ∀ t j fs,
    (Db b).HFits (ψb b) (frb b) ((Db b).carrier (ψb b) (frb b)) t (mOf c b) j fs →
      j < C.nCt c
  /-- **the calls**: at a related pair and a true decoding, every call
  target that is a major lands at a node related to its class -/
  hcall : ∀ c b, c < K → Rel c b → ∀ t j fs,
    t ∈ˢ (Db b).idx (ψb b) (frb b) (mOf c b) →
    (Db b).HFits (ψb b) (frb b) ((Db b).carrier (ψb b) (frb b)) t (mOf c b) j fs →
    ∀ c' t' y, c' < K →
      t' ∈ˢ C.Is xs c' →
      y ∈ˢ app (C.Cr xs c') t' →
      call c j fs (tagged c' t' y) →
      ∃ b', Rel c' b' ∧
        NodeLands nC Db ψb frb dp Adm b (mOf c b) t j fs b' (mOf c' b') t' y

end Pres

/-- **THE TIE** (`hex`): every live recursor class at the prefix spine `xs` — outside majors
included — is related to a node of the presentation. -/
@[expose] def TgtNodeHex {C : TgtClsS V} {M : Name → List Nat → V} {K : Nat} {xs : List V}
    {call : Nat → Nat → List V → V → Prop} (P : TgtNodePresS C M K xs call) : Prop :=
  ∀ c, c < K → C.Live xs c → ∃ b, P.Rel c b

section Build

variable {C : TgtClsS V} {M : Name → List Nat → V} {K : Nat} {xs : List V}
  {call : Nat → Nat → List V → V → Prop}

namespace TgtNodePresS

variable (P : TgtNodePresS C M K xs call)

/-- The presentation's clause at node `b`. -/
@[expose] noncomputable def cl (b : Nat) : SClause V (List V) :=
  lfpSClauseS (P.Db b) (P.ψb b) (pinIdxS (P.Db b) (P.ψb b) (P.frb b) (P.live b))

theorem cl_carrier {b : Nat} (hl : P.live b) :
    (P.cl b).carrier (P.frb b) = (P.Db b).carrier (P.ψb b) (P.frb b) := by
  unfold cl; rw [pinIdxS_of hl]; exact lfpSClauseS_carrier rfl

/-- The class tie, read at the class data. -/
theorem cls_eq {c b : Nat} (hc : c < K) (hR : P.Rel c b) :
    C.Is xs c
        = (P.Db b).idx (P.ψb b) (P.frb b) (P.mOf c b) ∧
      C.Cr xs c
        = (P.Db b).carrier (P.ψb b) (P.frb b) (P.mOf c b) ∧
      C.injX c = (P.Db b).inj (P.ψb b) (P.mOf c b) ∧
      (∀ t j fs, C.fit xs c t j fs ↔
        (P.Db b).HFits (P.ψb b) (P.frb b) ((P.Db b).carrier (P.ψb b) (P.frb b)) t
          (P.mOf c b) j fs) := by
  classical
  have hD := P.hDb c b hc hR
  have hψ := P.hψb c b hc hR
  have hf := P.hfr c b hc hR
  have hm := P.hmc c b hc hR
  have hg := P.hG c b hc hR
  refine ⟨?_, ?_, ?_, fun t j fs => ?_⟩
  · rw [TgtClsS.Is_of hg, hD, hψ, hf, hm]
  · simp only [TgtClsS.Cr, hD, hψ, hf, hm]
  · funext j fs; simp only [TgtClsS.injX, hD, hψ, hm]
  · simp only [TgtClsS.fit, hD, hψ, hf, hm]

/-- A preliminary kit (no predecessors): its majors `U` depend only on
the nodes. -/
@[expose] noncomputable def kit0 : NestKit V (List V) :=
  lfpNestKitS (M := M) P.nC P.Db P.ψb P.frb P.live P.dp P.Dd P.hD P.Adm (fun _ => empty)
    P.hcl P.hAdm P.trans (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ u hu => absurd hu (not_mem_empty u))
    P.top

/-- **The predecessors of a node decoding**: the call targets of the
related classes' true decodings, each at its callee node. -/
@[expose] noncomputable def pred (e : NDec V) : V :=
  sep P.kit0.U fun u => ∃ c, c < K ∧ P.Rel c e.cls ∧ P.mOf c e.cls = e.c ∧
    e.t ∈ˢ (P.Db e.cls).idx (P.ψb e.cls) (P.frb e.cls) e.c ∧
    (P.Db e.cls).HFits (P.ψb e.cls) (P.frb e.cls) ((P.Db e.cls).carrier (P.ψb e.cls)
      (P.frb e.cls)) e.t e.c e.j e.fs ∧
    ∃ c' t' y b', c' < K ∧ P.Rel c' b' ∧
      t' ∈ˢ C.Is xs c' ∧
      y ∈ˢ app (C.Cr xs c') t' ∧
      call c e.j e.fs (tagged c' t' y) ∧
      NodeLands P.nC P.Db P.ψb P.frb P.dp P.Adm e.cls e.c e.t e.j e.fs b' (P.mOf c' b') t' y ∧
      u = nenc b' (P.mOf c' b') t' y

/-- **The node kit**, its predecessors `pred`. -/
@[expose] noncomputable def kit : NestKit V (List V) :=
  lfpNestKitS (M := M) P.nC P.Db P.ψb P.frb P.live P.dp P.Dd P.hD P.Adm P.pred P.hcl P.hAdm
    P.trans (fun b _ G ρ' hρ Y hY c t j fs _ _ hf u hu => by
      obtain ⟨-, c0, -, -, hm0, -, -, c', t', y, b', hc', hR', ht', hy', -, hL, rfl⟩ :=
        mem_sep.mp hu
      have hb' := P.hb c' b' hc' hR'
      obtain ⟨hIs', -⟩ := P.cls_eq hc' hR'
      refine ⟨b', P.mOf c' b', t', y, hb', P.hm c' b' hc' hR', P.hlive c' b' hc' hR',
        by rw [← hIs']; exact ht', rfl, ?_⟩
      rcases hL G ρ' hρ Y hY hf with h | h | ⟨hlt, -, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨hlt, h⟩))
    P.top

end TgtNodePresS

/-- **The empty presentation**: no node, no related class (for a prefix
spine at which no class is guarded). -/
@[expose] def TgtNodePresS.empty :
    TgtNodePresS C M K xs call where
  nC := 0
  Db := C.D
  ψb := C.ψ
  frb := fun _ => []
  live := fun _ => False
  dp := fun _ => 0
  Dd := 0
  hD := fun _ h => absurd h (Nat.not_lt_zero _)
  Adm := fun _ _ _ => False
  hcl := fun _ h => absurd h (Nat.not_lt_zero _)
  hAdm := fun _ h => absurd h (Nat.not_lt_zero _)
  top := fun _ h => absurd h (Nat.not_lt_zero _)
  trans := fun _ h => absurd h (Nat.not_lt_zero _)
  Rel := fun _ _ => False
  mOf := fun _ _ => 0
  hb := fun _ _ _ h => h.elim
  hm := fun _ _ _ h => h.elim
  hDb := fun _ _ _ h => h.elim
  hψb := fun _ _ _ h => h.elim
  hfr := fun _ _ _ h => h.elim
  hmc := fun _ _ _ h => h.elim
  hG := fun _ _ _ h => h.elim
  hlive := fun _ _ _ h => h.elim
  hnCt := fun _ _ _ h => h.elim
  hcall := fun _ _ _ h => h.elim

/-- **The class induction from a node presentation** whose relation covers every live class
at the prefix spine (`tgtClassInd_of_pres`; an unlive class has no major). -/
theorem classInd_of_pres (P : TgtNodePresS C M K xs call) (hex : TgtNodeHex P) :
    C.ClassInd K call xs := by
  classical
  intro Q hstep u hu
  obtain ⟨c, hc, t, ht, x, hx, rfl⟩ := mem_unionSet.mp hu
  have hg : C.Live xs c := TgtClsS.live_of_mem_Is ht
  exact P.kit.toNodeInd.ind_recNodesOn K (fun c => C.Live xs c) P.Rel P.mOf
      C.nCt (C.Is xs) (C.Cr xs) C.injX (C.fit xs) (famPred (K := K) (C.Is xs) (C.Cr xs) call)
      (fun c hc hg => hex c hc hg) P.hb P.hm
      (fun c b hc hR => by
        rw [(P.cls_eq hc hR).1]
        show _ = pinIdxS (P.Db b) (P.ψb b) (P.frb b) (P.live b) (P.mOf c b)
        rw [pinIdxS_of (P.hlive c b hc hR)])
      (fun c b hc hR => by
        rw [(P.cls_eq hc hR).2.1]
        exact (P.cl_carrier (P.hlive c b hc hR)).symm ▸ rfl)
      (fun c b hc hR j fs => by rw [(P.cls_eq hc hR).2.2.1]; rfl)
      (fun c b hc hR t j fs hf => P.hnCt c b hc hR t j fs (by
        have := hf
        change (P.Db b).HFits (P.ψb b) (P.frb b) ((P.cl b).carrier (P.frb b)) t (P.mOf c b) j fs
          at this
        rwa [P.cl_carrier (P.hlive c b hc hR)] at this))
      (fun c b hc hR t j fs hf => ((P.cls_eq hc hR).2.2.2 t j fs).mpr (by
        have := hf
        change (P.Db b).HFits (P.ψb b) (P.frb b) ((P.cl b).carrier (P.frb b)) t (P.mOf c b) j fs
          at this
        rwa [P.cl_carrier (P.hlive c b hc hR)] at this))
      (fun c b hc hR t j fs ht hf v hv => by
        obtain ⟨hvU, hcall⟩ := mem_famPred.mp hv
        obtain ⟨c', hc', t', ht', y, hy, rfl⟩ := mem_unionSet.mp hvU
        have hf' : (P.Db b).HFits (P.ψb b) (P.frb b) ((P.Db b).carrier (P.ψb b) (P.frb b)) t
            (P.mOf c b) j fs := by
          have := hf
          change (P.Db b).HFits (P.ψb b) (P.frb b) ((P.cl b).carrier (P.frb b)) t (P.mOf c b) j fs
            at this
          rwa [P.cl_carrier (P.hlive c b hc hR)] at this
        have ht0 : t ∈ˢ (P.Db b).idx (P.ψb b) (P.frb b) (P.mOf c b) := by
          have := ht
          change t ∈ˢ pinIdxS (P.Db b) (P.ψb b) (P.frb b) (P.live b) (P.mOf c b) at this
          rwa [pinIdxS_of (P.hlive c b hc hR)] at this
        obtain ⟨b', hR', hL⟩ := P.hcall c b hc hR t j fs ht0 hf' c' t' y hc' ht' hy hcall
        refine ⟨c', t', y, hc', rfl, b', hR', mem_sep.mpr ⟨?_, c, hc, hR, rfl, ht0, hf',
          c', t', y, b', hc', hR', ht', hy, hcall, hL, rfl⟩⟩
        obtain ⟨hIs', hCr', -⟩ := P.cls_eq hc' hR'
        refine P.kit0.nenc_mem_U (P.hb c' b' hc' hR') (P.hm c' b' hc' hR') ?_ ?_
        · show t' ∈ˢ pinIdxS (P.Db b') (P.ψb b') (P.frb b') (P.live b') (P.mOf c' b')
          rw [pinIdxS_of (P.hlive c' b' hc' hR'), ← hIs']; exact ht'
        · show y ∈ˢ app ((P.cl b').carrier (P.frb b') (P.mOf c' b')) t'
          rw [P.cl_carrier (P.hlive c' b' hc' hR'), ← hCr']; exact hy)
      Q hstep c hc hg t ht x hx

end Build

end ConLeche.Model
