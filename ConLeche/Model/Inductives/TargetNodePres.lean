module

import ConLeche.SetModel.NestRecCls
public import ConLeche.Model.Inductives.TargetNestKit
public import ConLeche.Model.Inductives.TargetClasses

public section

/-!
# The class induction from a NODE PRESENTATION, on values (task NOTERM, wave B, L5 Target)

`TargetNodePres.lean` over the value classes (`TgtCls`, `TargetClasses.lean`) and the value
clauses (`lfpNestKit`, `TargetNestKit.lean`): the class induction `TgtCls.ClassInd` (famKit's
`hind`) is the node kit's induction over node majors (`NestNodeInd.ind_recNodesOn`) along a
class→node relation at which the classes' data are the nodes' and the calls land at related
nodes.  A presentation's nodes are `nC` recorded clauses `Db b` at level assignments `ψb b`,
TRUE parameter lists `frb b`, depths `dp b` and admissible frames `Adm` (with `hcl`, `hAdm`,
`trans`, `top`); the class tie (`hDb`/`hψb`/`hfr`/`hmc`/`hG`) is the classes' `TgtCls` data at
a related pair; the calls (`hcall`) land (`NodeLands`) at a node related to the callee's class.

* `TgtNodePres`, `TgtNodePres.kit`, `TgtNodePres.empty`;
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
@[expose] def NodeLands (nC : Nat) (Db : Nat → LfpDatum V) (ψb : Nat → Name → Nat)
    (frb : Nat → List V) (dp : Nat → Nat)
    (Adm : Nat → V → List V → Prop)
    (b m : Nat) (t : V) (j : Nat) (fs : List V) (b' m' : Nat) (t' y : V) : Prop :=
  ∀ G : V, ∀ ρ, Adm b G ρ → ∀ Y,
    InTupleSpace ((Db b).w (ψb b)) (Db b).N ((Db b).idx (ψb b) (frb b)) Y →
    (Db b).HFits (ψb b) ρ Y t m j fs →
    (b' = b ∧ y ∈ˢ app (Y m') t') ∨ nenc b' m' t' y ∈ˢ G ∨
      (dp b < dp b' ∧ b' < nC ∧ ∃ ρ', Adm b' (addOwn G b (Db b).N ((Db b).idx (ψb b) (frb b)) Y) ρ' ∧
        y ∈ˢ app ((lfpSClause (Db b') (ψb b') ((Db b').idx (ψb b') (frb b'))).carrier
          (frOf (Db b').nP ρ') m') t')

section Pres

variable (C : TgtCls V) (M : Name → List Nat → V) (K : Nat) (xs : List V)
  (call : Nat → Nat → List V → V → Prop)

/-- **A presentation of the recursor classes' nodes** at the prefix spine
`xs` (see the module docstring). -/
structure TgtNodePres where
  nC : Nat
  Db : Nat → LfpDatum V
  ψb : Nat → Name → Nat
  frb : Nat → List V
  /-- the live nodes: their index sets are their clause's at the true frame
  (`pinIdx`), the others' empty -/
  live : Nat → Prop
  hfrb : ∀ b, b < nC → live b → (frb b).length = (Db b).nP
  dp : Nat → Nat
  Dd : Nat
  hD : ∀ b, b < nC → dp b < Dd
  Adm : Nat → V → List V → Prop
  hcl : ∀ b, b < nC → LfpClause M (Db b)
  hAdm : ∀ b, b < nC → ∀ G : V, ∀ ρ, Adm b G ρ → live b ∧
    FitsS ((Db b).params (ψb b)) ρ ∧
      ∀ c, c < (Db b).N → (Db b).idx (ψb b) ρ c = (Db b).idx (ψb b) (frb b) c
  top : ∀ b, b < nC → live b → ∀ G : V, (∀ b' c t y, b' < nC → dp b' < dp b → c < (Db b').N →
      live b' → t ∈ˢ (Db b').idx (ψb b') (frb b') c →
      y ∈ˢ app ((Db b').carrier (ψb b') (frb b') c) t → nenc b' c t y ∈ˢ G) →
    Adm b G (frb b)
  /-- **the tie to the true frame** (positivity at the instantiation):
  at an admissible frame whose hypotheses hold of true elements, a spine
  fitting at holes below the true carrier fits at the true frame -/
  trans : ∀ b, b < nC → ∀ G : V,
    (∀ b' c t y, nenc b' c t y ∈ˢ G →
      y ∈ˢ app ((lfpSClause (Db b') (ψb b') (pinIdx (Db b') (ψb b') (frb b') (live b'))).carrier
        (frOf (Db b').nP (frb b')) c) t) →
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
  /-- the predecessors of a node decoding -/
  pred : NDec V → V
  /-- every predecessor of a node decoding lands at a live node -/
  hpred : ∀ b, b < nC → ∀ c t j fs, ∀ u, u ∈ˢ pred ⟨b, c, t, j, fs⟩ →
    ∃ b' m' t' y, b' < nC ∧ m' < (Db b').N ∧ live b' ∧
      t' ∈ˢ (Db b').idx (ψb b') (frb b') m' ∧ u = nenc b' m' t' y ∧
      NodeLands nC Db ψb frb dp Adm b c t j fs b' m' t' y
  /-- **the calls**: at a related pair and a true decoding, every call
  target that is a major lies in `pred` at some node related to its class -/
  hcall : ∀ c b, c < K → Rel c b → ∀ t j fs,
    t ∈ˢ (Db b).idx (ψb b) (frb b) (mOf c b) →
    (Db b).HFits (ψb b) (frb b) ((Db b).carrier (ψb b) (frb b)) t (mOf c b) j fs →
    ∀ c' t' y, c' < K →
      t' ∈ˢ C.Is xs c' →
      y ∈ˢ app (C.Cr xs c') t' →
      call c j fs (tagged c' t' y) →
      ∃ b', Rel c' b' ∧ nenc b' (mOf c' b') t' y ∈ˢ pred ⟨b, mOf c b, t, j, fs⟩
  /-- separation witness for the recursor calls over the class union -/
  hcall_sep : ∀ c, c < K → ∀ j, j < C.nCt c → ∀ fs, fs.length = C.nF c j →
    HasSep (unionSet K (C.Is xs) (C.Cr xs)) (call c j fs)

end Pres

/-- **THE TIE** (`hex`): every live recursor class at the prefix spine `xs` — outside majors
included — is related to a node of the presentation. -/
@[expose] def TgtNodeHex {C : TgtCls V} {M : Name → List Nat → V} {K : Nat} {xs : List V}
    {call : Nat → Nat → List V → V → Prop} (P : TgtNodePres C M K xs call) : Prop :=
  ∀ c, c < K → C.Live xs c → ∃ b, P.Rel c b

section Build

variable {C : TgtCls V} {M : Name → List Nat → V} {K : Nat} {xs : List V}
  {call : Nat → Nat → List V → V → Prop}

namespace TgtNodePres

variable (P : TgtNodePres C M K xs call)

/-- The presentation's clause at node `b`. -/
@[expose] noncomputable def cl (b : Nat) : SClause V (P.Db b).nP :=
  lfpSClause (P.Db b) (P.ψb b) (pinIdx (P.Db b) (P.ψb b) (P.frb b) (P.live b))

theorem cl_carrier {b : Nat} (hb : b < P.nC) (hl : P.live b) :
    (P.cl b).carrier (frOf (P.Db b).nP (P.frb b)) = (P.Db b).carrier (P.ψb b) (P.frb b) := by
  unfold cl; rw [pinIdxS_of hl]; exact lfpSClauseS_carrier_list (P.hfrb b hb hl) rfl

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
  · rw [TgtCls.Is_of hg, hD, hψ, hf, hm]
  · simp only [TgtCls.Cr, hD, hψ, hf, hm]
  · funext j fs; simp only [TgtCls.injX, hD, hψ, hm]
  · simp only [TgtCls.fit, hD, hψ, hf, hm]

/-- **The node kit**, its predecessors `P.pred`. -/
@[expose] noncomputable def kit : NestKit V :=
  lfpNestKit (M := M) P.nC P.Db P.ψb P.frb P.live P.dp P.Dd P.hD P.hfrb P.Adm P.pred P.hcl P.hAdm
    P.trans (fun b hb G ρ' hρ Y hY c t j fs _ _ hf u hu => by
      obtain ⟨b', m', t', y, hb', hm', hl', ht', rfl, hL⟩ := P.hpred b hb c t j fs u hu
      refine ⟨b', m', t', y, hb', hm', hl', ht', rfl, ?_⟩
      rcases hL G ρ' hρ Y hY hf with h | h | ⟨hlt, -, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨hlt, h⟩))
    P.top

end TgtNodePres

/-- **The empty presentation**: no node, no related class (for a prefix
spine at which no class is guarded). -/
@[expose] noncomputable def TgtNodePres.empty
    (hcall_sep : ∀ c, c < K → ∀ j, j < C.nCt c → ∀ fs, fs.length = C.nF c j →
      HasSep (unionSet K (C.Is xs) (C.Cr xs)) (call c j fs)) :
    TgtNodePres C M K xs call where
  nC := 0
  Db := C.D
  ψb := C.ψ
  frb := fun _ => []
  live := fun _ => False
  hfrb := fun _ h => absurd h (Nat.not_lt_zero _)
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
  pred := fun _ => SetTheory.empty
  hpred := fun _ h => absurd h (Nat.not_lt_zero _)
  hcall := fun _ _ _ h => h.elim
  hcall_sep := hcall_sep

/-- **The class induction from a node presentation** whose relation covers every live class
at the prefix spine (`tgtClassInd_of_pres`; an unlive class has no major). -/
theorem classInd_of_pres (P : TgtNodePres C M K xs call) (hex : TgtNodeHex P) :
    C.ClassInd K call xs := by
  classical
  intro Q hSepQ hstep u hu
  obtain ⟨c, hc, t, ht, x, hx, rfl⟩ := mem_unionSet.mp hu
  have hg : C.Live xs c := TgtCls.live_of_mem_Is ht
  let predR : Nat × Nat × List V → V := fun e =>
    if he : e.1 < K ∧ e.2.1 < C.nCt e.1 ∧ e.2.2.length = C.nF e.1 e.2.1 then
      famPred (K := K) (C.Is xs) (C.Cr xs) call e
        (P.hcall_sep e.1 he.1 e.2.1 he.2.1 e.2.2 he.2.2)
    else empty
  refine P.kit.toNodeInd.ind_recNodesOn K (fun c => C.Live xs c) P.Rel P.mOf
      C.nCt (C.Is xs) (C.Cr xs) C.injX (C.fit xs) predR
      (fun c hc hg => hex c hc hg) P.hb P.hm
      (fun c b hc hR => by
        rw [(P.cls_eq hc hR).1]
        show _ = pinIdx (P.Db b) (P.ψb b) (P.frb b) (P.live b) (P.mOf c b)
        rw [pinIdxS_of (P.hlive c b hc hR)])
      (fun c b hc hR => by
        rw [(P.cls_eq hc hR).2.1]
        exact (P.cl_carrier (P.hb c b hc hR) (P.hlive c b hc hR)).symm ▸ rfl)
      (fun c b hc hR j fs => by rw [(P.cls_eq hc hR).2.2.1]; rfl)
      (fun c b hc hR t j fs hf => P.hnCt c b hc hR t j fs (by
        have := hf
        change (P.Db b).HFits (P.ψb b) (List.ofFn (frOf (P.Db b).nP (P.frb b)))
          ((P.cl b).carrier (frOf (P.Db b).nP (P.frb b))) t (P.mOf c b) j fs at this
        rw [list_ofFn_frOf (P.hfrb b (P.hb c b hc hR) (P.hlive c b hc hR)),
          P.cl_carrier (P.hb c b hc hR) (P.hlive c b hc hR)] at this
        exact this))
      (fun c b hc hR t j fs hf => ((P.cls_eq hc hR).2.2.2 t j fs).mpr (by
        have := hf
        change (P.Db b).HFits (P.ψb b) (List.ofFn (frOf (P.Db b).nP (P.frb b)))
          ((P.cl b).carrier (frOf (P.Db b).nP (P.frb b))) t (P.mOf c b) j fs at this
        rw [list_ofFn_frOf (P.hfrb b (P.hb c b hc hR) (P.hlive c b hc hR)),
          P.cl_carrier (P.hb c b hc hR) (P.hlive c b hc hR)] at this
        exact this))
      (fun c b hc hR t j fs ht hf v hv => by
        by_cases he : c < K ∧ j < C.nCt c ∧ fs.length = C.nF c j
        · simp only [predR, dite_eq_left he] at hv
          obtain ⟨hvU, hcall⟩ := mem_famPred.mp hv
          obtain ⟨c', hc', t', ht', y, hy, rfl⟩ := mem_unionSet.mp hvU
          have hf' : (P.Db b).HFits (P.ψb b) (P.frb b) ((P.Db b).carrier (P.ψb b) (P.frb b)) t
              (P.mOf c b) j fs := by
            have := hf
            change (P.Db b).HFits (P.ψb b) (List.ofFn (frOf (P.Db b).nP (P.frb b)))
              ((P.cl b).carrier (frOf (P.Db b).nP (P.frb b))) t (P.mOf c b) j fs at this
            rw [list_ofFn_frOf (P.hfrb b (P.hb c b hc hR) (P.hlive c b hc hR)),
              P.cl_carrier (P.hb c b hc hR) (P.hlive c b hc hR)] at this
            exact this
          have ht0 : t ∈ˢ (P.Db b).idx (P.ψb b) (P.frb b) (P.mOf c b) := by
            have := ht
            change t ∈ˢ pinIdx (P.Db b) (P.ψb b) (P.frb b) (P.live b) (P.mOf c b) at this
            rwa [pinIdxS_of (P.hlive c b hc hR)] at this
          obtain ⟨b', hR', hmem⟩ := P.hcall c b hc hR t j fs ht0 hf' c' t' y hc' ht' hy hcall
          exact ⟨c', t', y, hc', rfl, b', hR', hmem⟩
        · simp only [predR, dite_eq_right he] at hv
          exact absurd hv (not_mem_empty v))
      Q hSepQ (fun v hv ⟨e, he, hpred⟩ => hstep v hv ⟨e, he, fun y hyU hcy => by
        obtain ⟨he1, he2, _, _, hfit, -⟩ := he
        refine hpred y ?_
        dsimp only [predR]
        rw [dite_eq_left ⟨he1, he2, hfit.2.1.length_eq⟩]
        exact mem_famPred.mpr ⟨hyU, hcy⟩⟩)
      c hc hg t ht x hx

end Build

end ConLeche.Model
