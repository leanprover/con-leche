module

public import ConLeche.SetModel.DefTactic
@[expose] public section

/-!
# Recursion from induction: the recursor family's GRAPH as a least fixed point

Every recursor accepted by the syntactic primitive-recursion check is
implemented by nested INDUCTION alone — one mechanism for every sort,
covering the three proof regimes (IND / WF / SQ).

This module is the abstract core.  Over an arbitrary set
`U` of MAJORS (the tagged union of the family's classes), a recursor
family is presented by four first-order definable data over `V`:

* `Dec u d` — the major `u` DECODES as the set-encoded datum `d : V`
  (at a block: the class, the constructor and the fields; the decoding
  carries the fields' fit at the carrier).  The datum is the
  DECODING's spelling, independent of the value's encoding: at a
  `Prop` block every value is `pt`, its decodings are not;
* `pred d` — the majors of the RECURSIVE CALLS the rule matching `d`
  makes (a set, by replacement over the fields' telescopes);
* `B u` — the bound: the recursor's conclusion at the major;
* `st d g` — the STEP: the rule's right-hand side at the decoded
  fields, with every `ih` read off the choice function `g` of
  recursive values over `pred d`.

**The graph** `gGraph` is the least family over `U` closed under
"if `u` decodes as `d` and `g` picks a value of the graph at every
predecessor of `d`, then `st d g` is a value at `u`" — the rules read
as closure conditions on a relation.  The recursor is the graph's
choice-free singleton selector `recSel`, and the ι laws are the closure
conditions read backwards (`GraphRecKit.rec_eq`).

**The theorem** (`GraphRecKit.exu`): the graph has EXACTLY ONE value at
every major.  Its proof is the kit's `ind` — an induction principle
over the majors (guarded by `HasSep U P`), the only fact ever asked of
the carriers — with the definable predicate `Single K.G` ("the graph's
fibre is a singleton").  Existence needs the step's typing (`hst`);
uniqueness needs ONE sort-dependent fact, `huniq`: at every major, two
decodings are EQUAL, or the bound is a subsingleton.  That disjunction
is exactly the three regimes' three reasons, and it is discharged three
ways with NOTHING ELSE changing:

* `ℓ = 0` (regime IND): the bound is a truth value —
  `huniq_of_prop`; decodings need not be unique at all;
* `w ≠ 0` (regime WF): the encoding `inj j (mkTower fs)` is injective
  — `huniq_of_dec`; no regularity, no subterm relation;
* `w = 0, ℓ ≠ 0` (regime SQ): the major is the point, and the
  subsingleton criterion (every field a proof or an index) makes the
  decoding a function of the INDEX — `huniq_of_dec` again.

The negative control — a two-constructor `Prop` with a large motive —
is where `huniq` fails: the graph has two values there.  The block's instance is
`Semantics/Tower/BlockRecTower.lean` and the run's
`Model/Inductives/BlockRecGraph.lean`.

No choice: existence uses the choice-free selector `recSel G i :=
if Single G i then ⋃ (app G i) else pt`, and the choice function over
the predecessors is the graph of that selector (replacement).  No
regularity: the only induction is the block's (and its containers')
own least-fixed-point induction, which is what `ind` is instantiated
with in every test case.

Everything here is over the bare `SetTheory` interface; no syntax.
-/

namespace ConLeche.SetTheory

universe u

variable {V : Type u} [SetTheory V]

/-! ## Singleton predicate and choice-free selector -/

/-- A family's fibre at `u` is a singleton. -/
def Single (G u : V) : Prop :=
  (∃ v, v ∈ˢ app G u) ∧ ∀ v v', v ∈ˢ app G u → v' ∈ˢ app G u → v = v'

@[fo_def] theorem DefRel.single_apply {k : Nat} {G U : (Fin k → V) → V}
    (hG : DefFun k G) (hU : DefFun k U) :
    DefRel k fun env => Single (G env) (U env) := by
  unfold Single; fo_def

theorem defPred_single (G : V) : DefPred (Single G) := by
  fo_def

open Classical in
/-- The graph's choice-free selector: `⋃ (app G i)` when `Single G i`,
`pt` otherwise. -/
noncomputable def recSel (G i : V) : V :=
  if Single G i then sUnion (app G i) else pt

theorem recSel_eq_of_single {G i v : V} (h : Single G i) (hv : v ∈ˢ app G i) :
    recSel G i = v := by
  unfold recSel
  rw [ite_eq_left h]
  apply ext fun z => ?_
  rw [mem_sUnion]
  exact ⟨fun ⟨y, hy, hzy⟩ => (h.2 y v hy hv) ▸ hzy, fun hzv => ⟨v, hv, hzv⟩⟩

theorem recSel_mem {G i : V} (h : Single G i) : recSel G i ∈ˢ app G i := by
  obtain ⟨v, hv⟩ := h.1
  rwa [recSel_eq_of_single h hv]

@[fo_def] theorem DefFun.recSel_apply {k : Nat} {G I : (Fin k → V) → V}
    (hG : DefFun k G) (hI : DefFun k I) :
    DefFun k fun env => recSel (G env) (I env) := by
  unfold recSel; fo_def

theorem hasGraph_recSel (G A : V) : HasGraph A (fun j => recSel G j) := by
  fo_def

/-! ## The graph -/

theorem hasSigmaPairs_app (A S : V) : HasSigmaPairs A (fun j => app S j) := by
  fo_def

/-- Separation predicate for the graph functor's fibre at `(S, u)`. -/
def gFibrePred (Dec : V → V → Prop) (pred : V → V) (st : V → V → V) (S u v : V) : Prop :=
  ∃ d, Dec u d ∧
    ∃ g, g ∈ˢ piSet (pred d) (fun j => app S j) ∧ v = st d g

/-- Proof-carrying, zero-junk fibre of the graph functor at `(S, u)`. -/
noncomputable def gFibre (Dec : V → V → Prop) (pred B : V → V) (st : V → V → V)
    (S u : V) (hSep : HasSep (B u) (gFibrePred Dec pred st S u)) : V :=
  sep (B u) (gFibrePred Dec pred st S u) hSep

theorem defRel_gFibrePred {k : Nat}
    {Dec : (Fin k → V) → V → V → Prop}
    {pred : (Fin k → V) → V → V}
    {st : (Fin k → V) → V → V → V}
    (hDec : DefRelCtx fun p : (Fin k → V) × V × V => Dec p.1 p.2.1 p.2.2)
    (hpred : DefFunCtx fun p : (Fin k → V) × V => pred p.1 p.2)
    (hst : DefFunCtx fun p : (Fin k → V) × V × V => st p.1 p.2.1 p.2.2) :
    DefRelCtx fun p : (Fin k → V) × V × V × V =>
      gFibrePred (Dec p.1) (pred p.1) (st p.1) p.2.1 p.2.2.1 p.2.2.2 := by
  unfold gFibrePred; fo_def

@[fo_def] theorem DefFun.gFibre_apply {k : Nat}
    {Dec : (Fin k → V) → V → V → Prop}
    {pred B : (Fin k → V) → V → V}
    {st : (Fin k → V) → V → V → V}
    {hSep : ∀ env S u, HasSep (B env u) (gFibrePred (Dec env) (pred env) (st env) S u)}
    (hDec : DefRelCtx fun p : (Fin k → V) × V × V => Dec p.1 p.2.1 p.2.2)
    (hpred : DefFunCtx fun p : (Fin k → V) × V => pred p.1 p.2)
    (hB : DefFunCtx fun p : (Fin k → V) × V => B p.1 p.2)
    (hst : DefFunCtx fun p : (Fin k → V) × V × V => st p.1 p.2.1 p.2.2) :
    DefFunCtx fun p : (Fin k → V) × V × V =>
      gFibre (Dec p.1) (pred p.1) (B p.1) (st p.1) p.2.1 p.2.2 (hSep p.1 p.2.1 p.2.2) := by
  unfold gFibre gFibrePred; fo_def

section Graph

variable (ℓ : Nat) (U : V) (Dec : V → V → Prop) (pred B : V → V) (st : V → V → V)

/-- The graph functor on families over `U` (deriving `HasSep`/`HasGraph` internally from
the FO definability witnesses of `Dec`, `pred`, `B`, `st`). -/
noncomputable def gStep
    (hDec : DefRel 2 fun v => Dec (v 0) (v 1))
    (hpred : DefFun 1 fun v => pred (v 0))
    (hB : DefFun 1 fun v => B (v 0))
    (hst : DefFun 2 fun v => st (v 0) (v 1)) : V :=
  graph
    (fun S => famOf (fun u => gFibre Dec pred B st S u (by fo_def [gFibrePred]))
      U (by fo_def [gFibre, gFibrePred]))
    (famSpaceIn (tg ℓ) U)
    (by fo_def [gFibre, gFibrePred])

/-- **The recursor family's graph**: the least fixed point of the graph
functor, over families of the axiomatic level `tg ℓ` — a relation,
whose fibres are sets of values, not types (no drop ever fires: the
level is closed under subsets). -/
noncomputable def gGraph
    (hDec : DefRel 2 fun v => Dec (v 0) (v 1))
    (hpred : DefFun 1 fun v => pred (v 0))
    (hB : DefFun 1 fun v => B (v 0))
    (hst : DefFun 2 fun v => st (v 0) (v 1)) : V :=
  lfpFamIn (tg ℓ) U (gStep ℓ U Dec pred B st hDec hpred hB hst)

variable {ℓ U Dec pred B st}

@[fo_def] theorem DefFun.gStep_apply {k : Nat} (ℓ : Nat)
    {U : (Fin k → V) → V}
    {Dec : (Fin k → V) → V → V → Prop}
    {pred B : (Fin k → V) → V → V}
    {st : (Fin k → V) → V → V → V}
    {hDec0 : ∀ env, DefRel 2 fun v => Dec env (v 0) (v 1)}
    {hpred0 : ∀ env, DefFun 1 fun v => pred env (v 0)}
    {hB0 : ∀ env, DefFun 1 fun v => B env (v 0)}
    {hst0 : ∀ env, DefFun 2 fun v => st env (v 0) (v 1)}
    (hU : DefFun k U)
    (hDec : DefRelCtx fun p : (Fin k → V) × V × V => Dec p.1 p.2.1 p.2.2)
    (hpred : DefFunCtx fun p : (Fin k → V) × V => pred p.1 p.2)
    (hB : DefFunCtx fun p : (Fin k → V) × V => B p.1 p.2)
    (hst : DefFunCtx fun p : (Fin k → V) × V × V => st p.1 p.2.1 p.2.2) :
    DefFun k fun env =>
      gStep ℓ (U env) (Dec env) (pred env) (B env) (st env)
        (hDec0 env) (hpred0 env) (hB0 env) (hst0 env) := by
  unfold gStep; fo_def [gFibre, gFibrePred]

@[fo_def] theorem DefFun.gGraph_apply {k : Nat} (ℓ : Nat)
    {U : (Fin k → V) → V}
    {Dec : (Fin k → V) → V → V → Prop}
    {pred B : (Fin k → V) → V → V}
    {st : (Fin k → V) → V → V → V}
    {hDec0 : ∀ env, DefRel 2 fun v => Dec env (v 0) (v 1)}
    {hpred0 : ∀ env, DefFun 1 fun v => pred env (v 0)}
    {hB0 : ∀ env, DefFun 1 fun v => B env (v 0)}
    {hst0 : ∀ env, DefFun 2 fun v => st env (v 0) (v 1)}
    (hU : DefFun k U)
    (hDec : DefRelCtx fun p : (Fin k → V) × V × V => Dec p.1 p.2.1 p.2.2)
    (hpred : DefFunCtx fun p : (Fin k → V) × V => pred p.1 p.2)
    (hB : DefFunCtx fun p : (Fin k → V) × V => B p.1 p.2)
    (hst : DefFunCtx fun p : (Fin k → V) × V × V => st p.1 p.2.1 p.2.2) :
    DefFun k fun env =>
      gGraph ℓ (U env) (Dec env) (pred env) (B env) (st env)
        (hDec0 env) (hpred0 env) (hB0 env) (hst0 env) := by
  unfold gGraph; fo_def

theorem app_gStep {hDec : DefRel 2 fun v => Dec (v 0) (v 1)}
    {hpred : DefFun 1 fun v => pred (v 0)}
    {hB : DefFun 1 fun v => B (v 0)}
    {hst : DefFun 2 fun v => st (v 0) (v 1)} {S : V}
    (hS : S ∈ˢ famSpaceIn (tg ℓ) U) :
    app (gStep ℓ U Dec pred B st hDec hpred hB hst) S =
      famOf (fun u => gFibre Dec pred B st S u (by fo_def [gFibrePred]))
        U (by fo_def [gFibre, gFibrePred]) :=
  app_graph hS

theorem app_app_gStep {hDec : DefRel 2 fun v => Dec (v 0) (v 1)}
    {hpred : DefFun 1 fun v => pred (v 0)}
    {hB : DefFun 1 fun v => B (v 0)}
    {hst : DefFun 2 fun v => st (v 0) (v 1)} {S u : V}
    (hS : S ∈ˢ famSpaceIn (tg ℓ) U) (hu : u ∈ˢ U) :
    app (app (gStep ℓ U Dec pred B st hDec hpred hB hst) S) u =
      gFibre Dec pred B st S u (by fo_def [gFibrePred]) := by
  rw [app_gStep hS, app_famOf hu]

theorem mem_gFibre {S u v : V} {hSep : HasSep (B u) (gFibrePred Dec pred st S u)} :
    v ∈ˢ gFibre Dec pred B st S u hSep ↔
      v ∈ˢ B u ∧ ∃ d, Dec u d ∧
        ∃ g, g ∈ˢ piSet (pred d) (fun j => app S j) ∧ v = st d g :=
  mem_sep

theorem gStep_maps {hDec : DefRel 2 fun v => Dec (v 0) (v 1)}
    {hpred : DefFun 1 fun v => pred (v 0)}
    {hBdef : DefFun 1 fun v => B (v 0)}
    {hst : DefFun 2 fun v => st (v 0) (v 1)}
    (hB : ∀ u, u ∈ˢ U → B u ∈ˢ (univ ℓ : V)) :
    MapsFamIn (tg ℓ) U (gStep ℓ U Dec pred B st hDec hpred hBdef hst) := by
  intro S hS
  rw [app_gStep hS]
  exact famOf_mem_famSpaceIn fun u hu =>
    subsetClosed_tg ℓ _ _ (mem_tg_of_mem_univ (hB u hu)) sep_subset

theorem gStep_mono {hDec : DefRel 2 fun v => Dec (v 0) (v 1)}
    {hpredDef : DefFun 1 fun v => pred (v 0)}
    {hBdef : DefFun 1 fun v => B (v 0)}
    {hst : DefFun 2 fun v => st (v 0) (v 1)}
    (hpred : ∀ u, u ∈ˢ U → ∀ d, Dec u d → pred d ⊆ˢ U) :
    MonoFamIn (tg ℓ) U (gStep ℓ U Dec pred B st hDec hpredDef hBdef hst) := by
  intro X Y hX hY hle u hu v hv
  rw [app_app_gStep hX hu] at hv
  rw [app_app_gStep hY hu]
  obtain ⟨hvB, d, hd, g, hg, rfl⟩ := mem_gFibre.mp hv
  refine mem_gFibre.mpr ⟨hvB, d, hd, g, ?_, rfl⟩
  obtain ⟨hsub, htot⟩ := mem_piSet.mp hg
  refine mem_piSet.mpr ⟨fun p hp => ?_, htot⟩
  obtain ⟨j, hj, y, hy, rfl⟩ := mem_sigmaPairs.mp (hsub p hp)
  exact mem_sigmaPairs.mpr ⟨j, hj, y, hle j (hpred u hu d hd j hj) y hy, rfl⟩

theorem gStep_closed {hDec : DefRel 2 fun v => Dec (v 0) (v 1)}
    {hpred : DefFun 1 fun v => pred (v 0)}
    {hBdef : DefFun 1 fun v => B (v 0)}
    {hst : DefFun 2 fun v => st (v 0) (v 1)}
    (hB : ∀ u, u ∈ˢ U → B u ∈ˢ (univ ℓ : V)) :
    IsClosedFamIn (tg ℓ) U (gStep ℓ U Dec pred B st hDec hpred hBdef hst)
      (famOf B U (hasGraph_of_defFun1 hBdef)) := by
  have hB' : ∀ u, u ∈ˢ U → B u ∈ˢ (tg ℓ : V) := fun u hu => mem_tg_of_mem_univ (hB u hu)
  refine ⟨famOf_mem_famSpaceIn hB', fun u hu v hv => ?_⟩
  rw [app_app_gStep (famOf_mem_famSpaceIn hB') hu] at hv
  rw [app_famOf hu]
  exact (mem_gFibre.mp hv).1

/-- **The fixed-point equation**, fibrewise. -/
theorem app_gGraph_eq {hDec : DefRel 2 fun v => Dec (v 0) (v 1)}
    {hpredDef : DefFun 1 fun v => pred (v 0)}
    {hBdef : DefFun 1 fun v => B (v 0)}
    {hst : DefFun 2 fun v => st (v 0) (v 1)}
    (hB : ∀ u, u ∈ˢ U → B u ∈ˢ (univ ℓ : V))
    (hpred : ∀ u, u ∈ˢ U → ∀ d, Dec u d → pred d ⊆ˢ U) {u : V} (hu : u ∈ˢ U) :
    app (gGraph ℓ U Dec pred B st hDec hpredDef hBdef hst) u =
      gFibre Dec pred B st (gGraph ℓ U Dec pred B st hDec hpredDef hBdef hst) u
        (by fo_def [gFibrePred]) := by
  unfold gGraph
  rw [← app_lfpFamIn_eq (subsetClosed_tg ℓ).dropClosed (empty_mem_tg ℓ) ⟨_, gStep_closed hB⟩
      (gStep_mono hpred) (gStep_maps hB) hu,
    app_app_gStep (lfpFamIn_mem (empty_mem_tg ℓ) _ _) hu]

/-- Every value of the graph lies in the bound. -/
theorem gGraph_mem_B {hDec : DefRel 2 fun v => Dec (v 0) (v 1)}
    {hpredDef : DefFun 1 fun v => pred (v 0)}
    {hBdef : DefFun 1 fun v => B (v 0)}
    {hst : DefFun 2 fun v => st (v 0) (v 1)}
    (hB : ∀ u, u ∈ˢ U → B u ∈ˢ (univ ℓ : V))
    (hpred : ∀ u, u ∈ˢ U → ∀ d, Dec u d → pred d ⊆ˢ U) {u v : V} (hu : u ∈ˢ U)
    (hv : v ∈ˢ app (gGraph ℓ U Dec pred B st hDec hpredDef hBdef hst) u) : v ∈ˢ B u := by
  rw [app_gGraph_eq hB hpred hu] at hv
  exact (mem_gFibre.mp hv).1

end Graph

/-! ## The kit -/

/-- **The recursion data of a family over its majors** — first-order
definable over `V`, with `HasSep`-guarded induction on the majors. -/
structure GraphRecKit (ℓ : Nat) (U : V) where
  /-- `u` decodes as `d : V`. -/
  Dec : V → V → Prop
  /-- the recursive calls' majors at a decoding -/
  pred : V → V
  /-- the bound: the conclusion at the major -/
  B : V → V
  /-- the step: the rule's right-hand side at a decoding, the `ih`s read off `g` -/
  st : V → V → V
  /-- `Dec` is first-order definable -/
  hDec_def : DefRel 2 fun v => Dec (v 0) (v 1)
  /-- `pred` is first-order definable -/
  hpred_def : DefFun 1 fun v => pred (v 0)
  /-- `B` is first-order definable -/
  hB_def : DefFun 1 fun v => B (v 0)
  /-- `st` is first-order definable -/
  hst_def : DefFun 2 fun v => st (v 0) (v 1)
  /-- the predecessors are majors -/
  hpred : ∀ u, u ∈ˢ U → ∀ d, Dec u d → pred d ⊆ˢ U
  /-- the bound is a set of the eliminating level -/
  hB : ∀ u, u ∈ˢ U → B u ∈ˢ (univ ℓ : V)
  /-- the step lands in the bound (the rule's certified typing) -/
  hst : ∀ u, u ∈ˢ U → ∀ d, Dec u d → ∀ g,
    g ∈ˢ piSet (pred d)
      (fun j => app (gGraph ℓ U Dec pred B st hDec_def hpred_def hB_def hst_def) j) →
    st d g ∈ˢ B u
  /-- **the sort-dependent fact**: decodings are unique, or the bound is a subsingleton -/
  huniq : ∀ u, u ∈ˢ U → ∀ d d', Dec u d → Dec u d' →
    d = d' ∨ ∀ v v', v ∈ˢ B u → v' ∈ˢ B u → v = v'
  /-- **the induction principle of the majors** (guarded by `HasSep U P`):
  a property that holds at a major whenever it holds at the predecessors
  of SOME decoding holds everywhere -/
  ind : ∀ P : V → Prop, HasSep U P →
    (∀ u, u ∈ˢ U → (∃ d, Dec u d ∧ ∀ j, j ∈ˢ pred d → P j) → P u) → ∀ u, u ∈ˢ U → P u

/-- `huniq` from unique decodings (regimes WF and SQ). -/
theorem huniq_of_dec {U : V} {Dec : V → V → Prop} {B : V → V}
    (h : ∀ u, u ∈ˢ U → ∀ d d', Dec u d → Dec u d' → d = d') :
    ∀ u, u ∈ˢ U → ∀ d d', Dec u d → Dec u d' →
      d = d' ∨ ∀ v v', v ∈ˢ B u → v' ∈ˢ B u → v = v' :=
  fun u hu d d' hd hd' => Or.inl (h u hu d d' hd hd')

/-- `huniq` from a propositional bound (regime IND, `ℓ = 0`). -/
theorem huniq_of_prop {U : V} {Dec : V → V → Prop} {B : V → V}
    (h : ∀ u, u ∈ˢ U → B u ∈ˢ (univ 0 : V)) :
    ∀ u, u ∈ˢ U → ∀ d d', Dec u d → Dec u d' →
      d = d' ∨ ∀ v v', v ∈ˢ B u → v' ∈ˢ B u → v = v' :=
  fun u hu _ _ _ _ => Or.inr fun _ _ hv hv' =>
    (eq_pt_of_mem_univZero (univ_zero (V := V) ▸ h u hu) hv).trans
      (eq_pt_of_mem_univZero (univ_zero (V := V) ▸ h u hu) hv').symm

namespace GraphRecKit

variable {ℓ : Nat} {U : V} (K : GraphRecKit ℓ U)

/-- The kit's graph. -/
noncomputable def G : V :=
  gGraph ℓ U K.Dec K.pred K.B K.st K.hDec_def K.hpred_def K.hB_def K.hst_def

/-- The kit's recursor: the graph's choice-free selector. -/
noncomputable def recAt (u : V) : V := recSel K.G u

theorem hasGraph_recAt (A : V) : HasGraph A (fun j => K.recAt j) :=
  hasGraph_recSel K.G A

@[fo_def] theorem DefFun.recAt_const_apply {k : Nat} {M : (Fin k → V) → V} (hM : DefFun k M) :
    DefFun k fun env => K.recAt (M env) := by
  unfold recAt; fo_def

theorem app_G_eq {u : V} (hu : u ∈ˢ U) :
    app K.G u = gFibre K.Dec K.pred K.B K.st K.G u (by fo_def [gFibrePred, K.hDec_def, K.hpred_def, K.hst_def]) :=
  app_gGraph_eq K.hB K.hpred hu

theorem graph_mem_B {u v : V} (hu : u ∈ˢ U) (hv : v ∈ˢ app K.G u) : v ∈ˢ K.B u :=
  gGraph_mem_B K.hB K.hpred hu hv

/-- **The recursion theorem, from induction**: the graph has exactly
one value at every major. -/
theorem exu : ∀ u, u ∈ˢ U → Single K.G u := by
  refine K.ind (fun u => Single K.G u) (hasSep_of_defPred (defPred_single K.G)) ?_
  intro u hu ⟨d, hd, hP⟩
  -- the choice function over the decoding's predecessors
  have hg : graph (fun j => recSel K.G j) (K.pred d)
      ∈ˢ piSet (K.pred d) (fun j => app K.G j) :=
    graph_mem_piSet fun j hj => recSel_mem (hP j hj)
  constructor
  · refine ⟨K.st d (graph (fun j => recSel K.G j) (K.pred d)), ?_⟩
    rw [K.app_G_eq hu]
    exact mem_gFibre.mpr ⟨K.hst u hu d hd _ hg, d, hd, _, hg, rfl⟩
  · intro v v' hv hv'
    rw [K.app_G_eq hu] at hv hv'
    obtain ⟨hvB, d₁, hd₁, g₁, hg₁, rfl⟩ := mem_gFibre.mp hv
    obtain ⟨hvB', d₂, hd₂, g₂, hg₂, rfl⟩ := mem_gFibre.mp hv'
    rcases K.huniq u hu d d₁ hd hd₁ with rfl | hsub
    · rcases K.huniq u hu d d₂ hd hd₂ with rfl | hsub
      · congr 1
        exact eq_of_mem_piSet_app_eq hg₁ hg₂ fun j hj =>
          (hP j hj).2 _ _ (app_mem_of_mem_piSet hg₁ hj) (app_mem_of_mem_piSet hg₂ hj)
      · exact hsub _ _ hvB hvB'
    · exact hsub _ _ hvB hvB'

theorem rec_mem_G {u : V} (hu : u ∈ˢ U) : K.recAt u ∈ˢ app K.G u :=
  recSel_mem (K.exu u hu)

/-- **Typing**: the recursor's value lies in the bound. -/
theorem rec_mem_B {u : V} (hu : u ∈ˢ U) : K.recAt u ∈ˢ K.B u :=
  K.graph_mem_B hu (K.rec_mem_G hu)

/-- The recursor's graph over a decoding's predecessors is a choice of
graph values. -/
theorem recGraph_mem_piSet {u d : V} (hu : u ∈ˢ U) (hd : K.Dec u d)
    {hG : HasGraph (K.pred d) (fun j => K.recAt j)} :
    graph (fun j => K.recAt j) (K.pred d) hG ∈ˢ
      piSet (K.pred d) (fun j => app K.G j) :=
  graph_mem_piSet fun j hj => K.rec_mem_G (K.hpred u hu d hd j hj)

/-- **The ι law, at ANY decoding**: the recursor at a major is the
step at that decoding, the `ih`s being the recursor at the
predecessors. -/
theorem rec_eq {u d : V} (hu : u ∈ˢ U) (hd : K.Dec u d)
    {hG : HasGraph (K.pred d) (fun j => K.recAt j)} :
    K.recAt u = K.st d (graph (fun j => K.recAt j) (K.pred d) hG) := by
  have hv := K.rec_mem_G hu
  rw [K.app_G_eq hu] at hv
  obtain ⟨hvB, d₁, hd₁, g₁, hg₁, heq⟩ := mem_gFibre.mp hv
  rcases K.huniq u hu d d₁ hd hd₁ with rfl | hsub
  · rw [heq]
    congr 1
    refine eq_of_mem_piSet_app_eq hg₁ (K.recGraph_mem_piSet hu hd) fun j hj => ?_
    rw [app_graph hj]
    exact (K.exu j (K.hpred u hu d hd j hj)).2 _ _ (app_mem_of_mem_piSet hg₁ hj)
      (K.rec_mem_G (K.hpred u hu d hd j hj))
  · exact hsub _ _ hvB (K.hst u hu d hd _ (K.recGraph_mem_piSet hu hd))

end GraphRecKit

/-- Joint parameter definability of `(K env).recAt (M env)` for a family of
kits varying over an outer parameter tuple `env : Fin k → V` (e.g. a prefix
spine in `BlockRecTower.famCandG`). -/
@[fo_def] theorem DefFun.recAt_apply {k : Nat} {ℓ : Nat}
    {U : (Fin k → V) → V}
    (K : ∀ env : Fin k → V, GraphRecKit ℓ (U env))
    {M : (Fin k → V) → V}
    (hU : DefFun k U)
    (hDec : DefRelCtx fun p : (Fin k → V) × V × V => (K p.1).Dec p.2.1 p.2.2)
    (hpred : DefFunCtx fun p : (Fin k → V) × V => (K p.1).pred p.2)
    (hB : DefFunCtx fun p : (Fin k → V) × V => (K p.1).B p.2)
    (hst : DefFunCtx fun p : (Fin k → V) × V × V => (K p.1).st p.2.1 p.2.2)
    (hM : DefFun k M) :
    DefFun k fun env => (K env).recAt (M env) := by
  unfold GraphRecKit.recAt GraphRecKit.G; fo_def

end ConLeche.SetTheory
