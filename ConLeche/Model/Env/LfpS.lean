module

public import ConLeche.Model.Env.LawsS
public import ConLeche.SetModel.Access
import ConLeche.SetModel.PiTele

public section

/-!
# The lfp clause of an inductive block, on values (task NOTERM, L2)

`Model/Env/BlockLfp.lean`'s `LfpDatum`/`LfpClause` and `Model/Env/EnvModelM.lean`'s
`LfpStored`/`LfpReads`/`LfpCtorReads`/`LfpCaps`, with every `Term` telescope a value
telescope (`TeleS`, `SetModel/TupleTower.lean`) and every frame a list of values:

| `LfpDatum` (Term) | `LfpDatumS` (values) |
|---|---|
| `params ψ : List Term`, read at a frame `ρp` with `Sat (params ψ).reverse ρp` | `params ψ : TeleS V nP`, a frame is `ps : List V` with `FitsS (params ψ) ps` |
| `pars m ψ` (`Sat`-equivalent to `params`) | `pars m ψ : TeleS V nP` (`FitsS`-equivalent; the length is the type's) |
| `ids c ψ : List Term` under the parameters | `ids c ψ ps : TeleS V (nIdx c)` |
| `fields ψ c j : List Term` under parameters, holes and earlier fields | `fields ψ c j ps hs : TeleS V (nF c j)` at the parameters `ps` and holes `hs` |
| `resIdx ψ c j : List Term` under the fields | `resIdx ψ c j ps hs fs : List V` |
| `idx ψ ρp c = idxSet (u c ψ) ρp (ids c ψ)` | `idx ψ ps c = towerSet (u c ψ) (ids c ψ ps)` |
| `holeVal` (`holeFam`, a λ-tower over a Term telescope) | `lamTele (ids m ψ ps) …` |
| `tupW u is` | `ptAt u (mkTower is)` |
| `FieldsEqOn` (Term domains agreeing under `Sat`) | `TeleEq` |
| `frame ψ ρp X` (`consList` of the holes) | `holes ψ ps X : List V` |
| `SpineFit`, `IdxOk`, `FieldsOkB` | `FitsS`, `TeleIn` |
| the leaf `acval (member mm) ψ` | `M (member mm) (lps.map ψ)` (the block's level parameters `lps`) |

The block records (`LfpOkS`): the clause `LfpClauseS`, the stored names `LfpStoredS`, the
formers' values `LfpReadsS`, the constructors' hole telescopes `LfpCtorReadsS`, the capability
records `LfpCapsS`, the constructors read back `LfpCtorResS` (the converse of the
parameter clause, `LfpCtorParsS`, and the result indices as the stored type's conclusion
arguments, `LfpResIdxS`) and, last, the formers' converse parameter clause `LfpFamParsS`.

The clause's derived facts — accessibility, (W), monotonicity, the fixed point and its case
analysis, the fit's growth — are proved here on the value datum exactly as on the old one.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq projS towerSet mkTower ptAt)
open ConLeche (Name Level Env Expr ConstantVal ConstantInfo IndCaps σ₀ ρ₀)

universe w

/-- **The part of a block's representation the lfp clause reads**, on values (see the module
docstring). -/
structure LfpDatumS (V : Type w) where
  /-- the members' names, by position -/
  names : List Name
  /-- the block's level parameters (the leaves are read at `lps.map ψ`) -/
  lps : List Name
  /-- the number of members -/
  k : Nat
  /-- the operator's width (members, then instance components) -/
  N : Nat
  /-- the result sort's value, per level assignment -/
  w : (Name → Nat) → Nat
  /-- the number of parameters -/
  nP : Nat
  /-- the parameter telescope -/
  params : (Name → Nat) → TeleS V nP
  /-- member `m`'s own parameter telescope (its former's binders) -/
  pars : Nat → (Name → Nat) → TeleS V nP
  /-- per component: the number of indices -/
  nIdx : Nat → Nat
  /-- per component: its index telescope at the parameters -/
  ids : (c : Nat) → (Name → Nat) → List V → TeleS V (nIdx c)
  /-- per component: its index-tuple sort -/
  u : Nat → (Name → Nat) → Nat
  /-- the tuple operator, at a level assignment and the parameters -/
  Φ : (Name → Nat) → List V → (Nat → V) → Nat → V
  /-- the constructor injections -/
  inj : (Name → Nat) → Nat → Nat → List V → V
  /-- component `c`'s constructor count -/
  nctors : Nat → Nat
  /-- component `c`'s constructor `j`'s name -/
  ctorName : Nat → Nat → Name
  /-- component `c`'s constructor `j`'s field count -/
  nF : Nat → Nat → Nat
  /-- component `c`'s constructor `j`'s field telescope with holes: at the parameters and one
  hole value per member -/
  fields : (Name → Nat) → (c j : Nat) → List V → List V → TeleS V (nF c j)
  /-- component `c`'s constructor `j`'s result index values, at the parameters, the holes and
  the fields -/
  resIdx : (Name → Nat) → Nat → Nat → List V → List V → List V → List V

namespace LfpDatumS

variable {V : Type w} [SetTheory V] (D : LfpDatumS V)

/-- Member `mm`'s name. -/
@[expose] def member (mm : Nat) : Name := D.names.getD mm .anonymous

/-- The tuple of index-tuple sets at the parameters. -/
@[expose] noncomputable def idx (ψ : Name → Nat) (ps : List V) : Nat → V :=
  fun c => towerSet (D.u c ψ) (D.ids c ψ ps)

/-- **The carrier**: the least pre-fixed tuple of the operator. -/
@[expose] noncomputable def carrier (ψ : Name → Nat) (ps : List V) : Nat → V :=
  lfpTuple (D.w ψ) D.N (D.idx ψ ps) (D.Φ ψ ps)

/-- **Member `m`'s hole value** at the tuple `X`: the abstraction over its indices of `X m` at
the index tuple. -/
@[expose] noncomputable def holeVal (ψ : Name → Nat) (ps : List V) (X : Nat → V) (m : Nat) : V :=
  lamTele (D.ids m ψ ps) fun is => SetTheory.app (X m) (ptAt (D.u m ψ) (mkTower is))

/-- **The holes** at `(ps, X)`, one per member. -/
@[expose] noncomputable def holes (ψ : Name → Nat) (ps : List V) (X : Nat → V) : List V :=
  (List.range D.k).map (D.holeVal ψ ps X)

/-- **The hole fit**: `fs` fits component `c`'s constructor `j` at the holes of `(ps, X)`, and
its result index values are the components of the index tuple `t`. -/
@[expose] def HFits (ψ : Name → Nat) (ps : List V) (X : Nat → V) (t : V) (c j : Nat) (fs : List V) :
    Prop :=
  j < D.nctors c ∧ FitsS (D.fields ψ c j ps (D.holes ψ ps X)) fs ∧
    (D.resIdx ψ c j ps (D.holes ψ ps X) fs).length = D.nIdx c ∧
    ∀ l, l < D.nIdx c → (D.resIdx ψ c j ps (D.holes ψ ps X) fs).getD l empty = projS l t

/-- **The hole fit is accessible with the bound `A`** (`LfpDatum.FitAcc`). -/
@[expose] def FitAcc (ψ : Name → Nat) (ps : List V) (A : V) : Prop :=
  ∀ X, InTupleSpace (D.w ψ) D.N (D.idx ψ ps) X → ∀ c, c < D.N → ∀ (t : V) (j : Nat) (fs : List V),
    D.HFits ψ ps X t c j fs → ∃ (B : V) (g : V → Nat × V × V), B ⊆ˢ A ∧
      (∀ b, b ∈ˢ B → InTup D.N (D.idx ψ ps) X (g b)) ∧
      ∀ X', InTupleSpace (D.w ψ) D.N (D.idx ψ ps) X' →
        (∀ b, b ∈ˢ B → InTup D.N (D.idx ψ ps) X' (g b)) → D.HFits ψ ps X' t c j fs

variable {D}

/-- **An accessible fit grows with the tuple.** -/
theorem FitAcc.mono {ψ : Name → Nat} {ps : List V} {A : V} (h : D.FitAcc ψ ps A)
    {X Y : Nat → V} (hX : InTupleSpace (D.w ψ) D.N (D.idx ψ ps) X)
    (hY : InTupleSpace (D.w ψ) D.N (D.idx ψ ps) Y) (hXY : TupleLe D.N (D.idx ψ ps) X Y)
    {c : Nat} (hc : c < D.N) {t : V} {j : Nat} {fs : List V} (hf : D.HFits ψ ps X t c j fs) :
    D.HFits ψ ps Y t c j fs := by
  obtain ⟨B, g, -, hg, hs⟩ := h X hX c hc t j fs hf
  exact hs Y hY fun b hb =>
    ⟨(hg b hb).1, (hg b hb).2.1, hXY _ (hg b hb).1 _ (hg b hb).2.1 _ (hg b hb).2.2⟩

/-- **An operator whose fibres are the injections of an accessible fit is accessible.** -/
theorem FitAcc.accTuple {ψ : Name → Nat} {ps : List V} {A : V} (h : D.FitAcc ψ ps A)
    (hfib : ∀ X, InTupleSpace (D.w ψ) D.N (D.idx ψ ps) X → ∀ c, c < D.N →
      ∀ t, t ∈ˢ D.idx ψ ps c → ∀ x,
        x ∈ˢ SetTheory.app (D.Φ ψ ps X c) t ↔ ∃ j fs, D.HFits ψ ps X t c j fs ∧ x = D.inj ψ c j fs) :
    AccTuple (D.w ψ) D.N (D.idx ψ ps) D.N (D.idx ψ ps) (D.Φ ψ ps) A := by
  intro X hX c hc t ht x hx
  obtain ⟨j, fs, hf, rfl⟩ := (hfib X hX c hc t ht x).mp hx
  obtain ⟨B, g, hB, hg, hs⟩ := h X hX c hc t j fs hf
  exact ⟨B, g, hB, hg, fun X' hX' h' => (hfib X' hX' c hc t ht _).mpr ⟨j, fs, hs X' hX' h', rfl⟩⟩

/-- **A hole applied to fitting indices is the tuple's component** at the index tuple. -/
theorem holeVal_app {ψ : Name → Nat} {ps : List V} {X : Nat → V} {m : Nat} {is : List V}
    (his : FitsS (D.ids m ψ ps) is) :
    appList (D.holeVal ψ ps X m) is = SetTheory.app (X m) (ptAt (D.u m ψ) (mkTower is)) :=
  appList_lamTele _ his

end LfpDatumS

variable {V : Type w} [SetTheory V]

/-- **The lfp clause** of the block `D` in the model `M` (`LfpClause`), on values. -/
structure LfpClauseS (M : Name → List Nat → V) (D : LfpDatumS V) : Prop where
  /-- the members come first among the components -/
  kN : D.k ≤ D.N
  /-- every component's index telescope lies in its index sort, at fitting parameters -/
  idxOk : ∀ (ψ : Name → Nat) (ps : List V), FitsS (D.params ψ) ps →
    ∀ c, c < D.N → TeleIn (D.u c ψ) (D.ids c ψ ps)
  /-- `Φ` maps the tuple space into itself -/
  maps : ∀ (ψ : Name → Nat) (ps : List V), FitsS (D.params ψ) ps →
    MapsTuple (D.w ψ) D.N (D.idx ψ ps) (D.Φ ψ ps)
  /-- the hole fit is accessible, with a bound of the level at a `Type`-valued block -/
  fitAcc : ∀ (ψ : Name → Nat) (ps : List V), FitsS (D.params ψ) ps →
    ∃ A, (D.w ψ ≠ 0 → A ∈ˢ (tg (D.w ψ) : V)) ∧ D.FitAcc ψ ps A
  /-- what `Φ` is: component `c`'s fibre at `(X, t)` is the injections of the hole fits -/
  fibre : ∀ (ψ : Name → Nat) (ps : List V), FitsS (D.params ψ) ps →
    ∀ X, InTupleSpace (D.w ψ) D.N (D.idx ψ ps) X → ∀ c, c < D.N →
    ∀ t, t ∈ˢ D.idx ψ ps c → ∀ x,
      x ∈ˢ SetTheory.app (D.Φ ψ ps X c) t ↔ ∃ j fs, D.HFits ψ ps X t c j fs ∧ x = D.inj ψ c j fs
  /-- the leaf: a member's former at fitting parameters and its own indices is the carrier's
  component at the index tuple -/
  leaf : ∀ mm, mm < D.k → ∀ (ψ : Name → Nat) (ps is : List V),
    FitsS (D.params ψ) ps → FitsS (D.ids mm ψ ps) is →
    appList (M (D.member mm) (D.lps.map ψ)) (ps ++ is)
      = SetTheory.app (D.carrier ψ ps mm) (ptAt (D.u mm ψ) (mkTower is))
  /-- at a `Prop`-valued block every injection is the point -/
  mkZero : ∀ ψ : Name → Nat, D.w ψ = 0 → ∀ c j fs, D.inj ψ c j fs = pt
  /-- at a `Type`-valued block the injections are injective across a component's constructors -/
  mkInj : ∀ ψ : Name → Nat, D.w ψ ≠ 0 → ∀ c, c < D.N → ∀ j fs j' fs',
    j < D.nctors c → j' < D.nctors c →
    fs.length = D.nF c j → fs'.length = D.nF c j' →
    D.inj ψ c j fs = D.inj ψ c j' fs' → j = j' ∧ fs = fs'
  /-- the constructors: at fitting parameters and a hole fit at the carrier, the injection -/
  ctor : ∀ c, c < D.N → ∀ j (ψ : Name → Nat) (ps fs : List V) (t : V),
    FitsS (D.params ψ) ps → t ∈ˢ D.idx ψ ps c →
    D.HFits ψ ps (D.carrier ψ ps) t c j fs →
    appList (M (D.ctorName c j) (D.lps.map ψ)) (ps ++ fs) = D.inj ψ c j fs
  /-- each member's own parameter telescope fits exactly where the block's does -/
  parsFit : ∀ mm, mm < D.k → ∀ (ψ : Name → Nat) (ps : List V),
    FitsS (D.pars mm ψ) ps ↔ FitsS (D.params ψ) ps
  /-- the constructors' result indices fit the index telescope at the carrier -/
  resIdxFit : ∀ (ψ : Name → Nat) (ps : List V), FitsS (D.params ψ) ps →
    ∀ c, c < D.N → ∀ j, j < D.nctors c → ∀ fs : List V,
      FitsS (D.fields ψ c j ps (D.holes ψ ps (D.carrier ψ ps))) fs →
      FitsS (D.ids c ψ ps) (D.resIdx ψ c j ps (D.holes ψ ps (D.carrier ψ ps)) fs)
  /-- at a `Type`-valued block no injection is the point -/
  injNePt : ∀ ψ : Name → Nat, D.w ψ ≠ 0 → ∀ c j fs, D.inj ψ c j fs ≠ pt
  /-- above `Prop` the injections read no level -/
  injFrame : ∀ ψ ψ' : Name → Nat, D.w ψ ≠ 0 → D.w ψ' ≠ 0 →
    ∀ c j fs, D.inj ψ c j fs = D.inj ψ' c j fs
  /-- the constructors' fields are small at a `Type`-valued block, at every tuple of the space -/
  fieldsOk : ∀ (ψ : Name → Nat) (ps : List V), FitsS (D.params ψ) ps → D.w ψ ≠ 0 →
    ∀ X, InTupleSpace (D.w ψ) D.N (D.idx ψ ps) X → ∀ c, c < D.N → ∀ j, j < D.nctors c →
      TeleIn (D.w ψ) (D.fields ψ c j ps (D.holes ψ ps X))

namespace LfpClauseS

variable {M : Name → List Nat → V} {D : LfpDatumS V}

/-- **Transport**: the clause reads the model only at the members' and constructors' names. -/
theorem congr (h : LfpClauseS M D) {M' : Name → List Nat → V}
    (hag : ∀ mm, mm < D.k → M' (D.member mm) = M (D.member mm))
    (hagC : ∀ c, c < D.N → ∀ j, j < D.nctors c → M' (D.ctorName c j) = M (D.ctorName c j)) :
    LfpClauseS M' D where
  kN := h.kN
  idxOk := h.idxOk
  maps := h.maps
  fitAcc := h.fitAcc
  fibre := h.fibre
  leaf := fun mm hmm ψ ps is hp hi => by rw [hag mm hmm]; exact h.leaf mm hmm ψ ps is hp hi
  mkZero := h.mkZero
  mkInj := h.mkInj
  ctor := fun c hc j ψ ps fs t hp ht hf => by
    rw [hagC c hc j hf.1]; exact h.ctor c hc j ψ ps fs t hp ht hf
  parsFit := h.parsFit
  resIdxFit := h.resIdxFit
  injNePt := h.injNePt
  injFrame := h.injFrame
  fieldsOk := h.fieldsOk

/-- **The operator is accessible** (`AccW`). -/
theorem acc (h : LfpClauseS M D) (ψ : Name → Nat) (ps : List V) (hp : FitsS (D.params ψ) ps) :
    AccW (D.w ψ) D.N (D.idx ψ ps) (D.Φ ψ ps) :=
  (h.fitAcc ψ ps hp).elim fun A hA => ⟨A, hA.1, hA.2.accTuple (h.fibre ψ ps hp)⟩

/-- **The hole fit grows with the tuple.** -/
theorem fitsMono (h : LfpClauseS M D) (ψ : Name → Nat) (ps : List V) (hp : FitsS (D.params ψ) ps)
    (X Y : Nat → V) (hX : InTupleSpace (D.w ψ) D.N (D.idx ψ ps) X)
    (hY : InTupleSpace (D.w ψ) D.N (D.idx ψ ps) Y) (hXY : TupleLe D.N (D.idx ψ ps) X Y)
    (c : Nat) (hc : c < D.N) (t : V) (j : Nat) (fs : List V) (hf : D.HFits ψ ps X t c j fs) :
    D.HFits ψ ps Y t c j fs :=
  (h.fitAcc ψ ps hp).elim fun _ hA => hA.2.mono hX hY hXY hc hf

/-- **(W)**: the operator has a closed tuple. -/
theorem closed (h : LfpClauseS M D) {ψ : Name → Nat} {ps : List V} (hp : FitsS (D.params ψ) ps) :
    ∃ L, IsClosedTuple (D.w ψ) D.N (D.idx ψ ps) (D.Φ ψ ps) L :=
  (h.acc ψ ps hp).closed (h.maps ψ ps hp)

/-- **The operator is monotone.** -/
theorem mono (h : LfpClauseS M D) {ψ : Name → Nat} {ps : List V} (hp : FitsS (D.params ψ) ps) :
    MonoTuple (D.w ψ) D.N (D.idx ψ ps) (D.Φ ψ ps) :=
  (h.acc ψ ps hp).mono

/-- **The carrier is a fixed point**, componentwise. -/
theorem carrier_eq (h : LfpClauseS M D) {ψ : Name → Nat} {ps : List V}
    (hp : FitsS (D.params ψ) ps) {c : Nat} (hc : c < D.N) :
    D.Φ ψ ps (D.carrier ψ ps) c = D.carrier ψ ps c :=
  lfpTuple_eq (h.closed hp) (h.mono hp) (h.maps ψ ps hp) hc

/-- **The carrier's case analysis**: an element of component `c`'s carrier is the injection of
a hole fit at the carrier. -/
theorem carrier_case (h : LfpClauseS M D) {ψ : Name → Nat} {ps : List V}
    (hp : FitsS (D.params ψ) ps) {c : Nat} (hc : c < D.N) {t : V} (ht : t ∈ˢ D.idx ψ ps c)
    {x : V} (hx : x ∈ˢ SetTheory.app (D.carrier ψ ps c) t) :
    ∃ j fs, D.HFits ψ ps (D.carrier ψ ps) t c j fs ∧ x = D.inj ψ c j fs := by
  rw [← h.carrier_eq hp hc] at hx
  exact (h.fibre ψ ps hp _ (lfpTuple_mem _ _ _ _) c hc t ht x).mp hx

/-- **A hole fit at the carrier is a member**: the injection lies in the carrier's fibre. -/
theorem inj_mem (h : LfpClauseS M D) {ψ : Name → Nat} {ps : List V}
    (hp : FitsS (D.params ψ) ps) {c : Nat} (hc : c < D.N) {t : V} (ht : t ∈ˢ D.idx ψ ps c)
    {j : Nat} {fs : List V} (hf : D.HFits ψ ps (D.carrier ψ ps) t c j fs) :
    D.inj ψ c j fs ∈ˢ SetTheory.app (D.carrier ψ ps c) t := by
  rw [← h.carrier_eq hp hc]
  exact (h.fibre ψ ps hp _ (lfpTuple_mem _ _ _ _) c hc t ht _).mpr ⟨j, fs, hf, rfl⟩

/-- **Induction on the carrier** (task NOTERM, L5 Block; what a member class's `GraphRecKit.ind`
row reads): a property of the carrier's elements, one per component and index tuple, holds on
the whole carrier as soon as it holds at every injection of a hole fit at a tuple of the space
below the carrier all of whose elements have it (`lfpTuple_induction` at the separated tuple,
read through `fibre`). -/
theorem induction (h : LfpClauseS M D) {ψ : Name → Nat} {ps : List V}
    (hp : FitsS (D.params ψ) ps) (P : Nat → V → V → Prop)
    (hP : ∀ Y, InTupleSpace (D.w ψ) D.N (D.idx ψ ps) Y →
      TupleLe D.N (D.idx ψ ps) Y (D.carrier ψ ps) →
      (∀ m, m < D.N → ∀ t, t ∈ˢ D.idx ψ ps m → ∀ y, y ∈ˢ SetTheory.app (Y m) t → P m t y) →
      ∀ c, c < D.N → ∀ t, t ∈ˢ D.idx ψ ps c → ∀ j fs, D.HFits ψ ps Y t c j fs →
        P c t (D.inj ψ c j fs)) :
    ∀ c, c < D.N → ∀ t, t ∈ˢ D.idx ψ ps c → ∀ x, x ∈ˢ SetTheory.app (D.carrier ψ ps c) t →
      P c t x := by
  refine lfpTuple_induction (h.closed hp) (h.mono hp) (h.maps ψ ps hp) P
    fun c hc t ht x hx => ?_
  have hS := sepTuple_mem (D.w ψ) D.N (D.idx ψ ps) (D.Φ ψ ps) P
  obtain ⟨j, fs, hf, rfl⟩ := (h.fibre ψ ps hp _ hS c hc t ht x).mp hx
  exact hP _ hS (sepTuple_le _ _ _ _ P)
    (fun m _ t ht y hy => (mem_app_sepTuple_imp ht hy).2) c hc t ht j fs hf

end LfpClauseS

/-! ## The block records -/

/-- **A recorded block is stored** (`LfpStored`, model-free). -/
@[expose] def LfpStoredS (env : Env) (D : LfpDatumS V) : Prop :=
  (∀ mm, mm < D.k → ∃ cv caps, env.find? (D.member mm) = some (.indInfo cv caps)) ∧
  ∀ c, c < D.N → ∀ j, j < D.nctors c →
    ∃ cv nP nF iT, env.find? (D.ctorName c j) = some (.ctorInfo cv nP nF iT)

/-- **A recorded block's formers have its telescope's value** (`LfpReads`): a former showing
its telescope is syntactically an `n`-fold `∀` over a sort, and its stored type's value is the
function space over its own parameters and indices into the block's universe. -/
@[expose] def LfpReadsS (env : Env) (M : Name → List Nat → V) (D : LfpDatumS V) : Prop :=
  ∀ mm, mm < D.k → ∃ cv caps, env.find? (D.member mm) = some (.indInfo cv caps) ∧
    cv.levelParams = D.lps ∧ D.nP + D.nIdx mm = caps.nparams + caps.nIdx ∧
    (ConLeche.formerDefHeaded cv = false →
      (cv.type.stripPis (caps.nparams + caps.nIdx)).isSome = true ∧
      ∃ s, piBody (caps.nparams + caps.nIdx) cv.type = .sort s) ∧
    (∀ ψ : Name → Nat, evalS M ψ cv.type =
      piTele (D.pars mm ψ) fun ps => piTele (D.ids mm ψ ps) fun _ => univ (D.w ψ)) ∧
    ∀ ψ₁ ψ₂ : Name → Nat, (∀ q ∈ cv.levelParams, ψ₁ q = ψ₂ q) → D.w ψ₁ = D.w ψ₂

/-- The free-variable valuation of a canonical crest: the parameters at levels `0 ..< nP`,
then the holes. -/
@[expose] noncomputable def crestVal (ps hs : List V) : Nat → V := fun l => (ps ++ hs).getD l empty

/-- **A recorded block's constructors read as their hole telescopes** (`LfpCtorReads`): the
stored constructor type's parameters fit where the block's do; its canonical abstraction
(`nestCanonCrest`, every member application abstracted) mentions no member, and read at the
parameters and holes is an `nF`-fold `∀` whose domains agree with the clause's fields with
holes and whose body is member `c`'s hole at the result indices — at every hole frame whose
holes lie in their hole types; the result indices are the body's arguments' values (read by a
container frame at another frame's holes, task NOTERM sub-lane N). -/
@[expose] def LfpCtorReadsS (env : Env) (M : Name → List Nat → V) (D : LfpDatumS V) : Prop :=
  D.names.length = D.k ∧
  ∀ c, c < D.k → ∀ j, j < D.nctors c → ∃ cv iT,
    env.find? (D.ctorName c j) = some (.ctorInfo cv D.nP (D.nF c j) iT) ∧
    cv.type.hasFvar = false ∧ cv.levelParams = D.lps ∧
    (∀ (ψ : Name → Nat) (ps : List V), FitsS (D.params ψ) ps →
      (cv.type.stripPis D.nP).isSome = true → FitsS (teleS M ψ D.nP cv.type) ps) ∧
    ∃ A, ConLeche.nestCanonCrest D.names (cv.levelParams.map .param) D.nP cv.type = some A ∧
      A.nestOcc D.names 0 0 = false ∧ (A.stripPis (D.nF c j)).isSome = true ∧
      (∃ (ty : Expr) (args : List Expr),
        piBody (D.nF c j) A = Expr.mkAppN (.fvar (D.nP + c) ty) args ∧
        ∀ (ψ : Name → Nat) (ps hs fs : List V), FitsS (D.params ψ) ps →
          D.resIdx ψ c j ps hs fs = args.map (eval M ψ (crestVal ps hs) (pushList fs ρ₀))) ∧
      ∀ (ψ : Name → Nat) (ps hs : List V), FitsS (D.params ψ) ps → hs.length = D.k →
        (∀ m, m < D.k → hs.getD m empty ∈ˢ
          piTele (D.ids m ψ ps) fun _ => (univ (D.w ψ) : V)) →
        TeleEq (evalTele M ψ (crestVal ps hs) (D.nF c j) ρ₀ A) (D.fields ψ c j ps hs) ∧
        ∀ fs : List V, FitsS (D.fields ψ c j ps hs) fs →
          eval M ψ (crestVal ps hs) (pushList fs ρ₀) (piBody (D.nF c j) A) =
            appList (hs.getD c empty) (D.resIdx ψ c j ps hs fs)

/-- **A recorded block's capability records and constructor shapes** (`LfpCaps`). -/
@[expose] def LfpCapsS (env : Env) (D : LfpDatumS V) : Prop :=
  (∀ mm, mm < D.k → ∃ cv caps, env.find? (D.member mm) = some (.indInfo cv caps) ∧
    (∀ ψ : Name → Nat, D.w ψ = 0 → (ConLeche.formerZ cv).holds ψ = true) ∧
    D.nP + D.nIdx mm = caps.nparams + caps.nIdx) ∧
  ∀ c, c < D.k → ∀ j, j < D.nctors c → ∃ cv nPc nF iT,
    env.find? (D.ctorName c j) = some (.ctorInfo cv nPc nF iT) ∧
    ∃ (bs : List Expr) (es : List Expr),
      cv.type.stripPis (nPc + nF)
        = some (bs, Expr.mkAppN (.const (D.member c) (cv.levelParams.map .param))
            (ConLeche.structPsAt nF nPc ++ es))

/-- **The converse of `LfpCtorReadsS`'s parameter clause**: a stored constructor's own
parameter binders, read at the model, fit only where the block's parameters do. -/
@[expose] def LfpCtorParsS (env : Env) (M : Name → List Nat → V) (D : LfpDatumS V) : Prop :=
  ∀ c, c < D.k → ∀ j, j < D.nctors c → ∀ (cv : ConstantVal) (iT : Name),
    env.find? (D.ctorName c j) = some (.ctorInfo cv D.nP (D.nF c j) iT) →
    ∀ (ψ : Name → Nat) (ps : List V), FitsS (teleS M ψ D.nP cv.type) ps → FitsS (D.params ψ) ps

/-- **The recorded result indices are the stored constructor type's**: at fitting parameters
and fields at the carrier's holes, the clause's `resIdx` is the stored constructor type's
conclusion's arguments past its `nP` parameter arguments, read at the model.
(`LfpCtorReadsS` reads the crest's body only as a value, `appList hole (resIdx …)`; this pins
its arguments.) -/
@[expose] def LfpResIdxS (env : Env) (M : Name → List Nat → V) (D : LfpDatumS V) : Prop :=
  ∀ c, c < D.k → ∀ j, j < D.nctors c → ∀ (cv : ConstantVal) (iT : Name),
    env.find? (D.ctorName c j) = some (.ctorInfo cv D.nP (D.nF c j) iT) →
    ∀ (ψ : Name → Nat) (ps fs : List V), FitsS (D.params ψ) ps →
      FitsS (D.fields ψ c j ps (D.holes ψ ps (D.carrier ψ ps))) fs →
      ((piBody (D.nF c j) (piBody D.nP cv.type)).getAppArgs.drop D.nP).map
          (eval M ψ σ₀ (pushList fs (pushList ps ρ₀))) =
        D.resIdx ψ c j ps (D.holes ψ ps (D.carrier ψ ps)) fs

/-- **A recorded block's constructors, read back** (task NOTERM, block install sub-lane R):
the converse parameter clause (`LfpCtorParsS`) and the result-index clause (`LfpResIdxS`), what
the generated recursors read of every recorded block beyond `LfpCtorReadsS`. -/
@[expose] def LfpCtorResS (env : Env) (M : Name → List Nat → V) (D : LfpDatumS V) : Prop :=
  LfpCtorParsS env M D ∧ LfpResIdxS env M D

/-- **A recorded family's stored telescope fits only at the block's parameters** (task NOTERM,
L5 Gen bulk W8; the formers' twin of `LfpCtorParsS`): a stored member whose type shows its
telescope (`formerDefHeaded = false`, so its family telescope is its stored type) has its first
`nP` binders, read at the model, fit only where the block's parameters do.

A member stored at a definition-headed type is not covered: its family telescope is its reduct
(`familyTelescope`), which depends on the environment's definitions, and no transport of the
records (the basis renamings, the modular restriction) keeps it.  (No consumer reads this clause
any more: an outside class's rule parameters fit by the stored type's inference,
`genRun_fit1_out`.) -/
@[expose] def LfpFamParsS (env : Env) (M : Name → List Nat → V) (D : LfpDatumS V) : Prop :=
  ∀ mm, mm < D.k → ∀ (cv : ConstantVal) (caps : IndCaps),
    env.find? (D.member mm) = some (.indInfo cv caps) → ConLeche.formerDefHeaded cv = false →
    ∀ (ψ : Name → Nat) (ps : List V), FitsS (teleS M ψ D.nP cv.type) ps → FitsS (D.params ψ) ps

/-- **Everything recorded of one block** (`EnvModelM.lfp_ok`'s conjunction, then
`LfpCtorResS` and, last, `LfpFamParsS`). -/
@[expose] def LfpOkS (env : Env) (M : Name → List Nat → V) (D : LfpDatumS V) : Prop :=
  LfpClauseS M D ∧ LfpStoredS env D ∧ LfpReadsS env M D ∧ LfpCtorReadsS env M D ∧
    LfpCapsS env D ∧ LfpCtorResS env M D ∧ LfpFamParsS env M D

end ConLeche.Model
