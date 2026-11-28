module

public import ConLeche.Model.Inductives.GenRecLawS
public import ConLeche.Model.Inductives.TargetClassS
public import ConLeche.Semantics.EvalClose
public import ConLeche.Verify.Inductives.GenRecRun
public import ConLeche.Verify.Inductives.ClassGenMinorSyn

public section

/-!
# The generated recursor family of a run, on values (task NOTERM, wave B, L5 Gen bulk)

The generated stage's family as ONE `GenFamS` (`GenFamS.lean`), read off the generator `g`
(`GenRecRun.g`) and the class data `C` (`tgtClsOf`, `TargetClassS.lean`) at the
constructors' model `Mc` — the value-level home of the old equation components
(`genIhdAV`, `genIhsAV`, `genRbAV`, `genCallT`) and of `GenRecCtx`:

* `genClsOf`, `genCtorAt`, `genMinorSlot`, `genRecIdx`, `genMotPos` — the generator's
  positions (model-free, unchanged);
* `genIhdS` — the `ih` data of recursor `c`'s `j`-th rule at a prefix spine `xs` and fields
  `fs`: per recursive field, the callee recursor, the `ih` telescope opened at the rule frame
  (`openTele` of `ClassGen.ihParts`' binders), the index arguments and the applied field read at
  the frame's values (`setFs`);
* `genFamOf` — the family: recursor `c`'s telescope is its STORED type's value telescope, its
  motive the prefix's motive slot applied, its minor the prefix's minor slot, its `ih` data
  `genIhdS`;
* `genClsS` — the class data of a run: `tgtClsOf` at the recursor's classes.

Nothing here reads a run; `GenRecFinal.lean` states the rows a run gives of this family.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal TargetMajor ClassGen ClassCtor
  ClassRead ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. The generator's positions (model-free) -/

/-- Recursor `c`'s class (the pre-pass's reading). -/
@[expose] def genClsOf (rd : ClassRead) (c : Nat) : Nat := rd.recCls.getD c 0

/-- Recursor `c`'s `j`-th constructor, as the generator read it. -/
@[expose] def genCtorAt (g : ClassGen) (rd : ClassRead) (c j : Nat) : ClassCtor :=
  (g.ctors.getD (genClsOf rd c) []).getD j default

/-- The prefix slot of the minor premise of recursor `c`'s `j`-th constructor. -/
@[expose] def genMinorSlot (g : ClassGen) (rd : ClassRead) (c j : Nat) : Nat :=
  ((List.range g.slots.length).find? fun s => match g.slots.getD s default with
    | .minor c' C _ => c' == genClsOf rd c && C == (genCtorAt g rd c j).cv.name
    | _ => false).getD 0

/-- The recursor the generated rules call at class `t`: the family's first recursor at that
class (the kernel's `classRecOf`, as a position). -/
@[expose] def genRecIdx (rd : ClassRead) (t : Nat) : Nat :=
  ((List.range rd.recCls.length).find? fun r => rd.recCls.getD r 0 == t).getD 0

/-- The prefix position of class `t`'s motive (`classMotPos`). -/
@[expose] def genMotPos (g : ClassGen) (t : Nat) : Nat :=
  g.nP + (ClassRead.motiveSlot ⟨g.slots, []⟩ t).getD 0

/-! ## 2. The `ih` data on values -/

/-- **The `ih` data of recursor `c`'s `j`-th generated rule** (`genIhdAV` on values), at the
prefix spine `xs` and the fields `fs`: per recursive field `(i, t, tele)` of the constructor
(`ClassCtor.recs`), the callee recursor `genRecIdx rd t`, the `ih` binders (`ClassGen.ihParts`
of the field's walked type, opened at the rule frame `rP + nF`) as a value telescope at the
frame's values, and the index arguments and the applied field read there.  The pieces are those
`classGenRule` builds the rule's `ih` λ from. -/
@[expose] noncomputable def genIhdS (M : Name → List Nat → V) (ψ : Name → Nat) (g : ClassGen)
    (rd : ClassRead) (xs : List V) (c j : Nat) (fs : List V) : List (GenIhS V) :=
  let x := genCtorAt g rd c j
  let D := g.pre.length + x.nF
  let fvs := ((ConLeche.openPisAtFvars x.nF x.tyD g.pre.length).map (·.1)).getD []
  let ws := (ConLeche.targetPiDomsWith fvs x.tyN).getD []
  let σ := setFs σ₀ 0 (xs ++ fs)
  x.recs.map fun q =>
    let bi := (g.ihParts q.2.1 q.2.2 (ws.getD q.1 default) D).getD ([], [])
    { t := genRecIdx rd q.2.1
      n := (bi.1.map g.binder).length
      tele := openTele M ψ ρ₀ σ D (bi.1.map g.binder)
      is := fun as => bi.2.map (eval M ψ (setFs σ D as) ρ₀)
      x := fun as => eval M ψ (setFs σ D as) ρ₀ (Expr.mkAppN (fvs.getD q.1 default) bi.1) }

/-! ## 3. The family -/

/-- Recursor `c`'s index count: its class's. -/
@[expose] def genNIdx (g : ClassGen) (rd : ClassRead) (c : Nat) : Nat :=
  (g.cls.getD (genClsOf rd c) default).nIdx

/-- Recursor `c`'s major position: the prefix and the indices. -/
@[expose] def genNT (g : ClassGen) (rd : ClassRead) (c : Nat) : Nat :=
  g.pre.length + genNIdx g rd c

/-- **The generated family of a run** (`GenFamS`), at the level assignment `ψ`: the classes
`C` (clauses of `Mc`), the motive universe the generator's elimination level, the prefix the
generator's, recursor `c`'s telescope its stored type `tys c`'s value telescope, its motive the
prefix's motive slot of its class applied to the indices and the major, its minors the
prefix's minor slots, its `ih` data `genIhdS`. -/
@[expose] noncomputable def genFamOf (Mc : Name → List Nat → V) (g : ClassGen) (rd : ClassRead)
    (K : Nat) (tys : Nat → Expr) (ψ : Name → Nat) (C : TgtClsS V) (hC : C.Ok Mc K) :
    GenFamS V Mc K (genNT g rd) where
  C := C
  ok := hC
  ℓ := Level.eval ψ g.elim
  rP := g.pre.length
  hrP := fun _ _ => Nat.le_add_right _ _
  T := fun c => evalTele Mc ψ σ₀ (genNT g rd c + 1) ρ₀ (tys c)
  mot := fun xs c is x => appList (xs.getD (genMotPos g (genClsOf rd c)) empty) (is ++ [x])
  mn := fun xs c j => xs.getD (g.nP + genMinorSlot g rd c j) empty
  ihd := genIhdS Mc ψ g rd

/-! ## 4. The class data of a run -/

/-- **The class data of a run** (`tgtClsOf` at the recursors' classes): recursor `c`'s class is
the generator's class `genClsOf rd c` — a member at the block's datum `DB`, the level
assignment `ψ` and the prefix's first `nP` values, an outside class at its record (`Dc`, `mc`,
`cvc`); the classes' guard is trivial (the family's `Good` guards them). -/
@[expose] noncomputable def genClsS (M : Name → List Nat → V) (ψ : Name → Nat) (g : ClassGen)
    (rd : ClassRead) (DB : LfpDatumS V) (Dc : Nat → LfpDatumS V) (mc : Nat → Nat)
    (cvc : Nat → ConstantVal) : TgtClsS V :=
  tgtClsOf M ψ DB g.nP (fun c => ((g.cls.getD (genClsOf rd c) default).member).getD 0)
    (fun c => g.cls.getD (genClsOf rd c) default) Dc mc cvc (fun _ _ => True)

end ConLeche.Model
