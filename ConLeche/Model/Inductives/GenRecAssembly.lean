module

public import ConLeche.Model.Inductives.GenRecLaw
public import ConLeche.Model.Inductives.TargetClassS
public import ConLeche.Semantics.EvalClose
public import ConLeche.Verify.Inductives.GenRecRun
public import ConLeche.Verify.Inductives.ClassGenMinorSyn

public section

/-!
# The generated recursor family of a run, on values (task NOTERM, wave B, L5 Gen bulk)

The generated stage's family as ONE `GenFam` (`GenFam.lean`), read off the generator `g`
(`GenRecRun.g`) and the class data `C` (`tgtClsOf`, `TargetClassS.lean`) at the
constructors' model `Mc` — the value-level home of the old equation components
(`genIhdAV`, `genIhsAV`, `genRbAV`, `genCallT`) and of `GenRecCtx`:

* `genClsOf`, `genCtorAt`, `genMinorSlot`, `genRecIdx`, `genMotPos` — the generator's
  positions (model-free, unchanged);
* `genIhd` — the `ih` data of recursor `c`'s `j`-th rule at a prefix spine `xs` and fields
  `fs`: per recursive field, the callee recursor, the `ih` telescope opened at the rule frame
  (`openTele` of `ClassGen.ihParts`' binders), the index arguments and the applied field read at
  the frame's values (`setFs`);
* `genFamOf` — the family: recursor `c`'s telescope is its STORED type's value telescope, its
  motive the prefix's motive slot applied, its minor the prefix's minor slot, its `ih` data
  `genIhd`;
* `genCls` — the class data of a run: `tgtClsOf` at the recursor's classes.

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

open ConLeche (openPisAtFvars targetPiDomsWith)

/-- The generator's declared fields of a constructor, opened at the rule prefix. -/
@[expose] def genFvs (g : ClassGen) (x : ClassCtor) : List Expr :=
  ((openPisAtFvars x.nF x.tyD g.pre.length).map (·.1)).getD []

/-- The generator's walked field `i` of a constructor, at the declared fields. -/
@[expose] def genW (g : ClassGen) (x : ClassCtor) (i : Nat) : Expr :=
  ((targetPiDomsWith (genFvs g x) x.tyN).getD []).getD i default

structure GenRecField where
  target : Nat
  depth : Nat
  binders : List Expr
  indices : List Expr
  major : Expr

@[expose] def genRecField (g : ClassGen) (x : ClassCtor) (r : Nat × Nat × Nat) : GenRecField :=
  let d := g.pre.length + x.nF
  let bi := (g.ihParts r.2.1 r.2.2 (genW g x r.1) d).getD ([], [])
  { target := r.2.1
    depth := d
    binders := bi.1.map g.binder
    indices := bi.2
    major := Expr.mkAppN ((genFvs g x).getD r.1 default) bi.1 }

@[expose] noncomputable def GenRecField.read (f : GenRecField) (M : Name → List Nat → V)
    (ψ : Name → Nat) (rd : ClassRead) (σ : Nat → V) : GenIh V where
  t := genRecIdx rd f.target
  n := f.binders.length
  tele := openTele M ψ ρ₀ σ f.depth f.binders
  is := fun as => f.indices.map (eval M ψ (setFs σ f.depth as) ρ₀)
  x := fun as => eval M ψ (setFs σ f.depth as) ρ₀ f.major

/-- **The `ih` data of recursor `c`'s `j`-th generated rule** (`genIhdAV` on values), at the
prefix spine `xs` and the fields `fs`: per recursive field `(i, t, tele)` of the constructor
(`ClassCtor.recs`), the callee recursor `genRecIdx rd t`, the `ih` binders (`ClassGen.ihParts`
of the field's walked type, opened at the rule frame `rP + nF`) as a value telescope at the
frame's values, and the index arguments and the applied field read there.  The pieces are those
`classGenRule` builds the rule's `ih` λ from. -/
@[expose] noncomputable def genIhd (M : Name → List Nat → V) (ψ : Name → Nat) (g : ClassGen)
    (rd : ClassRead) (xs : List V) (c j : Nat) (fs : List V) : List (GenIh V) :=
  let x := genCtorAt g rd c j
  x.recs.map fun r => (genRecField g x r).read M ψ rd (setFs σ₀ 0 (xs ++ fs))

section Fields

variable {M : Name → List Nat → V} {φ : Name → Nat} {g : ClassGen} {rd : ClassRead}
  {xs fs : List V} {c j l : Nat} {r : Nat × Nat × Nat} {q : GenIh V}

theorem genIhd_mem (hq : q ∈ genIhd M φ g rd xs c j fs) :
    ∃ (l : Nat) (r : Nat × Nat × Nat), (genCtorAt g rd c j).recs[l]? = some r ∧
      (genIhd M φ g rd xs c j fs)[l]? = some q ∧ q.t = genRecIdx rd r.2.1 := by
  have ⟨l, hl⟩ := List.mem_iff_getElem?.mp hq
  have h := hl
  rw [genIhd, List.getElem?_map] at h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨l, r, hr, hl, rfl⟩

theorem genIhd_open (hr : (genCtorAt g rd c j).recs[l]? = some r)
    (hq : (genIhd M φ g rd xs c j fs)[l]? = some q) {bs : List Expr} {leaf : Expr}
    (hop : openPisAtFvars r.2.2 (genW g (genCtorAt g rd c j) r.1)
      (g.pre.length + (genCtorAt g rd c j).nF) = some (bs, leaf)) :
    (∀ as, FitsS q.tele as → FitsS (openTele M φ ρ₀ (setFs σ₀ 0 (xs ++ fs))
      (g.pre.length + (genCtorAt g rd c j).nF) (bs.map Expr.fvarTypeD)) as) ∧
    ∀ as, q.is as = (leaf.getAppArgs.drop (g.cls.getD r.2.1 default).nPc).map
      (eval M φ (setFs (setFs σ₀ 0 (xs ++ fs)) (g.pre.length + (genCtorAt g rd c j).nF) as) ρ₀) := by
  rw [genIhd, List.getElem?_map, hr, Option.map_some, Option.some.injEq] at hq
  subst q
  dsimp only [genRecField, ClassGen.ihParts]
  rw [hop]
  dsimp only [Option.bind_some, Option.pure_def, Option.getD_some, GenRecField.read]
  exact ⟨fun _ h => h, fun _ => rfl⟩

end Fields

/-- **`genIhd` at one recursive field**, its pieces named. -/
theorem genIhdS_getElem {M : Name → List Nat → V} {φ : Name → Nat} {g : ClassGen}
    {rd : ClassRead} {xs : List V} {c j : Nat} {fs : List V} {l : Nat} {q : Nat × Nat × Nat}
    {x : ClassCtor} (hxe : genCtorAt g rd c j = x)
    {fvs ws bs idx : List Expr} {res : Expr}
    (hq : x.recs[l]? = some q)
    (hop : ConLeche.openPisAtFvars x.nF x.tyD g.pre.length = some (fvs, res))
    (hws : ConLeche.targetPiDomsWith fvs x.tyN = some ws)
    (hparts : g.ihParts q.2.1 q.2.2 (ws.getD q.1 default) (g.pre.length + x.nF) = some (bs, idx)) :
    (genIhd M φ g rd xs c j fs)[l]? = some
      { t := genRecIdx rd q.2.1, n := (bs.map g.binder).length
        tele := openTele M φ ρ₀ (setFs σ₀ 0 (xs ++ fs)) (g.pre.length + x.nF) (bs.map g.binder)
        is := fun as => idx.map (eval M φ (setFs (setFs σ₀ 0 (xs ++ fs))
          (g.pre.length + x.nF) as) ρ₀)
        x := fun as => eval M φ (setFs (setFs σ₀ 0 (xs ++ fs)) (g.pre.length + x.nF) as) ρ₀
          (Expr.mkAppN (fvs.getD q.1 default) bs) } := by
  subst hxe
  rw [genIhd, List.getElem?_map, hq, Option.map_some]
  dsimp only [genRecField, genW, genFvs]
  rw [hop, Option.map_some, Option.getD_some, hws, Option.getD_some, hparts]
  rfl

/-! ## 3. The family -/

/-- Recursor `c`'s index count: its class's. -/
@[expose] def genNIdx (g : ClassGen) (rd : ClassRead) (c : Nat) : Nat :=
  (g.cls.getD (genClsOf rd c) default).nIdx

/-- Recursor `c`'s major position: the prefix and the indices. -/
@[expose] def genNT (g : ClassGen) (rd : ClassRead) (c : Nat) : Nat :=
  g.pre.length + genNIdx g rd c

/-- **The generated family of a run** (`GenFam`), at the level assignment `ψ`: the classes
`C` (clauses of `Mc`), the motive universe the generator's elimination level, the prefix the
generator's, recursor `c`'s telescope its stored type `tys c`'s value telescope, its motive the
prefix's motive slot of its class applied to the indices and the major, its minors the
prefix's minor slots, its `ih` data `genIhd`. -/
@[expose] noncomputable def genFamOf (Mc : Name → List Nat → V) (g : ClassGen) (rd : ClassRead)
    (K : Nat) (tys : Nat → Expr) (ψ : Name → Nat) (C : TgtCls V) (hC : C.Ok Mc K) :
    GenFam V Mc K (genNT g rd) where
  C := C
  ok := hC
  ℓ := Level.eval ψ g.elim
  rP := g.pre.length
  hrP := fun _ _ => Nat.le_add_right _ _
  T := fun c => evalTele Mc ψ σ₀ (genNT g rd c + 1) ρ₀ (tys c)
  mot := fun xs c is x => appList (xs.getD (genMotPos g (genClsOf rd c)) empty) (is ++ [x])
  mn := fun xs c j => xs.getD (g.nP + genMinorSlot g rd c j) empty
  ihd := genIhd Mc ψ g rd

/-! ## 4. The class data of a run -/

/-- **The class data of a run** (`tgtClsOf` at the recursors' classes): recursor `c`'s class is
the generator's class `genClsOf rd c` — a member at the block's datum `DB`, the level
assignment `ψ` and the prefix's first `nP` values, an outside class at its record (`Dc`, `mc`,
`cvc`); the classes' guard is trivial (the family's `Good` guards them). -/
@[expose] noncomputable def genCls (M : Name → List Nat → V) (ψ : Name → Nat) (g : ClassGen)
    (rd : ClassRead) (DB : LfpDatum V) (Dc : Nat → LfpDatum V) (mc : Nat → Nat)
    (cvc : Nat → ConstantVal) : TgtCls V :=
  tgtClsOf M ψ DB g.nP (fun c => ((g.cls.getD (genClsOf rd c) default).member).getD 0)
    (fun c => g.cls.getD (genClsOf rd c) default) Dc mc cvc (fun _ _ => True)

end ConLeche.Model
