module

public import ConLeche.Cached.ParsedC
public import ConLeche.Verify.Cached.OpsC
public import ConLeche.Verify.EnvBound

public section

/-!
# The cached representation's guard walks (task #163)

The cached syntactic walks, each related to its `Expr`-side spec:

* the fabrication leaf guard (`fvarLeaves`/`leafMem`/`leavesSubC`/
  `leafGuard`, `leafGuard_spec`);
* the level-parameter definedness walk (`Expr.allLevelParamsDefined`,
  `allLevelParamsDefinedC_spec`);
* the constant-resolution walk (`constsResolveFC`,
  `constsResolveFC_spec`);
* the environment-index guards (`*_spec'`).

The cached `fvarLeaves` walk carries a **`seen` set**, so the leaf
*list* it returns is deduplicated and is **not** `Expr.fvarLeaves` —
only its *set of elements* is.  Since the only consumer (`leafMem`) is
a membership test, a membership characterization is exactly what is
needed.

Marking a node *before* descending into it is what makes the `seen`
invariant ("a marked node's leaves are already in the accumulator")
momentarily false for the node being processed and for its ancestors.
The proof closes that gap the way a DFS on an acyclic graph does: the
invariant is relaxed by a *gray* predicate `G` ("…*or* the marked node
is gray"), the call at `e` requires every gray term to be strictly
bigger than `e` — which is what rules a hit at `e` itself out — and
the call's post-condition pops `e` off `G` again, because by then
`e`'s leaves *are* in the accumulator.  Acyclicity is free here:
`Expr` is an inductive *tree*, so the size side-condition is
discharged by each constructor's own `sizeF` recurrence.
-/

namespace ConLeche.Expr

/-! ## Level-parameter definedness

`allLevelParamsDefinedC` is the pointer-keyed walk of
`ConLeche/Cached/ExprOpsC.lean` with the `hasLP` cutoff.  The walk
carries its own proof against the plain descent
`allLevelParamsDefinedP`, so all that is proved here is that plain
descent (and the cutoff arm, by `hasLP_eq _` plus
`Expr.allLevelParamsDefined_of_not_hasLevelParam`); there is no memo
invariant, because each entry carries its own proof. -/

/-- The walk's cutoff, read as the specification: a node without a
level parameter has all of them defined. -/
private theorem lpdP_cut_spec {ps : List Name} {e : Expr} (h : ¬ e.hasLP = true) :
    true = Expr.allLevelParamsDefined ps e :=
  (Expr.allLevelParamsDefined_of_not_hasLevelParam (params := ps)
    (by rw [← Expr.hasLP_eq _]; simpa using h)).symm

/-- **The plain descent is `Expr.allLevelParamsDefined`.** -/
theorem allLevelParamsDefinedP_spec {ps : List Name} : ∀ {e : Expr},
    Expr.allLevelParamsDefinedP ps e = Expr.allLevelParamsDefined ps e := by
  intro e
  induction e <;> rw [allLevelParamsDefinedP.eq_def] <;>
    refine iteInduction (motive := (· = _)) (fun _ => ?_) lpdP_cut_spec <;>
    simp only [allLevelParamsDefined, *]

/-- **`Expr.allLevelParamsDefined` is `Expr.allLevelParamsDefined` of
the erasure.** -/
theorem allLevelParamsDefinedC_spec {ps : List Name} {e : Expr} :
    Expr.allLevelParamsDefinedC ps e = (Expr.allLevelParamsDefined ps e) := by
  rw [Expr.allLevelParamsDefinedC.eq_def]
  split
  · rw [Expr.resBool_eq]; exact allLevelParamsDefinedP_spec
  · next h => exact lpdP_cut_spec h

/-! ## The fabrication leaf guard -/

/-- The clone's `fvarB == 0` shortcut on the leaf walks: a node whose
cached fvar range is zero has no `fvar` node outside annotations at
all, hence no reachable leaf (the counterpart of
`fvarLeaves_eq_nil_of_not_hasFvar` at the *range* cutoff). -/
private theorem fvarLeaves_nil_of_fvarsBelow_zero : ∀ (e : Expr),
    Expr.fvarsBelow 0 e → e.fvarLeaves = [] := by
  intro e
  induction e <;> intro hb <;> simp_all [fvarsBelow, fvarLeaves]

/-- Erasure of a cached leaf list (componentwise the identity). -/
@[expose] def leavesEr (xs : List (Nat × Expr)) : List (Nat × Expr) :=
  xs.map fun l => (l.1, l.2)

@[simp] theorem leavesEr_nil : leavesEr [] = [] := rfl

@[simp] theorem leavesEr_cons (idx : Nat) (ty : Expr)
    (xs : List (Nat × Expr)) :
    leavesEr ((idx, ty) :: xs) = (idx, (ty : Expr)) :: leavesEr xs := rfl

/-! ### The `seen`-set walk

`fvarLeavesGoC` marks a node **before** descending into it, so the
obvious invariant ("a marked node's leaves are already in the
accumulator") is false for the node currently being processed and for
its ancestors.  The invariant is therefore relaxed by a *gray*
predicate `G` on erasures, and the call at `e` requires every gray
erasure to be strictly bigger than `e` — which is what rules a
hit at `e` itself out.  Descending pushes `e` into `G`; the
call's post-condition pops it again, because by then `e`'s leaves *are*
in the accumulator.  `Expr` is an inductive tree, so the size
condition is discharged by the constructor's own `sizeF`
recurrence. -/

/-- The leaf walk's `seen`-set invariant at a gray predicate `G`. -/
@[expose] def SeenInv (G : Expr → Prop) (acc : List (Nat × Expr))
    (seen : Std.HashMap Expr Unit) : Prop :=
  ∀ (k : Expr) (u : Unit), seen[k]? = some u →
    (∀ l ∈ (Expr.fvarLeaves k), l ∈ leavesEr acc) ∨ G k

theorem SeenInv.empty {G : Expr → Prop}
    {acc : List (Nat × Expr)} : SeenInv G acc {} := by
  intro k u h
  simp at h

/-- Weakening: a bigger accumulator and a bigger gray predicate keep
the invariant. -/
theorem SeenInv.mono {G G' : Expr → Prop} {acc acc' : List (Nat × Expr)}
    {seen : Std.HashMap Expr Unit} (h : SeenInv G acc seen)
    (hacc : ∀ l, l ∈ leavesEr acc → l ∈ leavesEr acc')
    (hG : ∀ y, G y → G' y) : SeenInv G' acc' seen := by
  intro k u hk
  rcases h k u hk with hsub | hgray
  · exact Or.inl fun l hl => hacc l (hsub l hl)
  · exact Or.inr (hG _ hgray)

/-- Marking the node about to be descended into: it joins the gray
predicate. -/
theorem SeenInv.insertGray {G : Expr → Prop}
    {acc : List (Nat × Expr)} {seen : Std.HashMap Expr Unit}
    (h : SeenInv G acc seen) (e : Expr) :
    SeenInv (fun y => G y ∨ y = e) acc (seen.insert e ()) := by
  intro k u hk
  rw [Std.HashMap.getElem?_insert] at hk
  split at hk
  · rename_i hbeq
    exact Or.inr (Or.inr (beq_sound hbeq).symm)
  · rcases h k u hk with hsub | hgray
    · exact Or.inl hsub
    · exact Or.inr (Or.inl hgray)

/-- …and, once the descent is finished and the node's leaves are in the
accumulator, it leaves it again. -/
theorem SeenInv.dropGray {G : Expr → Prop}
    {acc : List (Nat × Expr)} {seen : Std.HashMap Expr Unit}
    {e : Expr} (h : SeenInv (fun y => G y ∨ y = e) acc seen)
    (he : ∀ l ∈ (Expr.fvarLeaves e), l ∈ leavesEr acc) :
    SeenInv G acc seen := by
  intro k u hk
  rcases h k u hk with hsub | hgray
  · exact Or.inl hsub
  · rcases hgray with hg | heq
    · exact Or.inr hg
    · exact Or.inl (by rw [heq]; exact he)

private theorem finishLeaves {G : Expr → Prop} {acc : List (Nat × Expr)} {e : Expr}
    {out : List (Nat × Expr) × Std.HashMap Expr Unit}
    (h : (∀ l, l ∈ leavesEr out.1 ↔ l ∈ leavesEr acc ∨ l ∈ e.fvarLeaves) ∧
      SeenInv (fun y => G y ∨ y = e) out.1 out.2) :
    (∀ l, l ∈ leavesEr out.1 ↔ l ∈ leavesEr acc ∨ l ∈ e.fvarLeaves) ∧
      SeenInv G out.1 out.2 :=
  ⟨h.1, h.2.dropGray fun l hl => (h.1 l).mpr (.inr hl)⟩

/-- **The leaf walk accumulates exactly the erasure's leaves** (as a
*set*: the `seen` dedup makes the list itself smaller than
`Expr.fvarLeaves`), keeps every annotation field-correct, and restores
the `seen` invariant at the caller's gray predicate. -/
theorem fvarLeavesGoC_spec : ∀ {e : Expr},
    ∀ {G : Expr → Prop} {acc : List (Nat × Expr)}
      {seen : Std.HashMap Expr Unit},
      SeenInv G acc seen →
      (∀ y, G y → e.sizeF < y.sizeF) →
      (∀ l, l ∈ leavesEr (Expr.fvarLeavesGoC acc seen e).1 ↔
          l ∈ leavesEr acc ∨ l ∈ (Expr.fvarLeaves e)) ∧
        SeenInv G (Expr.fvarLeavesGoC acc seen e).1 (Expr.fvarLeavesGoC acc seen e).2 := by
  intro e
  induction hn : e.sizeF using Nat.strongRecOn generalizing e with
  | _ n ih =>
  intro G acc seen hseen hG
  rw [← hn] at hG
  rw [fvarLeavesGoC.eq_def]
  split
  · rename_i hcut
    have hnil := fvarLeaves_nil_of_fvarsBelow_zero e (fvarB_le (Nat.le_of_eq (by simpa using hcut)))
    exact ⟨by simp [hnil], hseen⟩
  split
  · rename_i u hit
    rcases hseen e u hit with hsub | hgray
    · exact ⟨fun l => ⟨Or.inl, fun h => h.elim id (hsub l)⟩, hseen⟩
    · exact absurd (hG e hgray) (Nat.lt_irrefl _)
  refine finishLeaves ?_
  have start := hseen.insertGray e
  have child (x : Expr) (hx : x.sizeF < e.sizeF) :=
    fun {a s} (hs : SeenInv (fun y => G y ∨ y = e) a s) =>
      ih x.sizeF (hn ▸ hx) rfl hs (by
        intro y hy
        rcases hy with hy | rfl
        · exact Nat.lt_trans hx (hG y hy)
        · exact hx)
  cases e with
  | bvar | sort | const | lit => exact ⟨by simp [fvarLeaves], start⟩
  | fvar i ty =>
    have ⟨mem, inv⟩ := child ty (by simp [sizeF])
      (start.mono (acc' := (i, ty) :: acc) (fun l h => List.mem_cons_of_mem _ h) (fun _ h => h))
    refine ⟨?_, inv⟩
    intro l
    rw [mem, fvarLeaves, leavesEr_cons, List.mem_cons, List.mem_cons, or_assoc, or_left_comm]
  | proj _ _ x =>
    rw [fvarLeaves]
    exact child x (by simp [sizeF]) start
  | app x y | lam x y | forallE x y =>
    have ⟨mx, sx⟩ := child x (by simp only [sizeF]; omega) start
    have ⟨my, sy⟩ := child y (by simp only [sizeF]; omega) sx
    refine ⟨?_, sy⟩
    intro l
    rw [my, mx, fvarLeaves, List.mem_append, or_assoc]
  | letE x y z =>
    have ⟨mx, sx⟩ := child x (by simp only [sizeF]; omega) start
    have ⟨my, sy⟩ := child y (by simp only [sizeF]; omega) sx
    have ⟨mz, sz⟩ := child z (by simp only [sizeF]; omega) sy
    refine ⟨?_, sz⟩
    intro l
    simp only [mz, my, mx, fvarLeaves, List.mem_append, or_assoc]

/-! ### The base leaf list

`leafMem` compares annotations with `Expr`'s `==`, so on a
field-correct base list it decides `Expr`-level membership.  What the
subset walk needs of the base is exactly this pair of facts. -/

/-- A cached base leaf list is a faithful stand-in for an `Expr`-side
one: field-correct annotations, and the same *set* of erased leaves. -/
@[expose] def LeafBase (bl : List (Nat × Expr))
    (B' : List (Nat × Expr)) : Prop :=
  ∀ l, l ∈ leavesEr bl ↔ l ∈ B'

/-- `leafMem` decides membership in the erased list. -/
theorem leafMem_iff : ∀ {bl : List (Nat × Expr)},
    ∀ {idx : Nat} {ty : Expr},
      (Expr.leafMem bl idx ty = true ↔ (idx, (ty : Expr)) ∈ leavesEr bl) := by
  intro bl
  induction bl with
  | nil => intro idx ty; simp [Expr.leafMem]
  | cons p rest ih =>
    obtain ⟨i, t⟩ := p
    intro idx ty
    rw [show Expr.leafMem ((i, t) :: rest) idx ty
        = ((i == idx && (t == ty)) || Expr.leafMem rest idx ty)
      from rfl]
    rw [leavesEr_cons, List.mem_cons, Bool.or_eq_true, ih,
      Bool.and_eq_true, beq_iff_eq,
      beq_iff (a := t)]
    simp only [Prod.mk.injEq]
    grind

/-- …hence agrees with the `Expr`-side `contains` on a `LeafBase`. -/
theorem leafMem_spec {bl : List (Nat × Expr)}
    {B' : List (Nat × Expr)} (h : LeafBase bl B')
    {idx : Nat} {ty : Expr} :
    Expr.leafMem bl idx ty = B'.contains (idx, (ty : Expr)) := by
  rw [Bool.eq_iff_iff, List.contains_eq_mem, decide_eq_true_iff,
    leafMem_iff, h]

/-- The base list built by the leaf walk *is* a `LeafBase` for the
erasure's leaves. -/
theorem fvarLeavesC_leafBase {base : Expr} :
    LeafBase (Expr.fvarLeavesC base) (Expr.fvarLeaves base) := by
  obtain ⟨h2, -⟩ := fvarLeavesGoC_spec (e := base)
    (G := fun _ => False) (acc := []) (seen := {})
    SeenInv.empty (by intro y hy; exact hy.elim)
  intro l
  simp only [Expr.fvarLeavesC, h2]
  simp

/-! ### The subset walk -/

/-- The walk's cutoff, read as the specification: a node whose cached
fvar range is zero has no leaf to check. -/
private theorem leavesSubP_cut_spec {B' : List (Nat × Expr)} {e : Expr}
    (h : (e.fvarB == 0) = true) :
    true = ((Expr.fvarLeaves e).all fun l => B'.contains l) := by
  rw [fvarLeaves_nil_of_fvarsBelow_zero _
    (fvarB_le (Nat.le_of_eq (by simpa using h)))]
  rfl

/-- **The plain descent decides the `Expr`-level leaf-subset
boolean.** -/
theorem leavesSubP_spec {bl : List (Nat × Expr)} {B' : List (Nat × Expr)}
    (hbl : LeafBase bl B') : ∀ {e : Expr},
    Expr.leavesSubP bl e = ((Expr.fvarLeaves e).all fun l => B'.contains l) := by
  intro e
  induction e <;> rw [leavesSubP.eq_def] <;>
    refine iteInduction (motive := (· = _)) leavesSubP_cut_spec (fun _ => ?_) <;>
    simp only [fvarLeaves, List.all_nil, List.all_cons, List.all_append, leafMem_spec hbl, *]

/-- **The cached leaf-subset test decides the `Expr`-level
leaf-subset boolean.** -/
private theorem leavesSubC_spec {bl : List (Nat × Expr)} {B' : List (Nat × Expr)}
    (hbl : LeafBase bl B') {e : Expr} :
    Expr.leavesSubC bl e = ((Expr.fvarLeaves e).all fun l => B'.contains l) := by
  rw [Expr.leavesSubC.eq_def]
  split
  · next h => exact leavesSubP_cut_spec h
  · rw [Expr.resBool_eq]; exact leavesSubP_spec hbl

/-- **The fabrication leaf guard agrees with the `Expr`-level
leaf-subset boolean** (the right-hand side of `leafGuard_spec'`). -/
theorem leafGuard_spec {fab base : Expr} :
    Expr.leafGuard fab base
      = ((Expr.fvarLeaves fab).all
          fun l => (Expr.fvarLeaves base).contains l) := by
  unfold Expr.leafGuard
  cases hhf : fab.hasFvar with
  | false =>
    have : (Expr.fvarLeaves fab) = [] :=
      fvarLeaves_nil_of_fvarsBelow_zero _
        (Expr.fvarsBelow_iff.mpr
          (Nat.le_of_eq (Expr.hasFvar_eq_false_iff.mp hhf)))
    simp [this]
  | true =>
    simp only [Bool.not_true, Bool.false_or]
    exact leavesSubC_spec fvarLeavesC_leafBase

end ConLeche.Expr

namespace ConLeche.Cached

open ConLeche

/-! ## Guard agreement

The environment-index guards of `ConLeche/Cached/StateC.lean` are pure
functions of the node, so each agrees with its `Expr`-side original.
Each comes in two forms: the plain equation, and (primed) the same
equation transported along the value equation the simulation
carries. -/

open Expr in
/-- The `Nat`-literal readout agrees with the spec's `rawNatLit?` on
the erasure — a top-level match, so no invariant is needed. -/
theorem rawNatLitC?_spec (e : Expr) :
    rawNatLitC? e = rawNatLit? e := by
  cases e with
  | lit l => cases l <;> rfl
  | const c us =>
    cases us with
    | nil =>
      show (if c == natZeroName then some 0 else none)
        = (if c = natZeroName then some 0 else none)
      by_cases hc : c = natZeroName <;> simp [hc]
    | cons u us => rfl
  | _ => rfl

/-- The eta constructor-shape gate agrees with the spec's `etaCtorShape`
(`Expr = Expr`; only the environment lookup differs). -/
theorem etaCtorShapeC_spec' {env : Env} {e : Expr} {ex : Expr}
    (h : e = ex) :
    etaCtorShapeC (mkFEnv env) e = etaCtorShape env ex := by
  subst h
  unfold etaCtorShapeC etaCtorShape
  rw [Expr.getAppArgsC_spec]
  generalize Expr.getAppFn e = f
  cases f <;> simp only [mkFEnv_find?] <;> first
    | rfl
    | (generalize env.find? _ = ci
       rcases ci with _ | ci <;> try rfl
       cases ci <;> rfl)

open Expr in
/-- The reducibility-hint readout agrees with the spec's `headHint` on
the erasure — it reads the *spine head*, so the node invariant is
needed. -/
theorem headHintC_spec {env : Env} {e : Expr} :
    headHintC (mkFEnv env) e = headHint env e := by
  show (match Expr.getAppFn e with
      | .const nm _ =>
        match (mkFEnv env).find? nm with
        | some (.defnInfo _ _ hint) => hint
        | _ => .opaque
      | _ => .opaque) = _
  rw [headHint]
  cases Expr.getAppFn e with
  | const nm us =>
    dsimp only
    rw [mkFEnv_find?]
    cases env.find? nm with
    | none => rfl
    | some ci => cases ci <;> rfl
  | _ => rfl

open Expr in
/-- The lazy-delta unfoldability decision agrees with the spec's
`unfoldableHead` on the erasure (again a spine-head read). -/
theorem unfoldableHeadC_spec {env : Env} {e : Expr} :
    unfoldableHeadC (mkFEnv env) e = unfoldableHead env e := by
  show (match Expr.getAppFn e with
      | .const nm us =>
        match (mkFEnv env).find? nm with
        | some (.defnInfo cv _ _) => us.length == cv.levelParams.length
        | _ => false
      | _ => false) = _
  rw [unfoldableHead]
  cases Expr.getAppFn e with
  | const nm us =>
    dsimp only
    rw [mkFEnv_find?]
    cases env.find? nm with
    | none => rfl
    | some ci => cases ci <;> rfl
  | _ => rfl

open Expr in
/-- The same-constant-head short-circuit agrees with the spec's
`sameConstHeads` on the erasures: both sides must be applications, and
then the two *function parts'* spine heads are compared. -/
theorem sameConstHeadsC_spec {a b : Expr} :
    sameConstHeadsC a b = sameConstHeads a b := by
  cases a with
  | app f₁ a₁ =>
    cases b with
    | app f₂ a₂ =>
      show (match Expr.getAppFn f₁, Expr.getAppFn f₂ with
          | .const n₁ _, .const n₂ _ => n₁ == n₂
          | _, _ => false) = _
      rw [show sameConstHeads ((Expr.app f₁ a₁))
              ((Expr.app f₂ a₂))
            = (match (Expr.getAppFn f₁), (Expr.getAppFn f₂) with
              | .const n₁ _, .const n₂ _ => n₁ == n₂
              | _, _ => false) from rfl]
    | _ => rfl
  | _ => cases b <;> rfl

open Expr in
/-- `Expr.wscopedBC_spec` transported along the value equation. -/
theorem wscopedB_spec' {d : Nat} {e : Expr} {ex : Expr}
    (h : e = ex) :
    Expr.wscopedBC d e = ex.wscopedB d := by
  rw [Expr.wscopedBC_spec, h]

open Expr in
/-- `Expr.leafGuard_spec` transported along the value equations. -/
theorem leafGuard_spec' {fab base : Expr} {fx bx : Expr}
    (h₁ : fab = fx) (h₂ : base = bx) :
    Expr.leafGuard fab base
      = (fx.fvarLeaves.all fun l => bx.fvarLeaves.contains l) := by
  rw [Expr.leafGuard_spec, h₁, h₂]

/-! ## Constant resolution

`constsResolveFC` (`ConLeche/Cached/StateC.lean`) is the cached
`Expr.constsResolveF`: the pointer-keyed walk of
`ConLeche/Cached/ExprOpsC.lean` with **no** cutoff (the environment
index is an ambient parameter of the call, so only the node matters).
The walk carries its own proof against the plain descent
`constsResolveFP`, so all that is proved here is that plain
descent. -/

/-- **The plain descent is `Expr.constsResolveF`.** -/
theorem constsResolveFP_spec {fe : FEnv} : ∀ {e : Expr},
    constsResolveFP fe e = Expr.constsResolveF fe e := by
  intro e
  induction e with
  | bvar i => rw [constsResolveFP, Expr.constsResolveF]
  | sort u => rw [constsResolveFP, Expr.constsResolveF]
  | lit l => cases l <;> rw [constsResolveFP, Expr.constsResolveF]
  | const n us => rw [constsResolveFP, Expr.constsResolveF]
  | fvar idx ty iht => rw [constsResolveFP, Expr.constsResolveF, iht]
  | app f a ihf iha => rw [constsResolveFP, Expr.constsResolveF, ihf, iha]
  | lam ty bd iht ihb => rw [constsResolveFP, Expr.constsResolveF, iht, ihb]
  | forallE ty bd iht ihb => rw [constsResolveFP, Expr.constsResolveF, iht, ihb]
  | letE ty val bd iht ihv ihb =>
    rw [constsResolveFP, Expr.constsResolveF, iht, ihv, ihb]
  | proj s i sub ihe => rw [constsResolveFP, Expr.constsResolveF, ihe]

open Expr in
/-- **`constsResolveFC` is `Expr.constsResolveF` of the erasure.** -/
theorem constsResolveFC_spec {fe : FEnv} {e : Expr} :
    constsResolveFC fe e = Expr.constsResolveF fe e := by
  rw [constsResolveFC.eq_def, Expr.resBool_eq]
  exact constsResolveFP_spec

/-! ### The zero-ness readout (task #272)

The `inferPisOutI` fold threads the zero-ness datum (every node of a
∀ telescope shares it, `zeronessOf (imax u v) = zeronessOf v`); the
three remaining readouts are one call each, and the mirror reads
`Level.zeronessOf` directly, so their agreement is `rfl`. -/

end ConLeche.Cached
