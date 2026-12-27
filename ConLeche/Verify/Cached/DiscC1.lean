module

public import ConLeche.Verify.Cached.GuardsC
public import ConLeche.Verify.Cached.SimCEff
public import ConLeche.Verify.Cached.Grind
import ConLeche.Verify.InstSpine

public section

/-!
# Cached body walks, part 1: list helpers and small twins (task #163)

Per-helper simulation walks: each cached twin
(`ConLeche/Cached/CoreC.lean`) simulates its `Expr` original at the
pure record `G` on well-scoped inputs (completeness at `Tot := True`, the simulation at
`Tot := False`), stated as a `Std.WP` triple whose
post names the cached value as the pure answer (`p = .ok v`) and proved by
`vcgen` and `grind` (`ConLeche/Verify/Cached/Grind.lean`).  The list
loops (`defEqListC_spec`, `iotaCertsFullCAux_spec`) recurse one
`sym … => vcgen … <;> finish` per list arm, the induction hypothesis a
term in `vcgen`'s list.

The module also declares the knot's hypothesis `SSimC` (its fields are the walks' form, so
`vcgen` takes them as they are) and, after it, the `grind` vocabulary the walks of
this module and `DiscC2.lean` add (the η projections `projsOf`, the
native `Nat` operations' answers, the peel steps' scope).
-/

set_option experimental.vcgen true

namespace ConLeche.Cached

open ConLeche.Expr Std.WP
open scoped Lean.Order

variable {cfg : CoreConfig} {eager : Bool}

/-- The two ways to head-normalise outside `whnf`'s loop, by the pure core's flag. -/
@[expose] def CoreAt.ofCheap : Bool → CoreAt
  | true => .cheap
  | false => .full

@[conleche_grind =] theorem CoreAt.ofCheap_isCheap (c : Bool) : (CoreAt.ofCheap c).isCheap = c := by
  cases c <;> rfl

@[conleche_grind =] theorem CoreAt.ofCheap_inLoops (c : Bool) : (CoreAt.ofCheap c).inLoops = false := by
  cases c <;> rfl

@[conleche_grind =] theorem CoreAt.full_inLoops : CoreAt.full.inLoops = false := rfl

/-- The cached simulation at the entry points `r₀`, against a record `G` of pure ones: each entry
point's run, from a state that is right and on a well-scoped input, answers as `G` does and fails
only where `Tot` does not hold, given that `Tot` makes `G` answer.  At `Tot := False` and
`G := pureFns cfg eager env` this is the simulation; at `Tot := True` the
completeness.  Declared here so the per-body walks can take it as their induction hypothesis; the
knot proves it of the least fixed point. -/
structure SSimC (Tot : Prop) (cfg : CoreConfig) (eager : Bool) (env : Env) (G : CoreFns)
    (r₀ : CoreFnsC) : Prop where
  whnfCore : ∀ {c : Bool} {s₀ : CState} {d : Nat} {i : Expr}, CSOK cfg eager env s₀ →
    Expr.WScoped d i → (Tot → Answers (G.whnfCore c d i)) →
    ⦃fun s => s = s₀⦄ r₀.whnfCore (.ofCheap c) d i
    ⦃fun v s' => CSOK cfg eager env s' ∧ G.whnfCore c d i = .ok v ∧ Expr.WScoped d v;
      FailsOnly Tot⦄
  whnf : ∀ {s₀ : CState} {d : Nat} {i : Expr}, CSOK cfg eager env s₀ →
    Expr.WScoped d i → (Tot → Answers (G.whnf d i)) →
    ⦃fun s => s = s₀⦄ r₀.whnf d i
    ⦃fun v s' => CSOK cfg eager env s' ∧ G.whnf d i = .ok v ∧ Expr.WScoped d v; FailsOnly Tot⦄
  infer : ∀ {s₀ : CState} {d : Nat} {i : Expr}, CSOK cfg eager env s₀ →
    Expr.WScoped d i → (Tot → Answers (G.infer d i)) →
    ⦃fun s => s = s₀⦄ r₀.infer false d i
    ⦃fun v s' => CSOK cfg eager env s' ∧ G.infer d i = .ok v ∧ Expr.WScoped d v; FailsOnly Tot⦄
  defeq : ∀ {s₀ : CState} {d : Nat} {a b : Expr}, CSOK cfg eager env s₀ →
    Expr.WScoped d a → Expr.WScoped d b → (Tot → Answers (G.defeq d a b)) →
    ⦃fun s => s = s₀⦄ r₀.defeq d a b
    ⦃fun v s' => CSOK cfg eager env s' ∧ G.defeq d a b = .ok v; FailsOnly Tot⦄
  /-- the eager slot (task #353): the eager tower's comparison, under its own memos -/
  defeqE : ∀ {s₀ : CState} {d : Nat} {a b : Expr}, CSOK cfg eager env s₀ →
    Expr.WScoped d a → Expr.WScoped d b → (Tot → Answers (G.defeqE d a b)) →
    ⦃fun s => s = s₀⦄ r₀.defeqE d a b
    ⦃fun v s' => CSOK cfg eager env s' ∧ G.defeqE d a b = .ok v; FailsOnly Tot⦄
  /-- the io slot (task #172 B4): the memoized knot's `inferIO` entry -/
  inferIO : ∀ {s₀ : CState} {d : Nat} {i : Expr}, CSOK cfg eager env s₀ →
    Expr.WScoped d i → (Tot → Answers (G.inferIO d i)) →
    ⦃fun s => s = s₀⦄ r₀.infer true d i
    ⦃fun v s' => CSOK cfg eager env s' ∧ G.inferIO d i = .ok v ∧ Expr.WScoped d v;
      FailsOnly Tot⦄

/-- The simulation proper: no completeness, the pure entry points of the run. -/
abbrev SSimCSound (cfg : CoreConfig) (eager : Bool) (env : Env) (r₀ : CoreFnsC) : Prop :=
  SSimC False cfg eager env (pureFns cfg eager env) r₀

/-- The two flags of `whnfCore` outside the loops, as the cached `CoreAt`s. -/
theorem SSimC.whnfCoreFull {Tot : Prop} {G : CoreFns} {env : Env} {r₀ : CoreFnsC}
    (ih : SSimC Tot cfg eager env G r₀) {s₀ : CState} {d : Nat} {i : Expr}
    (hs : CSOK cfg eager env s₀) (hw : Expr.WScoped d i)
    (hG : Tot → Answers (G.whnfCore false d i)) :
    ⦃fun s => s = s₀⦄ r₀.whnfCore .full d i
    ⦃fun r s' => CSOK cfg eager env s' ∧ G.whnfCore false d i = .ok r ∧ Expr.WScoped d r;
      FailsOnly Tot⦄ := ih.whnfCore (c := false) hs hw hG

theorem SSimC.whnfCoreCheap {Tot : Prop} {G : CoreFns} {env : Env} {r₀ : CoreFnsC}
    (ih : SSimC Tot cfg eager env G r₀) {s₀ : CState} {d : Nat} {i : Expr}
    (hs : CSOK cfg eager env s₀) (hw : Expr.WScoped d i)
    (hG : Tot → Answers (G.whnfCore true d i)) :
    ⦃fun s => s = s₀⦄ r₀.whnfCore .cheap d i
    ⦃fun r s' => CSOK cfg eager env s' ∧ G.whnfCore true d i = .ok r ∧ Expr.WScoped d r;
      FailsOnly Tot⦄ := ih.whnfCore (c := true) hs hw hG

/-- The `.proj T i b` nodes over the indices `l` (a named function, so
that its scope fact has a pattern: a `List.map` pattern loses its
lambda). -/
@[expose] def projsOf (T : Name) (b : Expr) (l : List Nat) : List Expr :=
  l.map fun i => Expr.proj T i b

@[conleche_grind =] theorem projsOf_nil (T : Name) (b : Expr) : projsOf T b [] = [] := rfl

@[conleche_grind =] theorem projsOf_cons (T : Name) (b : Expr) (i : Nat) (l : List Nat) :
    projsOf T b (i :: l) = Expr.proj T i b :: projsOf T b l := rfl

@[conleche_grind =] theorem etaProjs_eq (T : Name) (b : Expr) (n : Nat) :
    etaProjs T b n = projsOf T b (List.range n) := rfl

/-- The projections of a well-scoped term are well scoped. -/
theorem allWS_projsOf {d : Nat} {b : Expr} (T : Name) (l : List Nat) (h : Expr.WScoped d b) :
    AllWS d (projsOf T b l) := by
  intro x hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  rw [Expr.WScoped]; exact h
grind_pattern [conleche_grind] allWS_projsOf => Expr.WScoped d b, projsOf T b l

/-- The constructor-shape gate reads the same store on both sides. -/
@[conleche_grind =] theorem etaCtorShapeC_eq (env : Env) (e : Expr) :
    etaCtorShapeC (mkFEnv env) e = etaCtorShape env e :=
  etaCtorShapeC_spec' rfl

/-- A native `Nat` operation's answer is closed. -/
@[conleche_grind .] theorem optWS_natOpResult (d : Nat) (c : Name) (a b : Nat) :
    OptWS d (natOpResult c a b) := by
  cases h : natOpResult c a b with
  | none => trivial
  | some e =>
    rcases natOpResult_shape h with ⟨n, rfl⟩ | ⟨bn, rfl⟩ <;> simp [OptWS, Expr.WScoped]

/-- The domain of a well-scoped instantiated `∀` is well scoped. -/
theorem wscoped_piDom {d : Nat} {dom body : Expr} {acc : List Expr}
    (hw : Expr.WScoped d ((Expr.forallE dom body).instantiateList acc)) :
    Expr.WScoped d (dom.instantiateList acc) := by
  rw [Expr.instantiateList, Expr.WScoped] at hw
  exact hw.1
grind_pattern [conleche_grind] wscoped_piDom =>
  Expr.WScoped d ((Expr.forallE dom body).instantiateList acc), dom.instantiateList acc

/-- The peel step's scope under a `∀` (`wscoped_peel`'s twin). -/
theorem wscoped_piPeel {d : Nat} {dom body a : Expr} {acc : List Expr}
    (hw : Expr.WScoped d ((Expr.forallE dom body).instantiateList acc))
    (ha : Expr.WScoped d a) :
    Expr.WScoped d (body.instantiateList (a :: acc)) := by
  rw [Expr.instantiateList, Expr.WScoped] at hw
  rw [Expr.instantiateList_cons]
  exact Expr.WScoped.instantiate1_gen ha 0 hw.2
grind_pattern [conleche_grind] wscoped_piPeel =>
  Expr.WScoped d ((Expr.forallE dom body).instantiateList acc),
  body.instantiateList (a :: acc)

section Walks

variable {Tot : Prop} {G : CoreFns} {env : Env} {r₀ : CoreFnsC}

/-- The full-grade argument check simulates its pure original: the
same argument, so the same tower (task #353). -/
theorem defeqArgC_spec (ih : SSimC Tot cfg eager env G r₀) {s₀ : CState} {d : Nat} {a ta ty : Expr}
    (hs : CSOK cfg eager env s₀) (hwta : Expr.WScoped d ta) (hwty : Expr.WScoped d ty)
    (hG : Tot → Answers (defeqArg G d a ta ty)) :
    ⦃fun s => s = s₀⦄ defeqArgI r₀ d a ta ty
    ⦃fun v s' => CSOK cfg eager env s' ∧ defeqArg G d a ta ty = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, defeqArg] =>
    vcgen [defeqArgI.eq_def, ih.defeq hs, ih.defeqE hs] <;> finish

/-- The pairwise definitional-equality helper simulates its pure original on well-scoped
lists. -/
theorem defEqListC_spec (ih : SSimC Tot cfg eager env G r₀) {d : Nat} :
    ∀ {args brgs : List Expr} {s₀ : CState}, CSOK cfg eager env s₀ →
      AllWS d args → AllWS d brgs → (Tot → Answers (defEqList G env d args brgs)) →
      ⦃fun s => s = s₀⦄ defEqListI r₀ d args brgs
      ⦃fun v s' => CSOK cfg eager env s' ∧ defEqList G env d args brgs = .ok v;
        FailsOnly Tot⦄ := by
  intro args
  induction args with
  | nil =>
    intro brgs
    cases brgs <;> intro _ _ _ _ _ <;>
      sym only [conleche_grind, defEqList] => vcgen [defEqListI.eq_def] <;> finish
  | cons a as ihA =>
    intro brgs
    cases brgs with
    | nil =>
      intro _ _ _ _ _
      sym only [conleche_grind, defEqList] => vcgen [defEqListI.eq_def] <;> finish
    | cons b bs =>
      intro _ _ _ _ _
      sym only [conleche_grind, defEqList.eq_2] =>
        vcgen [defEqListI.eq_def, ih.defeq, ihA] <;> finish

/-- The pure certificate loop at a bulk-instantiated telescope, stepped
in the cached loop's shape. -/
theorem iotaCertsFull_instList_cons (r : CoreFns) (env : Env)
    (d : Nat) (ty : Expr) (acc : List Expr) (a : Expr) (rest : List Expr) :
    iotaCertsFull r env d (ty.instantiateList acc) (a :: rest) =
      match ty, acc with
      | .forallE dom body, acc =>
          r.infer d a >>= fun ta => r.defeq d ta (dom.instantiateList acc) >>= fun c =>
          if c then iotaCertsFull r env d (body.instantiateList (a :: acc)) rest
          else pure false
      | .bvar _, [] => pure false
      | .bvar k, acc@(_ :: _) =>
          iotaCertsFull r env d ((Expr.bvar k).instantiateList acc) (a :: rest)
      | _, _ => pure false := by
  cases ty with
  | forallE dom body =>
    rw [Expr.instantiateList, iotaCertsFull.eq_2]; dsimp only; rw [Expr.instantiateList_cons]
  | bvar k => cases acc with
    | nil => rw [Expr.instantiateList_nil]; rfl
    | cons => rfl
  | _ => rw [Expr.instantiateList]; cases acc <;> rfl

/-- The bulk-accumulating full-grade certificate loop (task #342 L10)
simulates its pure original. -/
theorem iotaCertsFullCAux_spec (ih : SSimC Tot cfg eager env G r₀) {d : Nat} :
    ∀ {args : List Expr} {ty : Expr} {acc : List Expr} {s₀ : CState},
      CSOK cfg eager env s₀ → Expr.WScoped d (ty.instantiateList acc) → AllWS d args →
      (Tot → Answers (iotaCertsFull G env d (ty.instantiateList acc) args)) →
      ⦃fun s => s = s₀⦄
        iotaCertsFullIAux r₀ d ty acc args
      ⦃fun v s' => CSOK cfg eager env s' ∧
          iotaCertsFull G env d (ty.instantiateList acc) args = .ok v; FailsOnly Tot⦄
  | [], _, _, _, _, _, _, _ => by
    sym only [conleche_grind, iotaCertsFull.eq_1] =>
      vcgen [iotaCertsFullIAux.eq_1] <;> finish
  | _ :: as, _, [], _, hs, _, _, _ => by
    sym only [conleche_grind, iotaCertsFull_instList_cons] =>
      vcgen [iotaCertsFullIAux.eq_def, instListM_spec (env := env), ih.infer, ih.defeq,
        iotaCertsFullCAux_spec ih (args := as)] <;> finish
  | a :: as, _, _ :: _, _, hs, _, _, _ => by
    sym only [conleche_grind, iotaCertsFull_instList_cons, Expr.instantiateList_nil] =>
      vcgen [iotaCertsFullIAux.eq_def, instListM_spec (env := env), ih.infer, ih.defeq,
        iotaCertsFullCAux_spec ih (args := as),
        iotaCertsFullCAux_spec ih (args := a :: as) (acc := [])] <;> finish
termination_by args _ acc => (args.length, acc.length)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; simp; done)
    | (apply Prod.Lex.right' <;> simp)

/-- `iotaCertsFullI` simulates its pure original. -/
theorem iotaCertsFullC_spec (ih : SSimC Tot cfg eager env G r₀) {d : Nat} {args : List Expr}
    {ty : Expr} {s₀ : CState} (hs : CSOK cfg eager env s₀) (hw : Expr.WScoped d ty)
    (hargs : AllWS d args) (hG : Tot → Answers (iotaCertsFull G env d ty args)) :
    ⦃fun s => s = s₀⦄ iotaCertsFullI r₀ d ty args
    ⦃fun v s' => CSOK cfg eager env s' ∧ iotaCertsFull G env d ty args = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, Expr.instantiateList_nil] =>
    vcgen [iotaCertsFullI.eq_def, iotaCertsFullCAux_spec ih] <;> finish

end Walks

section Walks2

variable {Tot : Prop} {G : CoreFns} {env : Env} {r₀ : CoreFnsC}

/-- `ensureSortI` simulates its pure original. -/
theorem ensureSortC_spec (ih : SSimC Tot cfg eager env G r₀) {d : Nat} {i : Expr} {s₀ : CState}
    (hs : CSOK cfg eager env s₀) (hw : Expr.WScoped d i)
    (hG : Tot → Answers (ensureSort G env d i)) :
    ⦃fun s => s = s₀⦄ ensureSortI r₀ d i
    ⦃fun v s' => CSOK cfg eager env s' ∧ ensureSort G env d i = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, ensureSort] =>
    vcgen [ensureSortI.eq_def, ih.whnf] <;> finish

/-- The refusal of a large literal is `natMajorToCtor`'s. -/
theorem refuseBigMajorM_spec {s₀ : CState} (hs : CSOK cfg eager env s₀) (i : Expr)
    (hG : Tot → Answers (natMajorToCtor cfg env i)) :
    ⦃fun s => s = s₀⦄ refuseBigMajorM (mkFEnv env) i
    ⦃fun _ s' => s' = s₀ ∧ natMajorToCtor cfg env i = .ok (litToCtorIfNat env i);
      FailsOnly Tot⦄ := by
  sym only [conleche_grind, natMajorToCtor, litToCtorIfNat, mkFEnv_natLit] =>
    vcgen [refuseBigMajorM, maxNatSizeM] <;> finish

/-- The cached twin computes the spec's `natMajorToCtor` (the refusing `litToCtorIfNat`). -/
theorem litToCtorIfNatC_spec {s₀ : CState} (hs : CSOK cfg eager env s₀) (i : Expr)
    (hG : Tot → Answers (natMajorToCtor cfg env i)) :
    ⦃fun s => s = s₀⦄ litToCtorIfNatI (mkFEnv env) i
    ⦃fun v s' => s' = s₀ ∧ natMajorToCtor cfg env i = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, natMajorToCtor, litToCtorIfNat, mkFEnv_natLit] =>
    vcgen [litToCtorIfNatI, refuseBigMajorM_spec hs] <;> finish

/-- The cached twin computes the spec's pure `unfoldDefinition`. -/
theorem unfoldDefinitionC_spec {s₀ : CState} (hs : PureTablesOK env s₀) (i : Expr) :
    ⦃fun s => s = s₀⦄ unfoldDefinitionI (mkFEnv env) i
    ⦃fun o s' => PureFill env s₀ s' ∧ o = unfoldDefinition env i; ⊥⦄ := by
  sym only [conleche_grind, unfoldDefinition, constValAt?, Option.isSome_some, PureFill.refl] =>
    vcgen [unfoldDefinitionI, mkAppNM, constValAtM_spec (env := env)] <;> finish

end Walks2

section Walks3

variable {Tot : Prop} {G : CoreFns} {env : Env} {r₀ : CoreFnsC}

/-- `defeqSpineI` simulates its pure original. -/
theorem defeqSpineC_spec (ih : SSimC Tot cfg eager env G r₀) {d : Nat} {a b : Expr} {s₀ : CState}
    (hs : CSOK cfg eager env s₀) (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b)
    (hG : Tot → Answers (defeqSpine G env d a b)) :
    ⦃fun s => s = s₀⦄ defeqSpineI r₀ d a b
    ⦃fun v s' => CSOK cfg eager env s' ∧ defeqSpine G env d a b = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, defeqSpine] =>
    vcgen [defeqSpineI.eq_def, isEquivListLM_spec (env := env), defEqListC_spec ih] <;> finish

end Walks3

section Walks4

variable {Tot : Prop} {G : CoreFns} {env : Env} {r₀ : CoreFnsC}

/-- `reduceNat`'s dispatch in the cached twin's nested shape, one
constructor per level (the definition's overlapping wildcard gives a
conditional equation whose premise `grind` cannot discharge from the
nested arms' hypotheses). -/
theorem reduceNat_nested (r : CoreFns) (env : Env) (d : Nat) (e : Expr) :
    reduceNat cfg r env d e =
      match e with
      | .app f₁ b =>
        match f₁ with
        | .const c us =>
          match us with
          | [] => reduceNat cfg r env d (.app (.const c []) b)
          | _ :: _ => pure none
        | .app f₂ a =>
          match f₂ with
          | .const c us =>
            match us with
            | [] => reduceNat cfg r env d (.app (.app (.const c []) a) b)
            | _ :: _ => pure none
          | _ => pure none
        | _ => pure none
      | _ => pure none := by
  cases e with
  | app f₁ b =>
    cases f₁ with
    | const c us => cases us <;> rfl
    | app f₂ a => cases f₂ with
      | const c us => cases us <;> rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

/-! ### The binary operation, found once

`reduceNatI` finds the operation by `NatBinOp.ofName?`; `reduceNat` tests the fourteen names
in turn and computes `natOpResult`.  The three facts below identify the two: an operation
found is one of the names, and its result is `natOpResult`'s; no operation found is none of
them. -/

theorem nameIsC_eq (c n : Name) : nameIsC c n = decide (c = n) := by
  unfold nameIsC
  by_cases h : c = n
  · subst h; simp
  · simp [h]

theorem NatBinOp.ofName?_eq (c : Name) :
    NatBinOp.ofName? c =
      if c = natAddName then some .add else if c = natSubName then some .sub
      else if c = natMulName then some .mul else if c = natPowName then some .pow
      else if c = natBeqName then some .beq else if c = natBleName then some .ble
      else if c = natDivName then some .div else if c = natModName then some .mod
      else if c = natGcdName then some .gcd else if c = natLandName then some .land
      else if c = natLorName then some .lor else if c = natXorName then some .xor
      else if c = natShiftLeftName then some .shiftLeft
      else if c = natShiftRightName then some .shiftRight else none := by
  simp only [NatBinOp.ofName?, nameIsC_eq, decide_eq_true_eq]

theorem NatBinOp.ofName?_some {c : Name} {op : NatBinOp} (h : NatBinOp.ofName? c = some op) :
    (c = natAddName ∨ c = natSubName ∨ c = natMulName ∨
        c = natPowName ∨ c = natBeqName ∨ c = natBleName ∨
        c = natDivName ∨ c = natModName ∨ c = natGcdName ∨
        c = natLandName ∨ c = natLorName ∨ c = natXorName ∨
        c = natShiftLeftName ∨ c = natShiftRightName) ∧
      ∀ a b, natOpResult c a b = some (op.result a b) := by
  rw [NatBinOp.ofName?_eq] at h
  by_cases h1 : c = natAddName
  · rw [ite_eq_left h1] at h; cases h; subst h1; exact ⟨by simp, fun _ _ => rfl⟩
  rw [ite_eq_right h1] at h
  by_cases h2 : c = natSubName
  · rw [ite_eq_left h2] at h; cases h; subst h2; exact ⟨by simp, fun _ _ => rfl⟩
  rw [ite_eq_right h2] at h
  by_cases h3 : c = natMulName
  · rw [ite_eq_left h3] at h; cases h; subst h3; exact ⟨by simp, fun _ _ => rfl⟩
  rw [ite_eq_right h3] at h
  by_cases h4 : c = natPowName
  · rw [ite_eq_left h4] at h; cases h; subst h4; exact ⟨by simp, fun _ _ => rfl⟩
  rw [ite_eq_right h4] at h
  by_cases h5 : c = natBeqName
  · rw [ite_eq_left h5] at h; cases h; subst h5; exact ⟨by simp, fun _ _ => rfl⟩
  rw [ite_eq_right h5] at h
  by_cases h6 : c = natBleName
  · rw [ite_eq_left h6] at h; cases h; subst h6; exact ⟨by simp, fun _ _ => rfl⟩
  rw [ite_eq_right h6] at h
  by_cases h7 : c = natDivName
  · rw [ite_eq_left h7] at h; cases h; subst h7; exact ⟨by simp, fun _ _ => rfl⟩
  rw [ite_eq_right h7] at h
  by_cases h8 : c = natModName
  · rw [ite_eq_left h8] at h; cases h; subst h8; exact ⟨by simp, fun _ _ => rfl⟩
  rw [ite_eq_right h8] at h
  by_cases h9 : c = natGcdName
  · rw [ite_eq_left h9] at h; cases h; subst h9; exact ⟨by simp, fun _ _ => rfl⟩
  rw [ite_eq_right h9] at h
  by_cases h10 : c = natLandName
  · rw [ite_eq_left h10] at h; cases h; subst h10; exact ⟨by simp, fun _ _ => rfl⟩
  rw [ite_eq_right h10] at h
  by_cases h11 : c = natLorName
  · rw [ite_eq_left h11] at h; cases h; subst h11; exact ⟨by simp, fun _ _ => rfl⟩
  rw [ite_eq_right h11] at h
  by_cases h12 : c = natXorName
  · rw [ite_eq_left h12] at h; cases h; subst h12; exact ⟨by simp, fun _ _ => rfl⟩
  rw [ite_eq_right h12] at h
  by_cases h13 : c = natShiftLeftName
  · rw [ite_eq_left h13] at h; cases h; subst h13; exact ⟨by simp, fun _ _ => rfl⟩
  rw [ite_eq_right h13] at h
  by_cases h14 : c = natShiftRightName
  · rw [ite_eq_left h14] at h; cases h; subst h14; exact ⟨by simp, fun _ _ => rfl⟩
  rw [ite_eq_right h14] at h
  cases h
grind_pattern [conleche_grind] NatBinOp.ofName?_some => NatBinOp.ofName? c, some op

/-- The operation found is the one whose constant the name is. -/
theorem NatBinOp.ofName?_name {c : Name} {op : NatBinOp} (h : NatBinOp.ofName? c = some op) :
    c = op.name := by
  rw [NatBinOp.ofName?_eq] at h
  by_cases h1 : c = natAddName
  · rw [ite_eq_left h1] at h; cases h; exact h1
  rw [ite_eq_right h1] at h
  by_cases h2 : c = natSubName
  · rw [ite_eq_left h2] at h; cases h; exact h2
  rw [ite_eq_right h2] at h
  by_cases h3 : c = natMulName
  · rw [ite_eq_left h3] at h; cases h; exact h3
  rw [ite_eq_right h3] at h
  by_cases h4 : c = natPowName
  · rw [ite_eq_left h4] at h; cases h; exact h4
  rw [ite_eq_right h4] at h
  by_cases h5 : c = natBeqName
  · rw [ite_eq_left h5] at h; cases h; exact h5
  rw [ite_eq_right h5] at h
  by_cases h6 : c = natBleName
  · rw [ite_eq_left h6] at h; cases h; exact h6
  rw [ite_eq_right h6] at h
  by_cases h7 : c = natDivName
  · rw [ite_eq_left h7] at h; cases h; exact h7
  rw [ite_eq_right h7] at h
  by_cases h8 : c = natModName
  · rw [ite_eq_left h8] at h; cases h; exact h8
  rw [ite_eq_right h8] at h
  by_cases h9 : c = natGcdName
  · rw [ite_eq_left h9] at h; cases h; exact h9
  rw [ite_eq_right h9] at h
  by_cases h10 : c = natLandName
  · rw [ite_eq_left h10] at h; cases h; exact h10
  rw [ite_eq_right h10] at h
  by_cases h11 : c = natLorName
  · rw [ite_eq_left h11] at h; cases h; exact h11
  rw [ite_eq_right h11] at h
  by_cases h12 : c = natXorName
  · rw [ite_eq_left h12] at h; cases h; exact h12
  rw [ite_eq_right h12] at h
  by_cases h13 : c = natShiftLeftName
  · rw [ite_eq_left h13] at h; cases h; exact h13
  rw [ite_eq_right h13] at h
  by_cases h14 : c = natShiftRightName
  · rw [ite_eq_left h14] at h; cases h; exact h14
  rw [ite_eq_right h14] at h
  cases h

/-- The refusal before computing, by the operation's name, is the fast form's over `NatBinOp`. -/
theorem natNameRefusal_op (lim : Nat) (op : NatBinOp) (a b : Nat) :
    natNameRefusal lim op.name a b = natOpRefusal lim op a b := by
  cases op <;> rfl

/-- The refusal after computing, by the operation's name, is the fast form's. -/
theorem natNameResultRefused_op (lim : Nat) (op : NatBinOp) (x : Expr) :
    natNameResultRefused lim op.name x = natResultRefused lim op x := by
  cases op <;> rfl

theorem NatBinOp.refusal_eq {c : Name} {op : NatBinOp} (h : NatBinOp.ofName? c = some op)
    (lim : Nat) (a b : Nat) : natNameRefusal lim c a b = natOpRefusal lim op a b := by
  rw [NatBinOp.ofName?_name h, natNameRefusal_op]

theorem NatBinOp.resultRefused_eq {c : Name} {op : NatBinOp} (h : NatBinOp.ofName? c = some op)
    (lim : Nat) (x : Expr) : natNameResultRefused lim c x = natResultRefused lim op x := by
  rw [NatBinOp.ofName?_name h, natNameResultRefused_op]
grind_pattern [conleche_grind] NatBinOp.refusal_eq => NatBinOp.ofName? c, some op, natNameRefusal lim c a b
grind_pattern [conleche_grind] NatBinOp.resultRefused_eq => NatBinOp.ofName? c, some op, natNameResultRefused lim c x

theorem NatBinOp.ofName?_none {c : Name} (h : NatBinOp.ofName? c = none) :
    ¬(c = natAddName ∨ c = natSubName ∨ c = natMulName ∨
        c = natPowName ∨ c = natBeqName ∨ c = natBleName ∨
        c = natDivName ∨ c = natModName ∨ c = natGcdName ∨
        c = natLandName ∨ c = natLorName ∨ c = natXorName ∨
        c = natShiftLeftName ∨ c = natShiftRightName) := by
  rw [NatBinOp.ofName?_eq] at h
  have h1 : ¬c = natAddName := fun e => by rw [ite_eq_left e] at h; cases h
  rw [ite_eq_right h1] at h
  have h2 : ¬c = natSubName := fun e => by rw [ite_eq_left e] at h; cases h
  rw [ite_eq_right h2] at h
  have h3 : ¬c = natMulName := fun e => by rw [ite_eq_left e] at h; cases h
  rw [ite_eq_right h3] at h
  have h4 : ¬c = natPowName := fun e => by rw [ite_eq_left e] at h; cases h
  rw [ite_eq_right h4] at h
  have h5 : ¬c = natBeqName := fun e => by rw [ite_eq_left e] at h; cases h
  rw [ite_eq_right h5] at h
  have h6 : ¬c = natBleName := fun e => by rw [ite_eq_left e] at h; cases h
  rw [ite_eq_right h6] at h
  have h7 : ¬c = natDivName := fun e => by rw [ite_eq_left e] at h; cases h
  rw [ite_eq_right h7] at h
  have h8 : ¬c = natModName := fun e => by rw [ite_eq_left e] at h; cases h
  rw [ite_eq_right h8] at h
  have h9 : ¬c = natGcdName := fun e => by rw [ite_eq_left e] at h; cases h
  rw [ite_eq_right h9] at h
  have h10 : ¬c = natLandName := fun e => by rw [ite_eq_left e] at h; cases h
  rw [ite_eq_right h10] at h
  have h11 : ¬c = natLorName := fun e => by rw [ite_eq_left e] at h; cases h
  rw [ite_eq_right h11] at h
  have h12 : ¬c = natXorName := fun e => by rw [ite_eq_left e] at h; cases h
  rw [ite_eq_right h12] at h
  have h13 : ¬c = natShiftLeftName := fun e => by rw [ite_eq_left e] at h; cases h
  rw [ite_eq_right h13] at h
  have h14 : ¬c = natShiftRightName := fun e => by rw [ite_eq_left e] at h; cases h
  rw [ite_eq_right h14] at h
  simp only [not_or]; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
grind_pattern [conleche_grind] NatBinOp.ofName?_none => NatBinOp.ofName? c

theorem hasSpecsAtM_plain {at' : CoreAt} (hat : at'.inLoops = false) : hasSpecsAtM at' = pure false := by
  unfold hasSpecsAtM; rw [hat]; rfl

/-- Outside the loops nothing runs specialised. -/
theorem hasSpecsAtM_ofCheap_spec (c : Bool) {s₀ : CState} :
    ⦃fun s => s = s₀⦄ hasSpecsAtM (.ofCheap c) ⦃fun b s' => s' = s₀ ∧ b = false; ⊥⦄ := by
  rw [hasSpecsAtM_plain (CoreAt.ofCheap_inLoops c)]
  exact triple_bot_iff_run.mpr ⟨false, s₀, rfl, rfl, rfl⟩

/-- `whnfArgI` outside the loops is `whnfI`. -/
theorem whnfArgC_spec (ih : SSimC Tot cfg eager env G r₀) {at' : CoreAt}
    (hat : at'.inLoops = false) {s₀ : CState} {d : Nat} {i : Expr} (hs : CSOK cfg eager env s₀)
    (hw : Expr.WScoped d i) (hG : Tot → Answers (G.whnf d i)) :
    ⦃fun s => s = s₀⦄ whnfArgI (mkFEnv env) r₀ at' d i
    ⦃fun r s' => CSOK cfg eager env s' ∧ G.whnf d i = .ok r ∧ Expr.WScoped d r; FailsOnly Tot⦄ := by
  rw [whnfArgI.eq_def, hat]; exact ih.whnf hs hw hG

/-- `reduceNatI` simulates its pure original. -/
theorem reduceNatC_spec (ih : SSimC Tot cfg eager env G r₀) {d : Nat} {i : Expr} {s₀ : CState}
    (hs : CSOK cfg eager env s₀) (hw : Expr.WScoped d i)
    (hG : Tot → Answers (reduceNat cfg G env d i)) :
    ⦃fun s => s = s₀⦄ reduceNatI (mkFEnv env) r₀ .full d i
    ⦃fun o s' => CSOK cfg eager env s' ∧ reduceNat cfg G env d i = .ok o ∧ OptWS d o;
      FailsOnly Tot⦄ := by
  sym only [conleche_grind, reduceNat_nested, reduceNat.eq_1, reduceNat.eq_2,
      mkFEnv_natLit, rawNatLitC?_spec, nameIsC_eq, mkFEnv_byteLit] =>
    vcgen [reduceNatI.eq_def, maxNatSizeM, whnfArgC_spec ih CoreAt.full_inLoops] <;> finish

end Walks4

end ConLeche.Cached
