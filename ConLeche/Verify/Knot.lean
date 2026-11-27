module

import ConLeche.Kernel.TypeChecker
public import ConLeche.Kernel.CoreIO

public section

/-!
# Knot equations

The unfolding equations of the pure knot's entry points
(`whnfCore mode eager env d e`, …) into the core bodies applied to the knot
record `pureFns mode eager env` (`*_unfold`, from the `partial_fixpoint`
equations), and the record's slots read back as the named entry points
(`*_def`, `rfl`).  Inversion and claims lemmas are stated against the
bodies with an abstract record; instantiating the record with
`pureFns mode eager env` and rewriting with these equations recovers the
statements the higher layers consume.
-/

namespace ConLeche

variable {mode : CheckMode} {eager : Bool}

/-! ## Loop step budgets

The reduction and lazy-delta loops (task #106) run on their own step
budgets, kept `irreducible` so that unfolding does not try to evaluate
them.  Proofs that need to peel one iteration use these positivity
witnesses instead. -/

theorem whnfLoopFuel_succ : ∃ n, whnfLoopFuel = n + 1 :=
  ⟨4611686018427387903, by unfold whnfLoopFuel; rfl⟩

/-- The binder node of a kind: a λ (`true`) or a ∀ (`false`), the
shapes `Expr.binderPair?` reads. -/
@[expose] def Expr.binderOf : Bool → Expr → Expr → Expr
  | true, t, b => .lam t b
  | false, t, b => .forallE t b

/-- `Expr.binderPair?`, read back: two binders of the kind. -/
theorem Expr.binderPair?_some {lam : Bool} {B₁ B₂ t₁ b₁ t₂ b₂ : Expr}
    (h : Expr.binderPair? lam B₁ B₂ = some (t₁, b₁, t₂, b₂)) :
    B₁ = Expr.binderOf lam t₁ b₁ ∧ B₂ = Expr.binderOf lam t₂ b₂ := by
  cases lam <;> cases B₁ <;> cases B₂ <;>
    simp only [Expr.binderPair?, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    (obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩)

/-! ## Unfolding -/

theorem whnfCore_unfold (env : Env) (d : Nat) (e : Expr) {c : Bool} :
    whnfCore mode eager env d e c = whnfCoreBody mode (pureFns mode eager env) env c d e := by
  rw [whnfCore.eq_1]; rfl

theorem whnf_unfold (env : Env) (d : Nat) (e : Expr) :
    whnf mode eager env d e = whnfBody (pureFns mode eager env) env d e := by
  rw [whnf.eq_1]; rfl

theorem inferTypeCore_unfold (env : Env) (d : Nat) (e : Expr) :
    inferTypeCore mode eager env d e = inferBody (pureFns mode eager env) env d e := by
  rw [inferTypeCore.eq_1]; rfl

theorem isDefEqCore_unfold (env : Env) (d : Nat) (a b : Expr) :
    isDefEqCore mode eager env d a b = defeqBody mode eager (pureFns mode eager env) env d a b := by
  rw [isDefEqCore.eq_1]; rfl

/-! ## The io lane (task #161 stage 2)

The io knot is a *leaf* lane: its reduction and definitional-equality
fields are the full knot's, so the equations below fold them straight back
to the full spellings and the io claims family consumes the sealed four
unchanged. -/

@[simp] theorem pureFnsIO_whnf (env : Env) (d : Nat) (e : Expr) :
    (pureFnsIO mode eager env).whnf d e = whnf mode eager env d e := rfl

@[simp] theorem pureFnsIO_defeq (env : Env) (d : Nat) (a b : Expr) :
    (pureFnsIO mode eager env).defeq d a b = isDefEqCore mode eager env d a b := rfl

theorem ensureSortIO_def (env : Env) (d : Nat) (e : Expr) :
    ensureSort (pureFnsIO mode eager env) env d e = ensureSortCore mode eager env d e := rfl

theorem inferTypeCoreIO_unfold (env : Env) (d : Nat) (e : Expr) :
    inferTypeCoreIO mode eager env d e = inferBodyIO (pureFnsIO mode eager env) env d e := by
  show inferTypeIO mode eager env d e = _
  rw [inferTypeIO.eq_1]; rfl

theorem inferIO_def (env : Env) (d : Nat) (e : Expr) :
    (pureFnsIO mode eager env).infer d e = inferTypeCoreIO mode eager env d e := rfl

/-! ## The io slot (task #172 B4)

The executable knot's `inferIO` slot **is** the leaf-lane
`inferTypeCoreIO` the io claims are stated at (`inferTypeIO_on`), at
every mode (task #346): without fuel, by definition. -/

theorem inferTypeIO_unfold (env : Env) (d : Nat) (e : Expr) :
    inferTypeIO mode eager env d e =
      inferBodyIO (CoreFns.ioView (pureFns mode eager env)) env d e := by
  rw [inferTypeIO.eq_1]; rfl

theorem inferTypeIO_def (env : Env) (d : Nat) (e : Expr) :
    (pureFns mode eager env).inferIO d e = inferTypeIO mode eager env d e := rfl

/-- **The io identification**: the executable io slot runs the leaf-lane
`inferTypeCoreIO` — the io claims' stated subject. -/
theorem inferTypeIO_on (env : Env) (d : Nat) (e : Expr) :
    inferTypeIO mode eager env d e = inferTypeCoreIO mode eager env d e := rfl

theorem whnfCore_def (env : Env) (d : Nat) (e : Expr) {c : Bool} :
    (pureFns mode eager env).whnfCore c d e = whnfCore mode eager env d e c := rfl

theorem whnf_def (env : Env) (d : Nat) (e : Expr) :
    (pureFns mode eager env).whnf d e = whnf mode eager env d e := rfl

theorem infer_def (env : Env) (d : Nat) (e : Expr) :
    (pureFns mode eager env).infer d e = inferTypeCore mode eager env d e := rfl

theorem defeq_def (env : Env) (d : Nat) (a b : Expr) :
    (pureFns mode eager env).defeq d a b = isDefEqCore mode eager env d a b := rfl

/-- **The eager slot is the eager tower's `defeq`** (task #353). -/
theorem defeqE_def (env : Env) (d : Nat) (a b : Expr) :
    (pureFns mode eager env).defeqE d a b = isDefEqCore mode true env d a b := rfl

/-- The eager flag an application argument's type is compared at (task
#353): the eager tower for an `eagerReduce _ _` argument (`defeqArg`). -/
@[expose] def argEager (eager : Bool) (a : Expr) : Bool :=
  if a.isEagerReduce then true else eager

/-- The full-grade argument check, read as one comparison at the
argument's flag. -/
theorem defeqArg_def (env : Env) (d : Nat) (a ta ty : Expr) :
    defeqArg (pureFns mode eager env) d a ta ty =
      isDefEqCore mode (argEager eager a) env d ta ty := by
  unfold defeqArg argEager
  split
  · exact defeqE_def env d ta ty
  · rfl

theorem ensureSort_def (env : Env) (d : Nat) (e : Expr) :
    ensureSort (pureFns mode eager env) env d e = ensureSortCore mode eager env d e := rfl

/-! Named spellings for the record-parameterized helpers over the pure knot:
an unfolded body calls them with `pureFns mode eager env`, and their facts
are stated at these names. -/

abbrev iotaRecPure (mode : CheckMode) (eager : Bool) (env : Env) : Nat → Expr →
    CheckM (Option Expr) := iotaRec mode (pureFns mode eager env) env

abbrev iotaCertsFullPure (mode : CheckMode) (eager : Bool) (env : Env) : Nat → Expr →
    List Expr → CheckM Bool := iotaCertsFull (pureFns mode eager env) env

abbrev iotaIndexOkPure (mode : CheckMode) (eager : Bool) (env : Env) : Nat → Nat →
    Nat → Nat →
    Expr → List Expr → List Expr → CheckM Bool := iotaIndexOk (pureFns mode eager env) env

abbrev defEqListPure (mode : CheckMode) (eager : Bool) (env : Env) : Nat → List Expr
    →
    List Expr → CheckM Bool := defEqList (pureFns mode eager env) env

abbrev proofIrrelPure (mode : CheckMode) (eager : Bool) (env : Env) : Nat → Expr →
    Expr →
    CheckM Bool := proofIrrel (pureFns mode eager env)

abbrev propIrrelPure (mode : CheckMode) (eager : Bool) (env : Env) : Nat → Expr →
    Expr →
    CheckM Bool := propIrrel (pureFns mode eager env) env

abbrev stuckIrrelPure (mode : CheckMode) (eager : Bool) (env : Env) : Nat → Expr →
    Expr →
    CheckM Bool := stuckIrrel (pureFns mode eager env) env

abbrev structEtaCertPure (mode : CheckMode) (eager : Bool) (env : Env) : Nat → Expr
    → Expr →
    CheckM Bool := structEtaCert (pureFns mode eager env) env

abbrev structEtaCertWithPure (mode : CheckMode) (eager : Bool) (env : Env) : Nat →
    Expr → Expr →
    Expr → CheckM Bool := structEtaCertWith (pureFns mode eager env) env

abbrev structUnitCertPure (mode : CheckMode) (eager : Bool) (env : Env) : Nat → Expr
    → Expr →
    CheckM Bool := structUnitCert (pureFns mode eager env) env

abbrev structEtaFullPure (mode : CheckMode) (eager : Bool) (env : Env) : Nat → Expr
    → Expr → CheckM Bool := structEtaFull (pureFns mode eager env) env

abbrev structEtaExpandPure (mode : CheckMode) (eager : Bool) (env : Env) : Nat →
    Nat → Expr → Expr → Expr → CheckM Bool := structEtaExpand (pureFns mode eager env) env

abbrev isPropTypePure (mode : CheckMode) (eager : Bool) (env : Env) : Nat → Expr →
    CheckM Bool := isPropType (pureFns mode eager env)

abbrev unitLikeLoopPure (mode : CheckMode) (eager : Bool) (env : Env) : Nat → Nat →
    Expr → CheckM Bool := unitLikeLoop (pureFns mode eager env) env

abbrev etaCertPure (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat)
    (ty body : Expr) (b : Expr) : CheckM Bool :=
  etaCert mode (pureFns mode eager env) env d ty body b

abbrev majorToCtorPure (mode : CheckMode) (eager : Bool) (env : Env) : Nat → Name →
    Bool → List RecRule → Expr → CheckM Expr := majorToCtor mode (pureFns mode eager env) env

abbrev litMajorToCtorPure (mode : CheckMode) (eager : Bool) (env : Env) : Nat → Expr
    →
    CheckM Expr := litMajorToCtor (pureFns mode eager env) env

abbrev prepareMajorPure (mode : CheckMode) (eager : Bool) (env : Env) : Nat → Name →
    Bool → List RecRule → Expr → CheckM Expr := prepareMajor mode (pureFns mode eager env) env

abbrev projLitToCtorPure (mode : CheckMode) (eager : Bool) (env : Env) : Nat → Expr →
    CheckM Expr := projLitToCtor (pureFns mode eager env) env

abbrev reduceNatPure (mode : CheckMode) (eager : Bool) (env : Env) : Nat → Expr →
    CheckM (Option Expr) := reduceNat (pureFns mode eager env) env


abbrev defeqSpinePure (mode : CheckMode) (eager : Bool) (env : Env) : Nat → Expr →
    Expr →
    CheckM Bool := defeqSpine (pureFns mode eager env) env

abbrev reduceProjCorePure (mode : CheckMode) (eager : Bool) (env : Env) : Nat → Name
    →
    Nat → Expr → CheckM (Option Expr) := reduceProjCore mode (pureFns mode eager env) env

abbrev quickDefEqPure (mode : CheckMode) (eager : Bool) (env : Env) : Nat → Expr →
    Expr →
    CheckM (Option Bool) := quickDefEq mode (pureFns mode eager env)

abbrev defeqBindersPure (mode : CheckMode) (eager : Bool) (env : Env) : Bool →
    Nat → Nat → List Expr → Expr → Expr → Expr → Expr → CheckM Bool :=
  defeqBinders mode (pureFns mode eager env)

abbrev defeqBindersInnerPure (mode : CheckMode) (eager : Bool) (env : Env) : Bool →
    Nat → Expr → Expr → CheckM Bool := defeqBindersInner mode (pureFns mode eager env)

abbrev defeqOffsetPure (mode : CheckMode) (eager : Bool) (env : Env) : Nat → Expr →
    Expr →
    CheckM (Option Bool) := defeqOffset (pureFns mode eager env)

abbrev tryUnfoldProjAppPure (mode : CheckMode) (eager : Bool) (env : Env) : Nat →
    Expr →
    CheckM (Option Expr) := tryUnfoldProjApp (pureFns mode eager env)

abbrev deltaQuickPure (mode : CheckMode) (eager : Bool) (env : Env) : Nat → Expr →
    Expr →
    CheckM DeltaStep := deltaQuick mode (pureFns mode eager env)

abbrev lazyDeltaStepPure (mode : CheckMode) (eager : Bool) (env : Env) : Nat → Expr
    → Expr →
    CheckM DeltaStep := lazyDeltaStep mode (pureFns mode eager env) env

abbrev lazyDeltaReductionPure (mode : CheckMode) (eager : Bool) (env : Env) : Nat →
    Nat →
    Expr → Expr → CheckM LazyRes := lazyDeltaReduction mode eager (pureFns mode eager env) env

abbrev lazyDeltaProjReductionPure (mode : CheckMode) (eager : Bool) (env : Env) :
    Nat →
    Name → Nat → Nat → Expr → Expr → CheckM Bool :=
  lazyDeltaProjReduction mode (pureFns mode eager env) env

abbrev defeqProjPairPure (mode : CheckMode) (eager : Bool) (env : Env) : Nat → Expr
    → Expr →
    CheckM Bool := defeqProjPair mode (pureFns mode eager env) env

abbrev defeqStuckPure (mode : CheckMode) (eager : Bool) (env : Env) : Nat → Expr →
    Expr →
    CheckM Bool := defeqStuck mode (pureFns mode eager env) env

abbrev defeqLazyPure (mode : CheckMode) (eager : Bool) (env : Env) : Nat → Expr →
    Expr → CheckM Bool := defeqLazy mode eager (pureFns mode eager env) env

/-! Folding rewrites: record-applied helper spellings into their named
spellings (used right after unfolding a body in an inversion proof). -/

theorem iotaRec_fold (env : Env) :
    iotaRec mode (pureFns mode eager env) env = iotaRecPure mode eager env := rfl
theorem iotaCertsFull_fold (env : Env) :
    iotaCertsFull (pureFns mode eager env) env = iotaCertsFullPure mode eager env := rfl
theorem iotaIndexOk_fold (env : Env) :
    iotaIndexOk (pureFns mode eager env) env = iotaIndexOkPure mode eager env := rfl
theorem defEqList_fold (env : Env) :
    defEqList (pureFns mode eager env) env = defEqListPure mode eager env := rfl
theorem proofIrrel_fold (env : Env) :
    proofIrrel (pureFns mode eager env) = proofIrrelPure mode eager env := rfl
theorem propIrrel_fold (env : Env) :
    propIrrel (pureFns mode eager env) env = propIrrelPure mode eager env := rfl
theorem stuckIrrel_fold (env : Env) :
    stuckIrrel (pureFns mode eager env) env = stuckIrrelPure mode eager env := rfl
theorem structEtaCert_fold (env : Env) :
    structEtaCert (pureFns mode eager env) env = structEtaCertPure mode eager env := rfl
theorem structEtaCertWith_fold (env : Env) :
    structEtaCertWith (pureFns mode eager env) env =
      structEtaCertWithPure mode eager env := rfl
theorem structUnitCert_fold (env : Env) :
    structUnitCert (pureFns mode eager env) env = structUnitCertPure mode eager env :=
        rfl
theorem structEtaFull_fold (env : Env) :
    structEtaFull (pureFns mode eager env) env = structEtaFullPure mode eager env := rfl
theorem structEtaExpand_fold (env : Env) :
    structEtaExpand (pureFns mode eager env) env = structEtaExpandPure mode eager env :=
        rfl
theorem isPropType_fold (env : Env) :
    isPropType (pureFns mode eager env) = isPropTypePure mode eager env := rfl
theorem unitLikeLoop_fold (env : Env) :
    unitLikeLoop (pureFns mode eager env) env = unitLikeLoopPure mode eager env := rfl
theorem etaCert_fold (env : Env) :
    etaCert mode (pureFns mode eager env) env = etaCertPure mode eager env := rfl
theorem majorToCtor_fold (env : Env) :
    majorToCtor mode (pureFns mode eager env) env = majorToCtorPure mode eager env :=
        rfl
theorem litMajorToCtor_fold (env : Env) :
    litMajorToCtor (pureFns mode eager env) env = litMajorToCtorPure mode eager env :=
        rfl
theorem prepareMajor_fold (env : Env) :
    prepareMajor mode (pureFns mode eager env) env = prepareMajorPure mode eager env :=
        rfl
theorem projLitToCtor_fold (env : Env) :
    projLitToCtor (pureFns mode eager env) env = projLitToCtorPure mode eager env := rfl
theorem reduceNat_fold (env : Env) :
    reduceNat (pureFns mode eager env) env = reduceNatPure mode eager env := rfl
theorem defeqSpine_fold (env : Env) :
    defeqSpine (pureFns mode eager env) env = defeqSpinePure mode eager env := rfl
theorem reduceProjCore_fold (env : Env) :
    reduceProjCore mode (pureFns mode eager env) env = reduceProjCorePure mode eager env := rfl
theorem quickDefEq_fold (env : Env) :
    quickDefEq mode (pureFns mode eager env) = quickDefEqPure mode eager env := rfl
theorem defeqOffset_fold (env : Env) :
    defeqOffset (pureFns mode eager env) = defeqOffsetPure mode eager env := rfl
theorem tryUnfoldProjApp_fold (env : Env) :
    tryUnfoldProjApp (pureFns mode eager env) = tryUnfoldProjAppPure mode eager env :=
        rfl
theorem deltaQuick_fold (env : Env) :
    deltaQuick mode (pureFns mode eager env) = deltaQuickPure mode eager env := rfl
theorem lazyDeltaStep_fold (env : Env) :
    lazyDeltaStep mode (pureFns mode eager env) env = lazyDeltaStepPure mode eager env
        := rfl
theorem lazyDeltaReduction_fold (env : Env) :
    lazyDeltaReduction mode eager (pureFns mode eager env) env =
      lazyDeltaReductionPure mode eager env := rfl
theorem lazyDeltaProjReduction_fold (env : Env) :
    lazyDeltaProjReduction mode (pureFns mode eager env) env =
      lazyDeltaProjReductionPure mode eager env := rfl
theorem defeqProjPair_fold (env : Env) :
    defeqProjPair mode (pureFns mode eager env) env = defeqProjPairPure mode eager env
        := rfl
theorem defeqStuck_fold (env : Env) :
    defeqStuck mode (pureFns mode eager env) env = defeqStuckPure mode eager env := rfl
theorem defeqLazy_fold (env : Env) :
    defeqLazy mode eager (pureFns mode eager env) env = defeqLazyPure mode eager env :=
        rfl

end ConLeche
