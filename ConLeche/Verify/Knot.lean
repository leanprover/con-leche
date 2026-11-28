module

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

end ConLeche
