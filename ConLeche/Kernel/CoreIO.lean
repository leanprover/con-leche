module

public import ConLeche.Kernel.TypeChecker

@[expose] public section

/-!
# The io lane: infer at official's infer-only grade

`inferBodyIO` lives in `ConLeche/Kernel/Core.lean` (so the knot can tie
it); the executable knot's `inferIO` slot runs it at every mode.  The
leaf lane below (`coreKnotIO` / `inferTypeCoreIO`) is the *statement
subject* the io claims are phrased at; `Verify/Knot.lean`'s
`inferTypeIO_on` identifies the executable slot with it.

## What the lane is

The reference kernels type-check a declaration *once*, at the front
door, and let the inferences that reduction and definitional equality
perform on their own intermediate terms re-derive types **without
re-checking** (`infer_type_core(e, infer_only)`, lean4lean's
`inferType (inferOnly := true)`).  Since task #342 the io body is that
grade (the rules tier's `InferIO`, `ConLeche/Rules/Rel.lean`): an
application infers the function's type and instantiates its codomain
at the argument, with no argument check; a λ infers its body opened at
its domain, with no domain check; a `let` infers its body at the
value, with no value check.  The ∀ domain and codomain sorts and the
projection typing stay, as in official's infer-only.

## The knot boundary

`coreKnotIO` is a **leaf** lane: its `whnfCore`/`whnf`/`defeq` are the
*full* knot's, unchanged, so every relation that models those bodies
(`Red`/`Infer`/`DefEq`) keeps its subject.  Only `infer` is the io
body, and only the io body calls it; nothing in the full lane reaches
an io conclusion except through the knot's `inferIO` slot.
-/

namespace ConLeche

variable (mode : CheckMode)

/-- **The io knot** (the leaf lane): the io-grade view of the pure knot.
`whnfCore`/`whnf`/`defeq`/`defeqE` are the *full* knot's — the io lane
consumes reduction and definitional equality and never supplies them — and
`infer` is the knot's io slot.  This leaf lane is the *statement subject*
the io claims are phrased at.  (Without fuel the leaf lane and the
executable slot are the same function: both are the least fixed point of
the io body over the same record.) -/
def pureFnsIO (eager : Bool) (env : Env) : CoreFns CheckM :=
  (pureFns mode eager env).ioView

/-- Infer-only (io-grade) type inference — the io lane's single entry
point, the knot's io slot. -/
def inferTypeCoreIO (eager : Bool) (env : Env) (depth : Nat) (e : Expr) : CheckM Expr :=
  (pureFnsIO mode eager env).infer depth e

end ConLeche
