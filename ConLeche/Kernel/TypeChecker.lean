module

public import ConLeche.Kernel.CoreOrder

@[expose] public section

/-!
# The pure knot

The core bodies (`ConLeche.Kernel.Core`) tied together at `CheckM`, with
no memoization: this instance is the **specification** — all semantic
verification (`ConLeche/Verify/*`, `ConLeche/Semantics/*`, `ConLeche/Model/*`)
reasons about these entry points, and the refinement bridge (see DESIGN.md)
carries every claim over to the cached instance the checker executes
(`ConLeche.Cached.CoreC`).

The knot is a least fixed point (`partial_fixpoint`, in the flat order of
`ConLeche/Kernel/CoreOrder.lean`), not a fuel recursion: an entry point
either answers or diverges, and the proofs reason about answers
(`= .ok v`) by the knot's unfolding equations (`*_unfold`,
`ConLeche/Verify/Knot.lean`) and its fixpoint induction
(`whnfCore.mutual_fixpoint_induct`).  The eager slot `defeqE` is `defeq` at
`eager := true` (the eager tower, task #353); the io slot `inferIO` is the io
body over the io-grade view of the knot (task #170).
-/

namespace ConLeche

variable (mode : CheckMode)

mutual

/-- Head normalization without delta; `cheap` is the official kernel's
`cheap_proj` (`whnfCoreBody`), off by default. -/
def whnfCore (eager : Bool) (env : Env) (depth : Nat) (e : Expr) (cheap : Bool := false) :
    CheckM Expr :=
  whnfCoreBody mode
    { whnfCore := fun c d e => whnfCore eager env d e c, whnf := whnf eager env,
      infer := inferTypeCore eager env, defeq := isDefEqCore eager env,
      defeqE := isDefEqCore true env, inferIO := inferTypeIO eager env } env cheap depth e
partial_fixpoint

/-- The full reduction loop. -/
def whnf (eager : Bool) (env : Env) (depth : Nat) (e : Expr) : CheckM Expr :=
  whnfBody
    { whnfCore := fun c d e => whnfCore eager env d e c, whnf := whnf eager env,
      infer := inferTypeCore eager env, defeq := isDefEqCore eager env,
      defeqE := isDefEqCore true env, inferIO := inferTypeIO eager env } env depth e
partial_fixpoint

/-- Full-grade type inference: the declaration front door's entry —
official's `infer_type_core(e, infer_only = false)`. -/
def inferTypeCore (eager : Bool) (env : Env) (depth : Nat) (e : Expr) : CheckM Expr :=
  inferBody
    { whnfCore := fun c d e => whnfCore eager env d e c, whnf := whnf eager env,
      infer := inferTypeCore eager env, defeq := isDefEqCore eager env,
      defeqE := isDefEqCore true env, inferIO := inferTypeIO eager env } env depth e
partial_fixpoint

/-- Type inference at the io grade: the knot's `inferIO` slot — what every
internal inference call site runs (task #170). -/
def inferTypeIO (eager : Bool) (env : Env) (depth : Nat) (e : Expr) : CheckM Expr :=
  inferBodyIO
    { whnfCore := fun c d e => whnfCore eager env d e c, whnf := whnf eager env,
      infer := inferTypeIO eager env, defeq := isDefEqCore eager env,
      defeqE := isDefEqCore true env, inferIO := inferTypeIO eager env } env depth e
partial_fixpoint

/-- Definitional equality. -/
def isDefEqCore (eager : Bool) (env : Env) (depth : Nat) (a b : Expr) : CheckM Bool :=
  defeqBody mode eager
    { whnfCore := fun c d e => whnfCore eager env d e c, whnf := whnf eager env,
      infer := inferTypeCore eager env, defeq := isDefEqCore eager env,
      defeqE := isDefEqCore true env, inferIO := inferTypeIO eager env } env depth a b
partial_fixpoint

end

/-- The pure core as a record. -/
def pureFns (eager : Bool) (env : Env) : CoreFns CheckM :=
  { whnfCore := fun c d e => whnfCore mode eager env d e c, whnf := whnf mode eager env,
    infer := inferTypeCore mode eager env, defeq := isDefEqCore mode eager env,
    defeqE := isDefEqCore mode true env, inferIO := inferTypeIO mode eager env }

/-- `ensureSort` over the pure knot. -/
def ensureSortCore (eager : Bool) (env : Env) (depth : Nat) (e : Expr) : CheckM Level :=
  ensureSort (pureFns mode eager env) env depth e

end ConLeche
