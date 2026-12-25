module

public import ConLeche.Verify.Cached.KnotC
import ConLeche.Kernel.CheckerBase
import ConLeche.Cached.CheckerC

public section

/-!
# Cached checker: the per-declaration faithfulness kit (task #163)

The cached core simulation (`CSOK`/`SimC`, `ConLeche/Verify/Cached/SimC.lean`, knotted in
`ConLeche/Verify/Cached/KnotC.lean`) is stated for *arbitrary* initial
states, so extending the cache lifetime from one entry call to one
declaration needs no new state invariant: this file provides the shared
entry points' triples (`opI_spec`, `opW_spec`, `opB_spec`,
`opS_spec`) — a successful shared-state operation run from any `CSOK`
state preserves the invariant and answers what the pure operation
answers — and the same triples at the `sharedOpsC` projections a generic
checker function calls (`inferS_spec`, `whnfS_spec`, `defeqS_spec`,
`sortS_spec`: `vcgen` finds a spec by the program's head, and a triple
about `opB …` is not found for `(sharedOpsC …).isDefEq …`).

Two facts the kit relies on live elsewhere:

* `push_mkFEnv` (`ConLeche/Verify/CheckerF.lean`) is `Expr`-level — the
  index of a cons-extended environment is one insert, with no reference
  to any state representation;
* `flushC_csok` (`ConLeche/Verify/Cached/SimC.lean`): after a flush the
  state satisfies `CSOK` for *any* environment, which is what makes the
  driver-directed flush at environment transitions sound.

The runners pass their argument through, so a fabricated node is a
plain `pure` and the `opI`/`opW` result relation stays on `Expr` and is
state-free.

The driver-level walks composing these are in
`ConLeche/Verify/Cached/BridgeCS*.lean`.
-/

namespace ConLeche.Cached

variable {lim : Nat}

open ConLeche
open ConLeche.Expr Std.WP
open scoped Lean.Order

variable {cfg : CoreConfig}

/-! ## Shared entry points simulate the pure operations -/

section Runners

variable {env : Env} {s₀ : CState}

/-- Shared `inferType` simulates the pure one. -/
theorem opI_spec (henv : EnvWF env) {d : Nat}
    {e : Expr} (hs : CSOK (.verified lim) false env s₀) (hw : Expr.WScoped d e) :
    ⦃fun s => s = s₀⦄ opI .verified (mkFEnv env) d e
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧ (pureOps (.verified lim)).inferType env d e = .ok v ∧
      Expr.WScoped d v; ⊤⦄ :=
  triple_sound ((ssimC env henv).infer hs hw False.elim)

/-- Shared `whnf` simulates the pure one. -/
theorem opW_spec (henv : EnvWF env) {d : Nat}
    {e : Expr} (hs : CSOK (.verified lim) false env s₀) (hw : Expr.WScoped d e) :
    ⦃fun s => s = s₀⦄ opW .verified (mkFEnv env) d e
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧ (pureOps (.verified lim)).whnf env d e = .ok v ∧
      Expr.WScoped d v; ⊤⦄ :=
  triple_sound ((ssimC env henv).whnf hs hw False.elim)

/-- Shared `isDefEq` simulates the pure one. -/
theorem opB_spec (henv : EnvWF env) {d : Nat} {a b : Expr}
    (hs : CSOK (.verified lim) false env s₀) (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b) :
    ⦃fun s => s = s₀⦄ opB .verified (mkFEnv env) d a b
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧ (pureOps (.verified lim)).isDefEq env d a b = .ok v; ⊤⦄ :=
  triple_sound ((ssimC env henv).defeq hs hwa hwb False.elim)

/-- Shared `ensureSort` simulates the pure one: the body walk's answer at
the pure helper is the shared operation's (`ensureSort_def`, by definition). -/
theorem opS_spec (henv : EnvWF env) {d : Nat} {e : Expr}
    (hs : CSOK (.verified lim) false env s₀) (hw : Expr.WScoped d e) :
    ⦃fun s => s = s₀⦄ opS .verified (mkFEnv env) d e
    ⦃fun u s' => CSOK (.verified lim) false env s' ∧ (pureOps (.verified lim)).ensureSort env d e = .ok u; ⊤⦄ :=
  triple_sound (ensureSortC_spec (ssimC env henv) hs hw False.elim)

/-! The shared operations as triples at the `sharedOpsC` projections, the
form a walk calls them in (`vcgen` finds a spec by the program's head). -/

theorem inferS_spec (henv : EnvWF env) {d : Nat} {e : Expr}
    {s₀ : CState} (hs : CSOK (.verified lim) false env s₀) (hw : Expr.WScoped d e) :
    ⦃fun s => s = s₀⦄ (sharedOpsC .verified (mkFEnv env)).inferType env d e
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧ (pureOps (.verified lim)).inferType env d e = .ok v ∧
      Expr.WScoped d v; ⊤⦄ :=
  opI_spec henv hs hw

theorem whnfS_spec (henv : EnvWF env) {d : Nat} {e : Expr}
    {s₀ : CState} (hs : CSOK (.verified lim) false env s₀) (hw : Expr.WScoped d e) :
    ⦃fun s => s = s₀⦄ (sharedOpsC .verified (mkFEnv env)).whnf env d e
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧ (pureOps (.verified lim)).whnf env d e = .ok v ∧
      Expr.WScoped d v; ⊤⦄ :=
  opW_spec henv hs hw

theorem defeqS_spec (henv : EnvWF env) {d : Nat}
    {a b : Expr} {s₀ : CState} (hs : CSOK (.verified lim) false env s₀) (hwa : Expr.WScoped d a)
    (hwb : Expr.WScoped d b) :
    ⦃fun s => s = s₀⦄ (sharedOpsC .verified (mkFEnv env)).isDefEq env d a b
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧ (pureOps (.verified lim)).isDefEq env d a b = .ok v; ⊤⦄ :=
  opB_spec henv hs hwa hwb

theorem sortS_spec (henv : EnvWF env) {d : Nat} {e : Expr}
    {s₀ : CState} (hs : CSOK (.verified lim) false env s₀) (hw : Expr.WScoped d e) :
    ⦃fun s => s = s₀⦄ (sharedOpsC .verified (mkFEnv env)).ensureSort env d e
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧ (pureOps (.verified lim)).ensureSort env d e = .ok v; ⊤⦄ :=
  opS_spec (lim := lim) henv hs hw

end Runners

end ConLeche.Cached
