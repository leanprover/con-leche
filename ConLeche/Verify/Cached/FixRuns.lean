module

public import ConLeche.Verify.FixBridge
public import ConLeche.Verify.Cached.Grind

/-!
# Spike: the migration hook for the cached simulation

`Runs` at a fueled entry point *is* a fuel-free success, so a cached walk's
postcondition can state `Fix.whnf … = .ok r` (no `∃ F`), and the decl-level
proofs that compose `Runs` over `fueledOpsM` stay as they are.
-/

public section

namespace ConLeche.Cached
open ConLeche

variable {mode : CheckMode} {eager : Bool} {env : Env}

theorem runs_whnf_iff_fix {d : Nat} {e v : Expr} :
    Runs ((fueledFns mode eager env).whnf d e) v ↔ Fix.whnf mode env eager d e = .ok v :=
  fix_whnf_ok_iff.symm

theorem runs_whnfCore_iff_fix {c : Bool} {d : Nat} {e v : Expr} :
    Runs ((fueledFns mode eager env).whnfCore c d e) v ↔ Fix.whnfCore mode env eager c d e = .ok v :=
  fix_whnfCore_ok_iff.symm

theorem runs_infer_iff_fix {d : Nat} {e v : Expr} :
    Runs ((fueledFns mode eager env).infer d e) v ↔ Fix.infer mode env eager d e = .ok v :=
  fix_infer_ok_iff.symm

theorem runs_defeq_iff_fix {d : Nat} {a b : Expr} {v : Bool} :
    Runs ((fueledFns mode eager env).defeq d a b) v ↔ Fix.defeq mode env eager d a b = .ok v :=
  fix_defeq_ok_iff.symm

theorem runs_inferIO_iff_fix {d : Nat} {e v : Expr} :
    Runs ((fueledFns mode eager env).inferIO d e) v ↔ Fix.inferIO mode env eager d e = .ok v :=
  fix_inferIO_ok_iff.symm

end ConLeche.Cached
