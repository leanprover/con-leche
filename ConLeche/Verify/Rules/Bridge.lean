module

public import ConLeche.Verify.Rules.Defs
import ConLeche.Verify.Rules.RedBridge
import ConLeche.Verify.Rules.DefEqBridge
import ConLeche.Verify.Rules.InferBridge
import ConLeche.Verify.KnotInduct

public section

/-!
# The bridge, closed (task #305)

The five bridges at the pure knot: one knot induction
(`knot_induct_sat`, `Verify/KnotInduct.lean`) whose claims are the
bridges' (a success is a derivation) and whose steps are the body
bridges of the three lane files (`whnfCoreBody_bridge`, `whnfBody_bridge`,
`inferBody_bridge`, `inferBodyIO_bridge`, `defeqBody_bridge`), each over
a record whose slots are bridged.  The step's λ-congruence and η arms
wait for the checker's body-type runs (task #342 S4, L-ck; the S4 ledger).
-/

namespace ConLeche.Rules

variable {lim : Nat}

variable {env : Env}

/-- **The bridge**: an accepting run of any of the five entry points
of a pure knot that runs the verified checks, on or off the eager
tower (task #353), yields a derivation.  The induction is over both
flags at once: the full-grade application rule compares an
`eagerReduce _ _` argument at `eager := true` (the record's eager slot). -/
theorem bridgeAt (env : Env) (eager : Bool) :
    WhnfCoreBridge env (fun c d e => whnfCore (.verified lim) eager env d e c) ∧
      WhnfBridge env (whnf (.verified lim) eager env) ∧
        DefEqBridge env (isDefEqCore (.verified lim) eager env) ∧
          InferBridge env (inferTypeCore (.verified lim) eager env) ∧
            InferIOBridge env (inferTypeIO (.verified lim) eager env) := by
  have h := knot_induct_sat (fun _ d e _ v => Red env d e v) (fun _ d e v => Red env d e v)
    (fun _ d e t => Infer env .full d e t) (fun _ d e t => Infer env .io d e t)
    (fun _ d a b v => v = true → DefEq env d a b) (.verified lim) env
    (fun _ _ ⟨⟨hwc, hwh, hdq, _, hio⟩, hinf⟩ _ _ _ _ h =>
      whnfCoreBody_bridge (fun h => hwc _ _ _ _ h) (fun h => hwh _ _ _ h)
        (fun h => hdq _ _ _ _ h rfl) (fun h => hinf _ _ _ h) (fun h => hio _ _ _ h) h)
    (fun _ _ ⟨⟨hwc, hwh, _, _, _⟩, _⟩ _ _ _ h =>
      whnfBody_bridge (fun h => hwc _ _ _ _ h) (fun h => hwh _ _ _ h) h)
    (fun _ _ ⟨⟨_, hwh, hdq, hdqE, hio⟩, hinf⟩ _ _ _ h =>
      inferBody_bridge (fun h => hwh _ _ _ h) (fun h => hdq _ _ _ _ h rfl)
        (fun h => hdqE _ _ _ _ h rfl) (fun h => hinf _ _ _ h) (fun h => hio _ _ _ h) h)
    (fun _ _ ⟨_, hwh, _, _, hio⟩ _ _ _ h =>
      inferBodyIO_bridge (fun h => hwh _ _ _ h) (fun h => hio _ _ _ h) h)
    (fun _ _ ⟨⟨hwc, hwh, hdq, _, hio⟩, hinf⟩ _ _ _ v h hv => by
      subst hv
      exact defeqBody_bridge (fun h => hwc _ _ _ _ h) (fun h => hwh _ _ _ h)
        (fun h => hdq _ _ _ _ h rfl) (fun h => hinf _ _ _ h) (fun h => hio _ _ _ h) h)
  obtain ⟨⟨hwc, hwh, hdq, -, hio⟩, hinf⟩ := h eager
  exact ⟨fun h => hwc _ _ _ _ h, fun h => hwh _ _ _ h, fun h => hdq _ _ _ _ h rfl,
    fun h => hinf _ _ _ h, fun h => hio _ _ _ h⟩

/-- The bridge at the `--verified` mode. -/
theorem bridge (env : Env) :
    WhnfCoreBridge env (fun c d e => whnfCore (.verified lim) false env d e c) ∧
      WhnfBridge env (whnf (.verified lim) false env) ∧
        DefEqBridge env (isDefEqCore (.verified lim) false env) ∧
          InferBridge env (inferTypeCore (.verified lim) false env) ∧
            InferIOBridge env (inferTypeIO (.verified lim) false env) :=
  bridgeAt env false

theorem whnfCore_bridge {d : Nat} {e e' : Expr}
    (h : whnfCore (.verified lim) false env d e = .ok e') : Red env d e e' :=
  (bridge env).1 h

theorem whnf_bridge {d : Nat} {e e' : Expr}
    (h : whnf (.verified lim) false env d e = .ok e') : Red env d e e' :=
  (bridge env).2.1 h

theorem isDefEqCore_bridge {d : Nat} {a b : Expr}
    (h : isDefEqCore (.verified lim) false env d a b = .ok true) : DefEq env d a b :=
  (bridge env).2.2.1 h

theorem inferTypeCore_bridge {d : Nat} {e t : Expr}
    (h : inferTypeCore (.verified lim) false env d e = .ok t) : Infer env .full d e t :=
  (bridge env).2.2.2.1 h

theorem inferTypeIO_bridge {d : Nat} {e t : Expr}
    (h : inferTypeIO (.verified lim) false env d e = .ok t) : Infer env .io d e t :=
  (bridge env).2.2.2.2 h

end ConLeche.Rules
