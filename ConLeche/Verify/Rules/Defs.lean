module

public import ConLeche.Rules.Rel
public import ConLeche.Kernel.CoreIO

public section

/-!
# The bridge's statements: run ⇒ derivation (task #305)

One predicate per entry point's slot: every accepting run of the slot
function yields a derivation in the rules tier
(`ConLeche/Rules/Rel.lean`).  The predicates are stated about an
arbitrary slot function, so they apply both to the pure knot's entry
points (the bridge, `Verify/Rules/Bridge.lean`) and to the slots of an
approximation record inside the knot induction's step.  The relation has
no mode index — it describes the verified checker, and the eager flag
(task #353) changes which sound steps are taken, not which steps are
sound — so one relation serves `.verified`, on and off the eager tower;
the step theorems are stated at `.verified` where a certificate is read
(the others stay general in `μ`), and the recomposition
(`Model/Rules/Recompose.lean`) uses them at `.verified`.

The five are closed by one knot induction (`Verify/Rules/Bridge.lean`),
over both flags at once, whose steps are the four body bridges of the
lane files (`RedBridge`, `DefEqBridge`, `InferBridge`: "a body over a
record whose slots are bridged is bridged") over the shared certificate
bridges (`Certs`).

**Mechanical by construction** (ruling 2): every clause of every step
theorem inverts the run with the `Verify/*` inversion lemma of its
site and lands on one rule of `ConLeche/Rules/*` whose premises are
exactly the sub-runs the inversion hands back, each sub-run being a
slot of the record and bridged by a hypothesis.
-/

namespace ConLeche.Rules

variable {μ : CheckMode} {eager : Bool} {env : Env}

/-- A `whnfCore` slot is bridged: every success is a reduction. -/
@[expose] def WhnfCoreBridge (env : Env) (wc : Bool → Nat → Expr → CheckM Expr) : Prop :=
  ∀ {c : Bool} {d : Nat} {e e' : Expr}, wc c d e = .ok e' → Red env d e e'

/-- A `whnf` slot is bridged. -/
@[expose] def WhnfBridge (env : Env) (wh : Nat → Expr → CheckM Expr) : Prop :=
  ∀ {d : Nat} {e e' : Expr}, wh d e = .ok e' → Red env d e e'

/-- A definitional-equality slot is bridged: a `true` is an equation. -/
@[expose] def DefEqBridge (env : Env) (dq : Nat → Expr → Expr → CheckM Bool) : Prop :=
  ∀ {d : Nat} {a b : Expr}, dq d a b = .ok true → DefEq env d a b

/-- A full-grade inference slot is bridged. -/
@[expose] def InferBridge (env : Env) (inf : Nat → Expr → CheckM Expr) : Prop :=
  ∀ {d : Nat} {e t : Expr}, inf d e = .ok t → Infer env .full d e t

/-- An io-grade inference slot is bridged (the knot's io slot
`inferTypeIO` is the io lane `inferTypeCoreIO`, by `rfl`). -/
@[expose] def InferIOBridge (env : Env) (io : Nat → Expr → CheckM Expr) : Prop :=
  ∀ {d : Nat} {e t : Expr}, io d e = .ok t → Infer env .io d e t

/-- A successful run of a projection guard's rows is the relation's
walk. -/
theorem checkGuardRows_bridge {inf wh : Nat → Expr → CheckM Expr} {guardSort : Level}
    (hinf : ∀ d e t, inf d e = .ok t → Infer env .io d e t)
    (hwh : ∀ d e t, wh d e = .ok t → Red env d e t) :
    ∀ rows, checkGuardRows inf wh guardSort rows = .ok () → GuardRows env guardSort rows
  | [], _ => .nil
  | (d, dom) :: rest, h => by
    unfold checkGuardRows at h
    simp only [Bind.bind, Except.bind] at h
    cases hi : inf d dom with
    | error err => rw [hi] at h; exact nomatch h
    | ok t =>
    rw [hi] at h
    dsimp only at h
    cases hw : wh d t with
    | error err => rw [hw] at h; exact nomatch h
    | ok w =>
    rw [hw] at h
    dsimp only at h
    cases w with
    | sort u =>
      dsimp only at h
      split at h
      next hz =>
        exact .row (hinf _ _ _ hi) (hwh _ _ _ hw) (by simpa using hz)
          (checkGuardRows_bridge hinf hwh rest h)
      next => exact nomatch h
    | _ => exact nomatch h

/-- The walk to a family's sort is `FormerSort`. -/
theorem formerSortLoop_bridgeW {wh : Nat → Expr → CheckM Expr}
    (hwh : ∀ d e t, wh d e = .ok t → Red env d e t) :
    ∀ {n d : Nat} {e : Expr} {s : Level},
      formerSortLoop wh d n e = .ok (some s) → FormerSort env d n e s
  | 0, d, e, s, h => by
    unfold formerSortLoop at h
    cases hr : wh d e with
    | error err => rw [hr] at h; exact nomatch h
    | ok w =>
      rw [hr] at h
      cases w with
      | sort s' =>
        cases Option.some.inj (Except.ok.inj h)
        exact .sort (hwh _ _ _ hr)
      | _ => exact nomatch h
  | n + 1, d, e, s, h => by
    unfold formerSortLoop at h
    cases hr : wh d e with
    | error err => rw [hr] at h; exact nomatch h
    | ok w =>
      rw [hr] at h
      cases w with
      | forallE dom b => exact .pi (hwh _ _ _ hr) (formerSortLoop_bridgeW hwh h)
      | _ => exact nomatch h

/-- A successful run of a projection's guard is `ProjGuard`. -/
theorem checkProjGuard_bridge {inf wh : Nat → Expr → CheckM Expr}
    (hinf : ∀ d e t, inf d e = .ok t → Infer env .io d e t)
    (hwh : ∀ d e t, wh d e = .ok t → Red env d e t)
    {entry : ProjEntry} {us : List Level}
    (h : checkProjGuard inf wh env entry us = .ok ()) : ProjGuard env entry us := by
  unfold checkProjGuard at h
  split at h
  case h_2 => exact nomatch h
  rename_i cvT caps hfT
  cases hb : projGuardSort wh cvT caps us with
  | error err => rw [hb] at h; exact nomatch h
  | ok o =>
  rw [hb] at h
  unfold projGuardSort at hb
  split at hb
  · next s hs =>
    cases hz : s.isAlwaysZero with
    | false =>
      simp only [hz, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hb
      exact .notProp hfT hs hz
    | true =>
      simp only [hz, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hb
      subst hb
      split at h
      · next rows hr => exact .prop hfT hs hz hr (checkGuardRows_bridge hinf hwh rows h)
      · exact nomatch h
  · next hs =>
    simp only [Bind.bind, Except.bind] at hb
    cases hl : formerSortLoop wh 0 (caps.nparams + caps.nIdx)
        (cvT.type.instantiateLevelParams cvT.levelParams us) with
    | error err => rw [hl] at hb; exact nomatch hb
    | ok o' =>
    rw [hl] at hb
    cases o' with
    | none => exact nomatch hb
    | some s =>
    have hfs := formerSortLoop_bridgeW hwh hl
    cases hnv : (Level.zeronessOf s).isNever with
    | true => exact .never hfT hs hfs hnv
    | false =>
      simp only [hnv, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hb
      subst hb
      split at h
      · next rows hr => exact .mayVanish hfT hs hfs hnv hr (checkGuardRows_bridge hinf hwh rows h)
      · exact nomatch h

end ConLeche.Rules
