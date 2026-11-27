module

public import ConLeche.Verify.InferLeaves
public import ConLeche.Verify.InferIOLemmas
import ConLeche.Verify.KnotInduct

public section

/-!
# Leaf-closure and loose-bvar preservation for the io lane

`ConLeche/Verify/InferLeaves.lean`'s three `inferTypeCore` preservation
inductions, at the io lane (task #161 stage 2).
The reduction legs are the full lane's (`whnf_*` — the io knot is a
leaf lane), and the io application rule checks no argument, so its
inversion is the full one without the certificate conjunct, which the
full proofs discard anyway: preservation never consumed the
argument's run.  That is the structural reason the io lane's scoping
metatheory is the full lane's, clause for clause.
-/

set_option linter.unusedSimpArgs false

namespace ConLeche

variable {mode : CheckMode} {eager : Bool}

open Expr

/-- One io-grade inference step preserves well-scopedness, over any
record whose `infer` and `whnf` slots do. -/
theorem inferBodyIO_WScoped {env : Env} (henv : EnvWF env) {r : CoreFns CheckM}
    (ihInf : ∀ {d : Nat} {e t : Expr}, r.infer d e = .ok t → WScoped d e → WScoped d t)
    (ihWh : ∀ {d : Nat} {e e' : Expr}, r.whnf d e = .ok e' → WScoped d e → WScoped d e')
    {d : Nat} {e t : Expr} (h : inferBodyIO r env d e = .ok t) (hw : WScoped d e) :
    WScoped d t := by
  cases e with
  | sort u =>
    simp only [inferBodyIO, Bind.bind, Except.bind,
      pure, Except.pure, Except.ok.injEq] at h
    subst h; simp [WScoped]
  | fvar idx ty =>
    simp only [inferBodyIO, Bind.bind, Except.bind,
      pure, Except.pure] at h
    revert h
    split
    · intro h
      simp only [Except.ok.injEq] at h
      subst h
      simp only [WScoped] at hw
      exact hw.2.mono (by omega)
    · intro h
      simp [throw, throwThe, MonadExceptOf.throw] at h
  | const n ws =>
    simp only [inferBodyIO, Bind.bind, Except.bind,
      pure, Except.pure] at h
    revert h
    cases hf : env.find? n with
    | none => intro h; exact nomatch h
    | some ci =>
      intro h
      dsimp only at h
      revert h
      split
      · intro h
        simp only [Except.ok.injEq] at h
        subst h
        obtain ⟨htc, -, -, -, -⟩ := henv.consts _ (Env.find?_mem hf)
        exact WScoped.of_not_hasFvar
          (by rw [hasFvar_instantiateLevelParams]; exact htc)
      · intro h; exact nomatch h
  | lit l0 =>
    match l0, h with
    | .natVal n, h => ?natCase
    | .strVal s, h => ?strCase
    case strCase =>
      dsimp only [inferBodyIO, Bind.bind, Except.bind,
        pure, Except.pure] at h
      revert h
      split
      case isFalse =>
        intro h
        simp [throw, throwThe, MonadExceptOf.throw] at h
      case isTrue =>
        intro h
        simp only [Except.ok.injEq] at h
        subst h; simp [WScoped]
    case natCase =>
      dsimp only [inferBodyIO, Bind.bind, Except.bind,
        pure, Except.pure] at h
      revert h
      split
      case isFalse =>
        intro h
        simp [throw, throwThe, MonadExceptOf.throw] at h
      case isTrue =>
        intro h
        simp only [Except.ok.injEq] at h
        subst h; simp [WScoped]
  | forallE ty body =>
    obtain ⟨tty, u, bt, v, hty, hwt, hbt, hes, -, rfl⟩ :=
      inferBodyIO_forall_inv h
    simp [WScoped]
  | lam ty body =>
    obtain ⟨bt, hbt, -, -, rfl⟩ :=
      inferBodyIO_lam_inv h
    simp only [WScoped] at hw
    have hwo : WScoped (d + 1) (body.instantiate1 (.fvar d ty)) :=
      hw.1.instantiate1 0 hw.2
    have hwbt := ihInf hbt hwo
    simp only [WScoped]
    exact ⟨hw.1, WScoped.abstract1 0 hwbt⟩
  | app f a =>
    obtain ⟨tf, ty', body', htf, hwh, rfl, -⟩ :=
      inferBodyIO_app_inv h
    simp only [WScoped] at hw
    have hwtf := ihInf htf hw.1
    have hwPi := ihWh hwh hwtf
    simp only [WScoped] at hwPi
    exact WScoped.instantiate1_gen hw.2 0 hwPi.2
  | proj sn i pe =>
    obtain ⟨tpe, te, T, us, entry, hte, hwt, hfn, hfp, hlen,
      hus, -, rfl, -⟩ := inferBodyIO_proj_inv h
    simp only [WScoped] at hw
    have hwte := ihInf hte hw
    have hwPi := ihWh hwt hwte
    exact projEntry_typeAt_WScoped henv hfp us hlen
      (fun a ha => hwPi.getAppArgs a ha) hw
  | bvar i =>
    simp [inferBodyIO, Bind.bind, Except.bind, pure,
      Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  | letE t' v' b' =>
    simp only [WScoped] at hw
    exact ihInf (inferBodyIO_letE_inv h)
      (WScoped.instantiate1_gen hw.2.1 0 hw.2.2)

theorem inferTypeCoreIO_WScoped {env : Env} (henv : EnvWF env) :
    ∀ {d : Nat} {e t : Expr},
      inferTypeCoreIO mode eager env d e = .ok t → WScoped d e → WScoped d t := by
  have h := knot_induct_sat
    (fun _ d e _ e' => WScoped d e → WScoped d e') (fun _ d e e' => WScoped d e → WScoped d e')
    (fun _ _ _ _ => True) (fun _ d e t => WScoped d e → WScoped d t)
    (fun _ _ _ _ _ => True) mode env
    (fun _ _ hr _ _ _ _ h => whnfCoreBody_WScoped henv (fun h => hr.1.1 _ _ _ _ h)
      (fun h => hr.1.2.1 _ _ _ h) h)
    (fun _ _ hr _ _ _ h => whnfBody_WScoped henv (fun h => hr.1.1 _ _ _ _ h) h)
    (fun _ _ _ _ _ _ _ => trivial)
    (fun _ _ hr _ _ _ h => inferBodyIO_WScoped (r := CoreFns.ioView _) henv
      (fun h => hr.2.2.2.2 _ _ _ h) (fun h => hr.2.1 _ _ _ h) h)
    (fun _ _ _ _ _ _ _ _ => trivial) eager
  intro _ _ _ hx; exact h.1.2.2.2.2 _ _ _ hx

/-! ## The slot shims (task #172 B4)

The knot's io slot (`inferTypeIO`) is the io lane (`inferTypeIO_on`),
so it inherits the io lane's scoping preservation.  Stated once here so
every walk that meets a converted call site consumes one name. -/

theorem inferTypeIO_WScoped {env : Env} (henv : EnvWF env)
    {d : Nat} {e t : Expr}
    (h : inferTypeIO mode eager env d e = .ok t) (hw : WScoped d e) :
    WScoped d t := by
  rw [inferTypeIO_on] at h
  exact inferTypeCoreIO_WScoped henv h hw

end ConLeche
